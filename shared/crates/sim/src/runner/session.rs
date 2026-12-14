//! Incremental execution of the same native path, retaining every live state.
//! This retains state in memory. Components explicitly implementing the
//! checkpoint contracts can also persist a complete boundary; that does not
//! admit observed history or swapping the engine/policy between turns.
use super::{MCRunner, PathCtx, PathResult, monthly};
use crate::{ActionRewriter, SamplerChain, SimView, Strategy};
use domain::time::Timestamp;
use events::EventLog;

pub struct PathSession<'r, C: SamplerChain, St: Strategy, R: ActionRewriter> {
    pub(super) runner: &'r MCRunner<C, St>,
    pub(super) rewriter: &'r mut R,
    pub(super) path: PathCtx<'r, C::PathState, St::PathState>,
    pub(super) next: usize,
    pub(super) terminated: bool,
    pub(super) poisoned: bool,
}

impl<C: SamplerChain, St: Strategy> MCRunner<C, St> {
    /// Initialize once and retain the native accounting, sampler, policy and
    /// tax state across bounded batches of complete turns. Borrowing the same
    /// rewriter prevents replacing its carryforwards/cache between batches.
    pub fn begin_path_with_rewriter<'r, R: ActionRewriter>(
        &'r self,
        prior: &EventLog,
        seed: u64,
        rewriter: &'r mut R,
    ) -> PathSession<'r, C, St, R> {
        PathSession {
            runner: self,
            rewriter,
            path: self.init_path_ctx(prior, seed),
            next: 0,
            terminated: false,
            poisoned: false,
        }
    }
}

impl<C: SamplerChain, St: Strategy, R: ActionRewriter> PathSession<'_, C, St, R> {
    /// Read only a complete turn boundary, never partially applied accounting.
    pub fn view(&self) -> SimView<'_> {
        self.require_healthy();
        self.path.view()
    }

    pub fn completed_turns(&self) -> usize {
        self.next
    }

    pub fn next_turn(&self) -> Option<Timestamp> {
        self.require_healthy();
        if self.terminated {
            None
        } else {
            self.runner.turns.get(self.next).copied()
        }
    }

    pub fn is_complete(&self) -> bool {
        self.next_turn().is_none()
    }

    /// Returns the number of turns actually performed. Once the horizon or
    /// terminal death is reached, further calls do nothing. A panic during a
    /// turn poisons this session; catching it cannot bless a partial ledger.
    /// What the rewriter refuses is returned, and poisons the session too:
    /// the refused turn is incomplete.
    pub fn advance(&mut self, maximum_turns: usize) -> Result<usize, crate::Refused> {
        self.require_healthy();
        if self.terminated {
            return Ok(0);
        }
        let end = self
            .next
            .saturating_add(maximum_turns)
            .min(self.runner.turns.len());
        monthly::advance(self.next..end, |index| {
            self.poisoned = true;
            let stop = self.runner.step_turn(
                &mut self.path,
                self.rewriter,
                self.runner.turns[index],
                None,
            )?;
            self.terminated = stop.is_break();
            self.next += 1;
            self.poisoned = false;
            Ok(stop)
        })
    }

    /// Complete all remaining turns before exporting a PathResult. An
    /// unfinished prefix cannot be mistaken for a completed financial result;
    /// a refused one is the refusal.
    pub fn finish(mut self) -> Result<(PathResult, St::PathState), crate::Refused> {
        self.advance(usize::MAX)?;
        let path = self.path;
        Ok((
            PathResult {
                forensic_sales: self.runner.sell_emission == super::SellEmission::Forensic,
                currency: path.currency.map(|clock| clock.path),
                log: path.log,
                portfolio_state: path.states.portfolio,
                realized_price_level_by_month: path.realized_price_levels,
            },
            path.strategy_state,
        ))
    }

    fn require_healthy(&self) {
        assert!(
            !self.poisoned,
            "native path stopped inside an incomplete turn"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{IdentityRewriter, Sampler};
    use domain::{id::EventId, time::Date};
    use events::{Actor, EventEnvelope, SamplerId, SystemActor};
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };

    struct CountingSampler {
        initializations: Arc<AtomicUsize>,
        fail: bool,
    }
    impl crate::runner::checkpoint::CheckpointChain for CountingSampler {
        type Archive = u64;
        fn capture(
            &self,
            state: &u64,
            _: &crate::runner::checkpoint::Context<'_>,
        ) -> Result<u64, String> {
            Ok(*state)
        }
        fn restore(
            &self,
            saved: &u64,
            _: &crate::runner::checkpoint::Context<'_>,
        ) -> Result<u64, String> {
            Ok(*saved)
        }
    }
    impl Sampler for CountingSampler {
        type PathState = u64;
        fn init_path(&self, _: &SimView, _: u64) -> u64 {
            self.initializations.fetch_add(1, Ordering::Relaxed);
            0
        }
        fn sample(
            &self,
            _: &SimView,
            state: &mut u64,
            t: Timestamp,
            seed: u64,
            counter: &mut u64,
        ) -> Vec<EventEnvelope> {
            *state += 1;
            assert!(!self.fail, "synthetic incomplete turn");
            let id = EventId::from_path_local(seed, *counter);
            *counter += 1;
            vec![EventEnvelope {
                id,
                occurred_at: t,
                recorded_at: t,
                actor: Actor::System(SystemActor::Sampler(SamplerId("continuation-test".into()))),
                variant: "Fixture::Counter".into(),
                schema_version: 1,
                payload: state.to_le_bytes().to_vec(),
            }]
        }
    }
    fn turns() -> Vec<Timestamp> {
        (1..=3)
            .map(|m| Timestamp::from_date(Date::from_ymd(2026, m, 1).unwrap()))
            .collect()
    }

    #[test]
    fn native_session_retains_sampler_state_ids_and_order_at_every_boundary() {
        let initializations = Arc::new(AtomicUsize::new(0));
        let runner = MCRunner::new(
            CountingSampler {
                initializations: initializations.clone(),
                fail: false,
            },
            turns(),
        );
        let prior = EventLog::in_memory();
        let mut rewriter = IdentityRewriter;
        let mut session = runner.begin_path_with_rewriter(&prior, 17, &mut rewriter);
        assert_eq!(initializations.load(Ordering::Relaxed), 1);
        assert_eq!(session.advance(0).unwrap(), 0);
        assert_eq!(session.view().log().len(), 0);
        for (index, at) in turns().into_iter().enumerate() {
            assert_eq!(session.next_turn(), Some(at));
            assert_eq!(session.advance(1).unwrap(), 1);
            assert_eq!(session.completed_turns(), index + 1);
            assert_eq!(session.view().log().len(), index + 1);
            assert_eq!(session.path.chain_state, (index + 1) as u64);
            assert_eq!(initializations.load(Ordering::Relaxed), 1);
        }
        assert!(session.is_complete());
        assert_eq!(session.advance(usize::MAX).unwrap(), 0);
        let actual = session.finish().unwrap().0;
        let expected = runner.run_path(&prior, 17);
        assert_eq!(
            actual.log.iter().collect::<Vec<_>>(),
            expected.log.iter().collect::<Vec<_>>()
        );
    }

    #[test]
    fn native_session_finish_completes_suffix_and_empty_horizon_is_already_complete() {
        for turns in [turns(), vec![]] {
            let runner = MCRunner::new(
                CountingSampler {
                    initializations: Arc::new(AtomicUsize::new(0)),
                    fail: false,
                },
                turns.clone(),
            );
            let mut rewriter = IdentityRewriter;
            let mut session =
                runner.begin_path_with_rewriter(&EventLog::in_memory(), 3, &mut rewriter);
            assert_eq!(session.is_complete(), turns.is_empty());
            session.advance(1).unwrap();
            assert_eq!(session.finish().unwrap().0.log.len(), turns.len());
        }
    }

    #[test]
    fn security_bootstrap_rows_and_wealth_survive_pauses_and_sparse_turns() {
        use domain::{
            currency::Currency,
            id::{AccountId, LotId},
            quantity::Quantity,
            symbol::Symbol,
        };
        use portfolio::{AccountHoldings, Holdings, Lot};
        use rust_decimal::Decimal;
        use std::collections::BTreeMap;
        let at = Date::from_ymd(2020, 1, 1).unwrap();
        let holdings = Holdings {
            per_account: BTreeMap::from([(
                AccountId::new(),
                AccountHoldings {
                    cash: Currency::zero(),
                    lots: vec![Lot {
                        id: LotId::new(),
                        symbol: Symbol::new("A"),
                        quantity: Quantity::new(Decimal::from(100)),
                        us_basis: Currency::from_f64(100.),
                        ca_cost: Currency::new(
                            Decimal::from(100) / domain::currency::REFERENCE_CAD_USD,
                        ),
                        market_unit_price: Currency::from_f64(1.),
                        acquired_at: at,
                        purchased_at: Some(at),
                    }],
                },
            )]),
        };
        let model = Arc::new(crate::security_risk::SecurityRiskModel {
            schema_version: 1,
            method: crate::security_risk::METHOD.into(),
            calibrated_on: "2026-10-11".into(),
            block_months: 3,
            months: (0..24).map(|i| i.to_string()).collect(),
            securities: BTreeMap::from([
                ("VT".into(), vec![1.; 24]),
                ("SYNTH_STOCKS".into(), vec![1.; 24]),
                (
                    "A".into(),
                    (0..24)
                        .map(|i| if i % 2 == 0 { 0.5 } else { 1.5 })
                        .collect(),
                ),
            ]),
            provenance: serde_json::json!({"synthetic":true}),
        });
        for dates in [turns(), vec![turns()[0], turns()[2]]] {
            let runner = MCRunner::with_strategy_and_portfolio(
                crate::MockSampler::new(vec![]),
                crate::NoStrategy,
                dates.clone(),
                crate::PortfolioState::from_holdings(&holdings),
            )
            .with_security_risk(model.clone());
            let prior = EventLog::in_memory();
            let mut rewriter = IdentityRewriter;
            let mut session = runner.begin_path_with_rewriter(&prior, 42, &mut rewriter);
            let expected_rows = model.sampled_rows(42, 3);
            assert_eq!(session.path.security_rows.as_ref().unwrap(), &expected_rows);
            let mut expected = 100.;
            for date in dates {
                session.advance(1).unwrap();
                expected *= model.factors(42, date.months_since(turns()[0]) as usize)["A"];
                assert!((session.path.states.portfolio.total_balance() - expected).abs() < 1e-10);
                assert_eq!(session.path.security_rows.as_ref().unwrap(), &expected_rows);
            }
            let chunked = session.finish().unwrap().0;
            let full = runner.run_path(&prior, 42);
            assert_eq!(
                chunked.portfolio_state.total_balance(),
                full.portfolio_state.total_balance()
            );
            assert_eq!(
                chunked.log.iter().collect::<Vec<_>>(),
                full.log.iter().collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn native_session_cannot_resume_or_export_a_partially_applied_turn() {
        let runner = MCRunner::new(
            CountingSampler {
                initializations: Arc::new(AtomicUsize::new(0)),
                fail: true,
            },
            turns(),
        );
        let mut rewriter = IdentityRewriter;
        let mut session = runner.begin_path_with_rewriter(&EventLog::in_memory(), 3, &mut rewriter);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| session.advance(1))).is_err()
        );
        assert_eq!(session.completed_turns(), 0);
        assert!(session.checkpoint(&"d".repeat(64)).is_err());
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| session.advance(1))).is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                session.view();
            }))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| session.finish())).is_err()
        );
    }
}
