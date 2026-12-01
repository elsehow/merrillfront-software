//! Exact synthetic evidence, NOT the production household eligibility producer.
use super::*;
use sim::{
    Action, ActionRewriter, SimView,
    portfolio_state::{CanadianLossPolicy, CanadianLossResolution, CanadianWindowObservation},
};
use tax::ca::{
    acb_book::{Book, audit::Point},
    superficial_loss::{
        ClosingOwnership, Purchases,
        finalize::{BasisTreatment, Destination, Evidence},
    },
};

#[derive(Clone)]
pub(crate) struct FixturePolicy {
    identity: String,
    account: AccountId,
    lot: LotId,
    effective: Point,
    available: bool,
}
impl FixturePolicy {
    pub(crate) fn new(account: AccountId, lot: LotId, effective: Point, available: bool) -> Self {
        use sha2::{Digest, Sha256};
        let identity = format!(
            "{:x}",
            Sha256::digest(serde_json::to_vec(&(account, lot, &effective, available)).unwrap())
        );
        Self {
            identity,
            account,
            lot,
            effective,
            available,
        }
    }
}
impl CanadianLossPolicy for FixturePolicy {
    fn identity(&self) -> &str {
        &self.identity
    }
    fn resolve(
        &self,
        book: &Book,
        observation: &CanadianWindowObservation,
        _today: Date,
    ) -> Result<CanadianLossResolution, &'static str> {
        if !self.available {
            return Ok(CanadianLossResolution::Unresolved(
                "synthetic_missing_evidence",
            ));
        }
        let sold = chrono::NaiveDate::from_ymd_opt(
            observation.disposed_at.year(),
            observation.disposed_at.month(),
            observation.disposed_at.day(),
        )
        .unwrap();
        let (from, through) = tax::replacement_window::Window::STATUTORY.bounds(sold)?;
        let transaction = observation.source_sale.acb_transaction.unwrap();
        let window = book.observe_property_window(
            transaction,
            &BTreeSet::from([observation.account]),
            date(from),
            date(through),
        )?;
        // Fixture admission: one known secondary buy, no prior acquisitions,
        // no excluded identical property or rights, and no intervening custody
        // changes. These declarations are NOT inferred for real household data.
        let evidence = Evidence {
            transaction,
            observed_through: through,
            purchases: Some(Purchases {
                from,
                through,
                units: window.observed_acquired_shares()?,
            }),
            closing_ownership: Some(ClosingOwnership {
                at: through,
                units: window.observed_closing_shares()?,
            }),
        };
        let result = tax::ca::superficial_loss::finalize::assess_evidence(book, &evidence)?;
        let assessment = match result {
            None => None,
            Some(tax::ca::superficial_loss::Outcome::Assessed(value)) => Some(value),
            Some(_) => {
                return Ok(CanadianLossResolution::Unresolved(
                    "synthetic_incomplete_evidence",
                ));
            }
        };
        let Some(assessment) = assessment.filter(|a| a.denied_nominal_cad.amount() > Decimal::ZERO)
        else {
            return Ok(CanadianLossResolution::Ready(
                evidence,
                BasisTreatment::none(),
                Default::default(),
            ));
        };
        Ok(CanadianLossResolution::Ready(
            evidence,
            BasisTreatment {
                destinations: vec![Destination {
                    account: self.account,
                    lot: self.lot,
                    effective: self.effective.clone(),
                    amount: assessment.denied_nominal_cad,
                }],
                ..BasisTreatment::none()
            },
            Default::default(),
        ))
    }
}
impl ActionRewriter for FixturePolicy {
    fn canadian_loss_policy(&self) -> Option<&dyn CanadianLossPolicy> {
        Some(self)
    }
    fn rewrite(&mut self, actions: Vec<Action>, view: &SimView<'_>, now: Timestamp) -> Vec<Action> {
        if now.date().month() >= 11 {
            assert_eq!(
                corrections(view.log()).len(),
                usize::from(self.available),
                "correction must precede this turn's decision rewriting"
            );
        }
        actions
    }
}
fn corrections(log: &EventLog) -> Vec<cashflow::CashflowEvent> {
    log.iter().filter_map(|env| cashflow::codec::decode(env).ok()).filter(|event|
        matches!(event, cashflow::CashflowEvent::IncomeObserved { id, .. } if id.to_string() == "ca_superficial_loss_adjustment")
    ).collect()
}

#[test]
#[should_panic(expected = "two Canadian finalization authorities")]
fn chained_rewriters_reject_conflicting_loss_authorities() {
    let policy = FixturePolicy::new(AccountId::new(), LotId::new(), Point::Opening, false);
    let chain = tax_optimize::ChainedRewriter::new(policy.clone(), policy);
    chain.canadian_loss_policy();
}

#[test]
fn bound_finalization_posts_once_before_decisions_in_full_and_kernel_with_original_attribution() {
    super::tests::with_native_source_fixture(|loaded, req, source, _| {
        let account = req.validate(&loaded).unwrap();
        let prepared =
            batch::PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
        let arm = prepared.arm(&req.candidates[0].id).unwrap();
        let opening = arm.custody.as_ref().unwrap().executed();
        let buy = arm
            .log
            .iter()
            .find_map(|e| sim::opening_sales::OpeningPurchase::decode(e).ok())
            .unwrap();
        for available in [true, false] {
            let policy = FixturePolicy::new(
                buy.account,
                buy.lot_id,
                opening.book.accounting_point().unwrap(),
                available,
            );
            let mut input = opening.clone();
            input.canadian_loss_policy = Some(policy.identity.clone());
            let before_restore = input.binding_sha256().unwrap();
            let archived = serde_json::to_vec(&input.book.archive()).unwrap();
            let archive: tax::ca::acb_book::audit::archive::Archive =
                serde_json::from_slice(&archived).unwrap();
            input.book = archive.restore().unwrap();
            if let Some(cash) = &input.usd_cash {
                let bytes = serde_json::to_vec(&cash.archive()).unwrap();
                let archive: tax::ca::currency::usd_cash::archive::Archive =
                    serde_json::from_slice(&bytes).unwrap();
                input.usd_cash = Some(archive.restore().unwrap());
            }
            assert_eq!(input.binding_sha256().unwrap(), before_restore);
            assert_ne!(
                opening.binding_sha256().unwrap(),
                input.binding_sha256().unwrap()
            );
            let turns = vec![
                Timestamp::from_date(date(req.as_of)),
                Timestamp::from_date(Date::from_ymd(2026, 11, 5).unwrap()),
                Timestamp::from_date(Date::from_ymd(2026, 12, 5).unwrap()),
            ];
            let initial = sim::opening_sales::initial_state(
                &arm.log,
                Some(turns[0].date()),
                Some(input.clone()),
            )
            .unwrap();
            let boxed: Box<dyn ActionRewriter> = Box::new(policy.clone());
            let mut rewriter = tax_optimize::ChainedRewriter::new(boxed, sim::IdentityRewriter);
            let runner = sim::MCRunner::with_strategy_from_pooled_log(
                sim::MockSampler::new(vec![]),
                sim::NoStrategy,
                turns.clone(),
                &arm.log,
                input,
            )
            .unwrap();
            let mut session = runner.begin_path_with_rewriter(&arm.log, 71, &mut rewriter);
            assert_eq!(session.advance(1), 1);
            assert!(corrections(session.view().log()).is_empty());
            assert_eq!(session.advance(1), 1);
            assert_eq!(
                corrections(session.view().log()).len(),
                usize::from(available)
            );
            let full = session.finish().0;
            let driver = sim::FrozenDriver {
                seed: 71,
                emissions: vec![vec![]; turns.len()],
                turn_timestamps: turns.clone(),
            };
            let kernel = sim::KernelRunner::new(sim::NoStrategy, turns, initial.clone())
                .with_forensic_sells()
                .with_overlay_seams()
                .run_path_with_rewriter(&arm.log, &driver, &mut policy.clone());
            assert_eq!(full.portfolio_state, kernel.portfolio_state);
            assert_eq!(corrections(&full.log), corrections(&kernel.log));
            assert_eq!(corrections(&full.log).len(), usize::from(available));
            for env in full.log.iter() {
                if let Ok((cashflow::CashflowEvent::IncomeObserved { id, .. }, valuation)) =
                    cashflow::codec::decode_with_valuation(env)
                    && id.to_string() == "ca_superficial_loss_adjustment"
                {
                    assert_eq!(valuation, Some(opening.valuation));
                }
            }
            assert_eq!(
                full.portfolio_state
                    .pending_canadian_finalizations()
                    .count(),
                usize::from(!available)
            );
            assert_eq!(
                full.portfolio_state.total_balance(),
                initial.total_balance()
            );
            assert_eq!(
                full.portfolio_state.usd_cash_book(),
                initial.usd_cash_book()
            );
            // No legacy Canadian reversal may coexist with window finalization.
            let legacy_ca = full.log.iter().filter_map(|e| cashflow::codec::decode(e).ok()).any(|event|
                matches!(event, cashflow::CashflowEvent::IncomeObserved { id, facets, .. }
                    if id.to_string() == "wash_sale_reversal" && facets.tax == cashflow::TaxFacet::RealizedGainCA));
            assert!(!legacy_ca);
            for event in corrections(&full.log) {
                let cashflow::CashflowEvent::IncomeObserved {
                    at, facets, amount, ..
                } = event
                else {
                    unreachable!()
                };
                assert_eq!(at, date(req.as_of));
                assert!(amount.amount() > Decimal::ZERO);
                assert_eq!(
                    facets.path_dependence,
                    cashflow::PathDependenceFacet::Nominal
                );
                assert_eq!(facets.currency, cashflow::CurrencyFacet::Cad);
                assert_eq!(facets.category, cashflow::CategoryFacet::TaxObservation);
            }
        }
    });
}
