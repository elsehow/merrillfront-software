//! Exercise restoration between native turns, with the same accounting fold.
use super::*;
use sim::{Strategy, StrategyView, strategy::StrategySeams};
use std::cell::RefCell;
use strategy::conditional_plan::native::{NativeState, archive::Archive};

pub(super) struct RestoringPolicy<'a> {
    pub base: NativePolicy<'a>,
    pub enabled: bool,
}
impl StrategySeams for RestoringPolicy<'_> {}
impl Strategy for RestoringPolicy<'_> {
    type PathState = RefCell<NativeState>;
    fn id(&self) -> events::StrategyId {
        self.base.id()
    }
    fn emits(&self) -> &[sim::action::ActionKind] {
        self.base.emits()
    }
    fn forecast_sources(&self) -> Option<std::sync::Arc<sim::forecast_source::ForecastSources>> {
        self.base.forecast_sources()
    }
    fn funding_policy(&self) -> sim::portfolio_state::funding::FundingPolicy {
        self.base.funding_policy()
    }
    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> Self::PathState {
        let state = self.base.init_path(view, seed);
        self.roundtrip(&state, view.portfolio().state());
        state
    }
    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &Self::PathState,
        t: domain::time::Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        let actions = self.base.act(view, state, t, seed);
        if self.enabled && !actions.is_empty() {
            assert!(
                self.base
                    .archive_state(&state.borrow(), view.portfolio().state(), &"d".repeat(64))
                    .is_err(),
                "unfolded decision cannot be archived as a completed turn"
            );
        }
        actions
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        state: &Self::PathState,
        actions: &[Action],
        view: &V,
        t: domain::time::Timestamp,
    ) -> PortfolioState {
        let result = self.base.fold_portfolio(prior, state, actions, view, t);
        self.roundtrip(state, &result);
        result
    }
}
impl RestoringPolicy<'_> {
    fn roundtrip(&self, state: &RefCell<NativeState>, portfolio: &PortfolioState) {
        if !self.enabled {
            return;
        }
        let binding = "d".repeat(64);
        let saved = self
            .base
            .archive_state(&state.borrow(), portfolio, &binding)
            .unwrap();
        let bytes = serde_json::to_vec(&saved).unwrap();
        let saved: Archive = serde_json::from_slice(&bytes).unwrap();
        let value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        for (path, replacement) in [
            ("/schema_version", serde_json::json!(2)),
            ("/policy/source", serde_json::json!(999)),
            ("/policy/last_month", serde_json::json!(usize::MAX)),
        ] {
            let mut changed = value.clone();
            *changed.pointer_mut(path).unwrap() = replacement;
            let changed: Archive = serde_json::from_value(changed).unwrap();
            assert!(
                self.base
                    .restore_state(&changed, portfolio, &binding)
                    .is_err(),
                "{path}"
            );
        }
        if !value["policy"]["housing"].is_null() {
            for (field, replacement) in [
                ("index", serde_json::json!(999)),
                ("covered", serde_json::json!([999, 999])),
                ("entry", serde_json::json!([999, 999])),
            ] {
                let mut changed = value.clone();
                changed["policy"]["housing"][field] = replacement;
                let changed: Archive = serde_json::from_value(changed).unwrap();
                assert!(
                    self.base
                        .restore_state(&changed, portfolio, &binding)
                        .is_err(),
                    "{field}"
                );
            }
        }
        assert!(
            self.base
                .restore_state(&saved, portfolio, &"e".repeat(64))
                .is_err()
        );
        let restored = self
            .base
            .restore_state(&saved, portfolio, &binding)
            .unwrap();
        let after = self
            .base
            .archive_state(&restored, portfolio, &binding)
            .unwrap();
        assert_eq!(serde_json::to_vec(&after).unwrap(), bytes);
        *state.borrow_mut() = restored;
    }
}

#[test]
fn restoring_policy_across_a_source_fork_preserves_decisions_and_native_balances() {
    let p = prepared(2000., 1000., 25);
    let shared = prepared(2000., 1000., 25);
    let prior = log(2000, 1000, TaxFacet::TaxFree);
    let opening = PortfolioState::new(100_000., 0.6);
    let run = |enabled| {
        let policy = NativePolicy::new(
            Schedule::new(
                Actor {
                    policy: &p,
                    housing: None,
                },
                vec![Stretch {
                    until: 12,
                    actor: Actor {
                        policy: &shared,
                        housing: None,
                    },
                    held: Some(0.6),
                }],
            )
            .unwrap(),
            ts(2026, 1),
        )
        .unwrap();
        MCRunner::with_strategy_and_portfolio(
            testkit::block1_sampler(
                testkit::flat_series(0., 0., 0., 0.),
                ts(2026, 1),
                "archive-fork",
            ),
            RestoringPolicy {
                base: policy,
                enabled,
            },
            test_support::monthly_turns((2026, 1), 25),
            opening.clone(),
        )
        .run_path(&prior, 31)
    };
    let uninterrupted = run(false);
    let restored = run(true);
    assert_eq!(
        uninterrupted.log.iter().collect::<Vec<_>>(),
        restored.log.iter().collect::<Vec<_>>()
    );
    assert_eq!(uninterrupted.portfolio_state, restored.portfolio_state);
    assert_eq!(
        uninterrupted.realized_price_level_by_month,
        restored.realized_price_level_by_month
    );
}
