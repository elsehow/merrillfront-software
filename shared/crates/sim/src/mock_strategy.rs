//! `MockStrategy` — test-fixture `Strategy` impl. Emits a configured
//! `Action` every turn.
//!
//! Stateless (`type PathState = ();`); ignores `view`, `state`, `t`, and
//! `seed`. The caller pre-configures the Action it should emit; useful for
//! integration tests that need a strategy in the runner without exercising
//! any actual strategy logic.

use crate::action::{Action, ActionKind};
use crate::strategy::Strategy;
use crate::strategy_view::StrategyView;
use domain::time::Timestamp;
use events::StrategyId;

/// A `Strategy` that emits one configured `Action` per turn.
///
/// Construct with [`MockStrategy::new`]; each `act()` call returns a
/// single-element `Vec<Action>` containing a clone of the configured
/// action. `emits()` returns a slice naming the action's kind.
#[derive(Debug, Clone)]
pub struct MockStrategy {
    id: StrategyId,
    action: Action,
    emits: Vec<ActionKind>,
}

impl MockStrategy {
    /// Construct a `MockStrategy` that emits `action` on every `act()`
    /// call. `id` is stamped into `Actor::System(Strategy(id))` for every
    /// materialized event.
    pub fn new(id: StrategyId, action: Action) -> Self {
        let emits = vec![action.kind()];
        Self { id, action, emits }
    }
}

impl Strategy for MockStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {}

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &Self::PathState,
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        vec![self.action.clone()]
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::action::WithdrawalDecision;
    use crate::view::SimView;
    use domain::currency::Currency;
    use domain::time::Date;
    use events::EventLog;
    use rust_decimal::Decimal;

    fn sample_withdrawal() -> Action {
        Action::Withdrawal(WithdrawalDecision::single_account_default(
            Currency::new(Decimal::new(100, 0)),
            Currency::new(Decimal::new(50, 0)),
            Currency::new(Decimal::new(25, 0)),
        ))
    }

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    // MockStrategy::PathState is `()` — clippy flags the unit binding,
    // but we keep the structurally-correct init_path → act shape that
    // real callers use.
    #[allow(clippy::let_unit_value)]
    #[test]
    fn mock_strategy_emits_configured_action() {
        let s = MockStrategy::new(StrategyId("test".into()), sample_withdrawal());
        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let state = s.init_path(&view, 42);
        let actions = s.act(&view, &state, ts(), 42);
        assert_eq!(actions.len(), 1);
        assert_eq!(actions[0], sample_withdrawal());
    }

    #[test]
    fn mock_strategy_emits_kind_matches_action() {
        let s = MockStrategy::new(StrategyId("test".into()), sample_withdrawal());
        assert_eq!(s.emits(), &[ActionKind::Withdrawal]);
    }

    #[test]
    fn mock_strategy_id_round_trips() {
        let s = MockStrategy::new(StrategyId("custom".into()), sample_withdrawal());
        assert_eq!(s.id(), StrategyId("custom".into()));
    }

    // Same clippy let_unit_value reason as above.
    #[allow(clippy::let_unit_value)]
    #[test]
    fn mock_strategy_act_is_input_independent() {
        // Across turns / seeds, the same configured action is emitted.
        let s = MockStrategy::new(StrategyId("test".into()), sample_withdrawal());
        let log = EventLog::in_memory();
        let portfolio = crate::portfolio_state::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = domain::time::TimeRange::new(domain::time::Timestamp::now(), 0);
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        );
        let state = s.init_path(&view, 0);
        let a = s.act(&view, &state, ts(), 0);
        let b = s.act(&view, &state, ts(), 999_999);
        assert_eq!(a, b);
    }
}
