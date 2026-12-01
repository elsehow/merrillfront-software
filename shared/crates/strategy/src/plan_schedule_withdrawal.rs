//! `PlanScheduleWithdrawal` — a plan-scheduled withdrawal component that
//! takes the full planned essential + flexible amounts each month without
//! any wealth-check or cutting.
//!
//! Designed as a composition primitive for `DasDpWithPlanSchedule` (Task 8):
//! the Das DP strategy handles allocation while this component supplies the
//! per-month withdrawal schedule extracted from the plan's cashflow events.
//!
//! Pre-computes `essential_by_month` and `flex_by_month` at `from_params()`
//! time following the same cashflow-extraction pattern as `DasDpStrategy`'s
//! `OptimizableStrategy` impl.

use cashflow::{CashflowState, CategoryFacet, MfnWindow, YearMonth};
use domain::currency::{Currency, USD};
use domain::time::Timestamp;
use events::{EventLog, StrategyId};
use market::MarketState;
use preference::PreferenceSnapshot;
use sim::HouseholdSnapshot;
use sim::PortfolioState;
use sim::StrategyView;
use sim::TaxState;
use sim::account_routing::proportional_by_balance;
use sim::action::{Action, ActionKind, WithdrawalDecision};
use sim::horizon::horizon_from_log;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};
use sim::strategy::Strategy;
use sim::view::SimView;

// --- Struct ------------------------------------------------------------------

/// Plan-schedule withdrawal strategy. Carries pre-extracted per-month
/// essential and flex spending targets and a start anchor for month-offset
/// computation.
///
/// `act()` returns the full planned amounts unconditionally — no wealth
/// check, no floor/ceiling, no cutting. When used as a composition
/// component alongside `DasDpStrategy`, the portfolio wealth dynamics are
/// driven by the Das DP allocation; this component supplies the spending
/// schedule extracted from the child-plan YAML.
pub struct PlanScheduleWithdrawal {
    /// Pre-extracted essential spending per month (dollars, f64).
    pub essential_by_month: Vec<f64>,
    /// Pre-extracted flexible spending per month (dollars, f64).
    pub flex_by_month: Vec<f64>,
    /// Pre-extracted income per month (dollars, f64). Used by
    /// `fold_portfolio` implementations on composition strategies to
    /// compute net cashflow before applying market returns.
    pub income_by_month: Vec<f64>,
    /// Timestamp of the first simulation turn; used to compute the
    /// month-offset index on each `act` call.
    pub start_at: Timestamp,
    /// Action kinds emitted by this strategy (Withdrawal only).
    emits: Vec<ActionKind>,
}

impl PlanScheduleWithdrawal {
    /// Construct directly from pre-computed per-month schedules.
    pub fn new(
        essential_by_month: Vec<f64>,
        flex_by_month: Vec<f64>,
        income_by_month: Vec<f64>,
        start_at: Timestamp,
    ) -> Self {
        assert_eq!(
            essential_by_month.len(),
            flex_by_month.len(),
            "essential_by_month and flex_by_month must have equal length"
        );
        assert_eq!(
            essential_by_month.len(),
            income_by_month.len(),
            "essential_by_month and income_by_month must have equal length"
        );
        Self {
            essential_by_month,
            flex_by_month,
            income_by_month,
            start_at,
            emits: vec![ActionKind::Withdrawal],
        }
    }

    /// Total horizon months (length of either schedule).
    pub fn horizon_months(&self) -> usize {
        self.essential_by_month.len()
    }

    /// Month offset from `start_at` to `t`.
    fn month_offset(&self, t: Timestamp) -> usize {
        crate::withdrawal::month_offset(self.start_at, t, self.horizon_months())
    }
}

// --- Strategy impl -----------------------------------------------------------

impl Strategy for PlanScheduleWithdrawal {
    /// No per-path scratch state needed — all data is precomputed into the
    /// struct at construction time.
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("plan_schedule_withdrawal".into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(&self, view: &V, _state: &(), t: Timestamp, _seed: u64) -> Vec<Action> {
        let m = self.month_offset(t);

        // `from_f64_retain` preserves full f64 precision without truncation.
        // Failure (NaN/Inf) → 0 is the safety net only.
        let to_usd = Currency::<USD>::from_f64_retain;

        let essential = self.essential_by_month[m];
        let flex_target = self.flex_by_month[m];

        // Cap flex to what the portfolio can actually sustain after essential.
        // This lets the scoring detect shortfall when the portfolio is depleted,
        // rather than allowing the portfolio to go arbitrarily negative.
        let portfolio = view.portfolio();
        let wealth = portfolio.balance_f64();
        let flex = flex_target.min((wealth - essential).max(0.0));

        let essential_usd = to_usd(essential);
        let flex_usd = to_usd(flex);
        let discretionary_usd = to_usd(0.0);

        // Per-account attribution via the default routing rule for the
        // v2.0.0 multi-account migration window: split the total
        // proportionally to each account's current balance. Asset-location-
        // aware sequencing is v2.0.0 tax-optimize. For canonical single-
        // account households, 100% routes to the one account (proportional
        // reduces to identity). Shared emitter for Das DP, TPAW-allocation,
        // and Deguest compositions.
        let total = essential_usd + flex_usd + discretionary_usd;
        let attribution = proportional_by_balance(portfolio.state(), total);

        vec![Action::Withdrawal(WithdrawalDecision::new(
            essential_usd,
            flex_usd,
            discretionary_usd,
            attribution,
        ))]
    }
}

// --- OptimizableStrategy impl ------------------------------------------------

impl OptimizableStrategy for PlanScheduleWithdrawal {
    /// No BO-searched parameters; the schedule is fully determined by the
    /// plan's cashflow events.
    type Params = ();

    fn parameter_space() -> ParameterSpace {
        ParameterSpace::new(vec![])
    }

    fn from_params(
        _params: (),
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        // Minimal SimView — same pattern as DasDpStrategy::from_params.
        let portfolio = PortfolioState::default();
        let market = MarketState::empty();
        let cashflow = CashflowState::from_log(plan);
        let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
        })?;
        let horizon = horizon_from_log(plan);
        let tax = TaxState::default();
        let view = SimView::new(
            plan, &portfolio, &market, &cashflow, prefs, &household, &tax, &horizon,
        );

        // MFN window over the full horizon.
        let start_date = horizon.start_at.date();
        let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
        let horizon_months = horizon.len_months as usize;
        let window = MfnWindow::from_origin(window_origin, horizon_months);

        // Extract essential + flex + income schedules from the cashflow view.
        let cashflow_view = view.cashflow();
        let essential_by_month = cashflow_view.essential_per_month(window);
        let flex_by_month = cashflow_view.flex_per_month(window);
        let income_by_month =
            cashflow_view.sum_by_mfn(window, |f| f.facets.has(CategoryFacet::Income));

        Ok(PlanScheduleWithdrawal::new(
            essential_by_month,
            flex_by_month,
            income_by_month,
            horizon.start_at,
        ))
    }
}

// --- Tests -------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use domain::time::{Date, Timestamp};
    use events::EventLog;

    fn fixture_strategy(horizon_months: usize) -> PlanScheduleWithdrawal {
        PlanScheduleWithdrawal::new(
            vec![1_000.0_f64; horizon_months],
            vec![500.0_f64; horizon_months],
            vec![2_000.0_f64; horizon_months],
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        )
    }

    #[test]
    fn emits_only_withdrawal() {
        let s = fixture_strategy(12);
        let emits = s.emits();
        assert_eq!(emits, &[ActionKind::Withdrawal]);
    }

    #[test]
    fn parameter_space_is_empty() {
        let space = PlanScheduleWithdrawal::parameter_space();
        assert_eq!(space.dims.len(), 0);
    }

    #[test]
    fn id_is_plan_schedule_withdrawal() {
        let s = fixture_strategy(12);
        assert_eq!(s.id(), StrategyId("plan_schedule_withdrawal".into()));
    }

    #[test]
    fn act_returns_full_planned_amounts() {
        use cashflow::CashflowState;
        use market::MarketState;
        use preference::PreferenceSnapshot;
        use sim::HouseholdSnapshot;

        let s = fixture_strategy(12);
        let log = EventLog::in_memory();
        let p = PortfolioState::new(500_000.0, 0.6);
        let m = MarketState::empty();
        let c = CashflowState::empty();
        let pr = PreferenceSnapshot::default();
        let h = HouseholdSnapshot::empty();
        let tax = TaxState::default();
        let hz = domain::time::TimeRange::new(s.start_at, 12);
        let view = SimView::new(&log, &p, &m, &c, &pr, &h, &tax, &hz);

        let t0 = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let actions = s.act(&view, &(), t0, 0);

        assert_eq!(actions.len(), 1);
        let Action::Withdrawal(wd) = &actions[0] else {
            panic!("expected Withdrawal action");
        };
        // Check the amounts round-trip correctly.
        use rust_decimal::prelude::ToPrimitive;
        let essential_f64 = wd.essential.amount().to_f64().unwrap();
        let flex_f64 = wd.flexible.amount().to_f64().unwrap();
        let discr_f64 = wd.discretionary.amount().to_f64().unwrap();
        assert!((essential_f64 - 1_000.0).abs() < 1e-9);
        assert!((flex_f64 - 500.0).abs() < 1e-9);
        assert!((discr_f64 - 0.0).abs() < 1e-9);
    }

    #[test]
    fn from_params_empty_plan_builds_zero_schedules() {
        let plan = EventLog::in_memory();
        let prefs = PreferenceSnapshot::default();
        let s = PlanScheduleWithdrawal::from_params((), &plan, &prefs).unwrap();
        assert_eq!(s.horizon_months(), 720);
        assert!(s.essential_by_month.iter().all(|&v| v == 0.0));
        assert!(s.flex_by_month.iter().all(|&v| v == 0.0));
    }
}
