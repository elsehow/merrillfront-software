//! `DasDpWithPlanSchedule` — ADR 0026 named composition of
//! `DasDpStrategy` (allocation) + `PlanScheduleWithdrawal` (withdrawal).
//!
//! The withdrawal schedule is fully determined by the plan's cashflow events;
//! the BO-searched parameters (`DasDpParams`) drive only the Das DP allocation
//! policy. Both components are constructed in `from_params`.

use domain::symbol::Symbol;
use domain::time::Timestamp;
use events::{EventLog, StrategyId};
use preference::PreferenceSnapshot;
use sim::PortfolioState;
use sim::action::{Action, ActionKind};
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};
use sim::portfolio_state::AccountFold;
use sim::strategy::{Strategy, StrategySeams};
use std::collections::BTreeMap;

use crate::das_dp::{DasDpParams, DasDpStrategy};
use crate::plan_schedule_withdrawal::PlanScheduleWithdrawal;
use sim::StrategyView;

// --- Struct ------------------------------------------------------------------

/// ADR 0026 named composition: Das (2020) DP allocation strategy paired with
/// a plan-scheduled withdrawal component.
///
/// `act()` calls `withdrawal` first (returns `Withdrawal`), then `dp`
/// (returns `Allocation`). The combined action list always has exactly 2
/// elements in that order.
pub struct DasDpWithPlanSchedule {
    pub dp: DasDpStrategy,
    pub withdrawal: PlanScheduleWithdrawal,
    /// Pre-built emits vec: [Withdrawal, Allocation].
    emits: Vec<ActionKind>,
}

impl DasDpWithPlanSchedule {
    /// Construct from already-built components.
    pub fn new(dp: DasDpStrategy, withdrawal: PlanScheduleWithdrawal) -> Self {
        Self {
            dp,
            withdrawal,
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
        }
    }
}

// --- Strategy impl -----------------------------------------------------------

/// Consumes no runner-injected builder seam — explicit no-op opt-in
/// (ADR 0111): the DP lattice plans on its own grid; injections are
/// correctly ignored.
impl StrategySeams for DasDpWithPlanSchedule {}

impl Strategy for DasDpWithPlanSchedule {
    /// No per-path scratch state — both components carry no path-local state.
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("das_dp_with_plan_schedule".into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn act<V: StrategyView>(&self, view: &V, _state: &(), t: Timestamp, seed: u64) -> Vec<Action> {
        // Withdrawal first, then allocation — order matches emits().
        let mut actions = self.withdrawal.act(view, &(), t, seed);
        actions.extend(self.dp.act(view, &(), t, seed));
        actions
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &(),
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let m = {
            let offset = t.months_since(self.withdrawal.start_at) as usize;
            offset.min(self.withdrawal.essential_by_month.len().saturating_sub(1))
        };

        // Extract stock_fraction and per-account overrides from the Allocation
        // action emitted by dp.
        let empty_per_account: BTreeMap<domain::id::AccountId, f32> = BTreeMap::new();
        // ADR 0043: stock_fraction is emergent; this fallback only fires on a missing Allocation action (strategies always emit one).
        let (stock_fraction, per_account_stock_fraction) = actions
            .iter()
            .find_map(|a| match a {
                sim::action::Action::Allocation(d) => Some((d.stock_fraction, &d.per_account)),
                _ => None,
            })
            .unwrap_or_else(|| (prior.aggregate_stock_fraction(), &empty_per_account));

        // Net cashflow: income in, essential + capped-flex out.
        // Mirrors PlanScheduleWithdrawal::act() capping logic but uses
        // prior.total_balance() (f64-pure path) instead of view.portfolio().
        let income = self.withdrawal.income_by_month[m];
        let essential = self.withdrawal.essential_by_month[m];
        let flex_tgt = self.withdrawal.flex_by_month[m];
        let prior_balance = prior.total_balance();
        let flex_taken = flex_tgt.min((prior_balance + income - essential).max(0.0));
        let net = prior_balance + income - essential - flex_taken;

        // Apply blended monthly return.
        // Symbol::new is cheap (small inline string); no per-path allocation.
        let market = view.market();
        let r_stocks = market
            .latest_return_f64(&Symbol::new("SYNTH_STOCKS"))
            .expect("fold_portfolio requires SYNTH_STOCKS return at turn t");
        let r_bonds = market
            .latest_return_f64(&Symbol::new("SYNTH_BONDS"))
            .expect("fold_portfolio requires SYNTH_BONDS return at turn t");

        let sf = stock_fraction as f64;
        let new_balance = net * (1.0 + sf * r_stocks + (1.0 - sf) * r_bonds);

        // Per-account writes (merrillfront-1p9). Previously this returned a
        // freshly-minted single-account PortfolioState (a new AccountId each
        // turn, discarding the per-account breakdown). Fold into `prior`
        // instead: single-account absorbs `new_balance` verbatim (aggregate
        // unchanged), multi-account distributes returns/withdrawal/income.
        let empty_attribution = BTreeMap::new();
        let attribution = actions
            .iter()
            .find_map(|a| match a {
                Action::Withdrawal(wd) => Some(&wd.per_account_attribution),
                _ => None,
            })
            .unwrap_or(&empty_attribution);

        let mut next = prior;
        next.fold_accounts(AccountFold {
            at: t.date(),
            aggregate_ending_balance: new_balance.max(0.0),
            stock_fraction,
            per_account_stock_fraction,
            returns_a: r_stocks,
            returns_b: r_bonds,
            withdrawal_total: essential + flex_taken,
            attribution,
            income,
        });
        next
    }
}

// --- OptimizableStrategy impl ------------------------------------------------

impl OptimizableStrategy for DasDpWithPlanSchedule {
    /// BO searches only the Das DP tier-weight parameters; the withdrawal
    /// schedule is fully determined by the plan.
    type Params = DasDpParams;

    fn parameter_space() -> ParameterSpace {
        DasDpStrategy::parameter_space()
    }

    fn from_params(
        params: DasDpParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let dp = DasDpStrategy::from_params(params, plan, prefs)?;
        let withdrawal = PlanScheduleWithdrawal::from_params((), plan, prefs)?;
        Ok(DasDpWithPlanSchedule::new(dp, withdrawal))
    }
}

// --- Tests -------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_withdrawal_and_allocation_no_overlap() {
        use domain::time::{Date, Timestamp};
        let dp = {
            use crate::das_dp::{
                DasDpParams, I_MAX, K, M_PORTFOLIOS, backward_induction, build_frontier,
            };
            use market::calibration::Calibration;
            let params = DasDpParams {
                tier_weight_1: 0.5,
                tier_weight_2: 0.3,
                tier_weight_3: 0.2,
                initial_wealth: 1_000_000.0,
                tier_threshold_g1: 200_000.0,
                tier_threshold_g2: 500_000.0,
                tier_threshold_g3: 1_000_000.0,
            };
            let start_at = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
            let horizon_months = 12usize;
            let cashflows: Vec<(f64, f64)> = vec![(2_000.0, 1_000.0); horizon_months];
            let cal = Calibration::active();
            let frontier = build_frontier(cal, M_PORTFOLIOS);
            let w_max = K * params.initial_wealth;
            let g = [
                params.tier_threshold_g1,
                params.tier_threshold_g2,
                params.tier_threshold_g3,
            ];
            let w = [
                params.tier_weight_1,
                params.tier_weight_2,
                params.tier_weight_3,
            ];
            let policy = backward_induction(&frontier, &cashflows, w_max, I_MAX, &g, &w);
            DasDpStrategy::new(
                StrategyId("test-dp".into()),
                policy,
                w_max,
                I_MAX,
                horizon_months,
                start_at,
            )
        };
        let withdrawal = PlanScheduleWithdrawal::new(
            vec![1_000.0_f64; 12],
            vec![500.0_f64; 12],
            vec![2_000.0_f64; 12],
            Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        );
        let s = DasDpWithPlanSchedule::new(dp, withdrawal);
        let emits = s.emits();

        // Exactly 2 emitted kinds.
        assert_eq!(emits.len(), 2, "expected exactly 2 emitted kinds");
        // Both Withdrawal and Allocation are present.
        assert!(
            emits.contains(&ActionKind::Withdrawal),
            "Withdrawal missing from emits"
        );
        assert!(
            emits.contains(&ActionKind::Allocation),
            "Allocation missing from emits"
        );
        // No duplicates — a set-check via count.
        let withdrawal_count = emits
            .iter()
            .filter(|&&k| k == ActionKind::Withdrawal)
            .count();
        let allocation_count = emits
            .iter()
            .filter(|&&k| k == ActionKind::Allocation)
            .count();
        assert_eq!(withdrawal_count, 1);
        assert_eq!(allocation_count, 1);
    }

    #[test]
    fn parameter_space_equals_das_dp_parameter_space() {
        let composition_space = DasDpWithPlanSchedule::parameter_space();
        let das_dp_space = DasDpStrategy::parameter_space();

        assert_eq!(
            composition_space.dims.len(),
            das_dp_space.dims.len(),
            "parameter_space dim count mismatch"
        );
        assert_eq!(
            composition_space.dims.len(),
            3,
            "expected exactly 3 dims (3 tier weights)"
        );
        for (c, d) in composition_space.dims.iter().zip(das_dp_space.dims.iter()) {
            assert_eq!(c.name, d.name, "dim name mismatch");
            assert_eq!(c.min, d.min, "dim min mismatch for {}", c.name);
            assert_eq!(c.max, d.max, "dim max mismatch for {}", c.name);
            assert_eq!(c.kind, d.kind, "dim kind mismatch for {}", c.name);
        }
    }
}
