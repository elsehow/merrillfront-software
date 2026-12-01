//! `TpawAllocationWithPlanSchedule` — ADR 0026 named composition of
//! `TpawAllocation` (allocation) + `PlanScheduleWithdrawal` (withdrawal).
//!
//! The withdrawal schedule is fully determined by the plan's cashflow events;
//! the BO-searched parameters (`TpawParams`) drive only the TPAW allocation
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

use crate::plan_schedule_withdrawal::PlanScheduleWithdrawal;
use crate::tpaw::optimizable::TpawParams;
use crate::tpaw_allocation::{TpawAllocation, TpawAllocationPathState};
use sim::StrategyView;

// --- Struct ------------------------------------------------------------------

/// ADR 0026 named composition: TPAW allocation strategy paired with
/// a plan-scheduled withdrawal component.
///
/// `act()` calls `withdrawal` first (returns `Withdrawal`), then `allocation`
/// (returns `Allocation`). The combined action list always has exactly 2
/// elements in that order.
pub struct TpawAllocationWithPlanSchedule {
    pub allocation: TpawAllocation,
    pub withdrawal: PlanScheduleWithdrawal,
    /// Pre-built emits vec: [Withdrawal, Allocation].
    emits: Vec<ActionKind>,
}

impl TpawAllocationWithPlanSchedule {
    /// Construct from already-built components.
    pub fn new(allocation: TpawAllocation, withdrawal: PlanScheduleWithdrawal) -> Self {
        Self {
            allocation,
            withdrawal,
            emits: vec![ActionKind::Withdrawal, ActionKind::Allocation],
        }
    }
}

// --- Strategy impl -----------------------------------------------------------

/// Consumes no runner-injected builder seam — explicit no-op opt-in
/// (ADR 0111): the plan-schedule withdrawal is fixed and the
/// allocation leg carries no spending dial; injections are correctly ignored.
impl StrategySeams for TpawAllocationWithPlanSchedule {}

impl Strategy for TpawAllocationWithPlanSchedule {
    type PathState = TpawAllocationPathState;

    fn id(&self) -> StrategyId {
        StrategyId("tpaw_allocation_with_plan_schedule".into())
    }

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> TpawAllocationPathState {
        self.allocation.init_path(view, seed)
    }

    fn act<V: StrategyView>(
        &self,
        view: &V,
        state: &TpawAllocationPathState,
        t: Timestamp,
        seed: u64,
    ) -> Vec<Action> {
        // Withdrawal first, then allocation — order matches emits().
        let mut actions = self.withdrawal.act(view, &(), t, seed);
        actions.extend(self.allocation.act(view, state, t, seed));
        actions
    }

    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _state: &TpawAllocationPathState,
        actions: &[Action],
        view: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let m = {
            let offset = t.months_since(self.withdrawal.start_at) as usize;
            offset.min(self.withdrawal.essential_by_month.len().saturating_sub(1))
        };

        // Extract stock_fraction and per-account overrides from the Allocation
        // action emitted by the TPAW allocation component.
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
        // TpawAllocation wraps TpawStrategy but TpawAllocationPathState
        // only carries per_month (not expected_run), so we cannot call
        // single_month_with_rate_recovery here. Use direct blended-return
        // math — same approach as DasDpWithPlanSchedule::fold_portfolio.
        let stocks_symbol = Symbol::new("SYNTH_STOCKS");
        let bonds_symbol = Symbol::new("SYNTH_BONDS");
        let market = view.market();
        let r_stocks = market
            .latest_return_f64(&stocks_symbol)
            .expect("fold_portfolio requires SYNTH_STOCKS return at turn t");
        let r_bonds = market
            .latest_return_f64(&bonds_symbol)
            .expect("fold_portfolio requires SYNTH_BONDS return at turn t");

        let sf = stock_fraction as f64;
        let new_balance = net * (1.0 + sf * r_stocks + (1.0 - sf) * r_bonds);

        // Per-account writes (merrillfront-1p9). Fold into `prior` rather
        // than minting a fresh single-account state each turn: single-account
        // absorbs `new_balance` verbatim (aggregate unchanged), multi-account
        // distributes returns/withdrawal/income per account.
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

impl OptimizableStrategy for TpawAllocationWithPlanSchedule {
    /// BO searches only the TPAW allocation parameters; the withdrawal
    /// schedule is fully determined by the plan.
    type Params = TpawParams;

    fn parameter_space() -> ParameterSpace {
        TpawAllocation::parameter_space()
    }

    fn from_params(
        params: TpawParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let allocation = TpawAllocation::from_params(params, plan, prefs)?;
        let withdrawal = PlanScheduleWithdrawal::from_params((), plan, prefs)?;
        Ok(TpawAllocationWithPlanSchedule::new(allocation, withdrawal))
    }
}

// --- Tests -------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use sim::optimizable::OptimizableStrategy;

    #[test]
    fn parameter_space_matches_tpaw_allocation() {
        let comp_ps = TpawAllocationWithPlanSchedule::parameter_space();
        let alloc_ps = TpawAllocation::parameter_space();
        assert_eq!(
            comp_ps.dims.len(),
            alloc_ps.dims.len(),
            "parameter_space dim count mismatch"
        );
        for (c, a) in comp_ps.dims.iter().zip(alloc_ps.dims.iter()) {
            assert_eq!(c.name, a.name, "dim name mismatch");
            assert_eq!(c.min, a.min, "dim min mismatch for {}", c.name);
            assert_eq!(c.max, a.max, "dim max mismatch for {}", c.name);
        }
    }
}
