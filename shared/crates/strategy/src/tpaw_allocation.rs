use crate::tpaw::{optimizable::TpawParams, precompute::TpawPerMonthEntry, strategy::TpawStrategy};
use domain::time::Timestamp;
use events::EventLog;
use events::StrategyId;
use preference::PreferenceSnapshot;
use sim::StrategyView;
use sim::{
    action::{Action, ActionKind, AllocationDecision},
    optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError},
    strategy::Strategy,
};

pub struct TpawAllocationPathState {
    pub per_month: Vec<TpawPerMonthEntry>,
}

pub struct TpawAllocation {
    pub(crate) inner: TpawStrategy,
}

impl Strategy for TpawAllocation {
    type PathState = TpawAllocationPathState;

    fn id(&self) -> StrategyId {
        StrategyId("tpaw_allocation".into())
    }

    fn init_path<V: StrategyView>(&self, view: &V, seed: u64) -> TpawAllocationPathState {
        let full = self.inner.init_path(view, seed);
        TpawAllocationPathState {
            per_month: full.per_month,
        }
    }

    fn emits(&self) -> &[ActionKind] {
        &[ActionKind::Allocation]
    }

    fn act<V: StrategyView>(
        &self,
        _view: &V,
        state: &TpawAllocationPathState,
        t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        let m = (t.months_since(self.inner.start_at) as usize)
            .min(self.inner.horizon_months.saturating_sub(1));
        let sf = state.per_month[m].stock_allocation_total_portfolio;
        vec![Action::Allocation(AllocationDecision {
            stock_fraction: sf,
            per_account: std::collections::BTreeMap::new(),
        })]
    }
}

impl TpawAllocation {
    /// Returns the planning horizon in months.
    pub fn horizon_months(&self) -> usize {
        self.inner.horizon_months
    }
}

impl OptimizableStrategy for TpawAllocation {
    type Params = TpawParams;

    fn parameter_space() -> ParameterSpace {
        TpawStrategy::parameter_space()
    }

    fn from_params(
        params: TpawParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let inner = TpawStrategy::from_params(params, plan, prefs)?;
        Ok(Self { inner })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim::optimizable::OptimizableStrategy;

    #[test]
    fn parameter_space_matches_tpaw() {
        use crate::tpaw::strategy::TpawStrategy;
        let ta_ps = TpawAllocation::parameter_space();
        let tpaw_ps = TpawStrategy::parameter_space();
        assert_eq!(ta_ps.dims.len(), tpaw_ps.dims.len());
        for (a, b) in ta_ps.dims.iter().zip(tpaw_ps.dims.iter()) {
            assert_eq!(a.name, b.name);
            assert_eq!(a.min, b.min);
            assert_eq!(a.max, b.max);
        }
    }
}
