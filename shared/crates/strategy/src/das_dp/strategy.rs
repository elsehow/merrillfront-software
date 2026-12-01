//! `DasDpStrategy` — implements `Strategy` by indexing into the precomputed
//! policy table from `backward_induction`. Each turn, the current portfolio
//! balance is quantised to a wealth-grid index and the corresponding
//! stock-fraction is emitted as an `Allocation` action.

use domain::time::Timestamp;
use events::StrategyId;
use sim::StrategyView;
use sim::action::{Action, ActionKind, AllocationDecision};
use sim::strategy::Strategy;
use std::collections::BTreeMap;

/// Das (2020) DP strategy. Carries the flat policy table produced by
/// `backward_induction` and the grid parameters needed to look up the correct
/// entry at runtime.
pub struct DasDpStrategy {
    pub(super) id: StrategyId,
    /// Flat policy table: `policy[t * i_max + i]` → stock-fraction for
    /// time-step `t` and wealth-grid index `i`.
    pub(super) policy: Vec<f32>,
    /// Maximum wealth value on the grid (wealth ≥ w_max clamps to i_max-1).
    pub(super) w_max: f64,
    /// Number of wealth-grid points.
    pub(super) i_max: usize,
    /// Number of time-steps in the policy table.
    pub(super) t_max: usize,
    /// Timestamp of the first simulation turn; used to compute the
    /// month-offset index on each `act` call.
    pub(super) start_at: Timestamp,
    /// Action kinds emitted by this strategy (Allocation only).
    emits: Vec<ActionKind>,
}

impl DasDpStrategy {
    /// Number of time-steps in the policy table (= planning horizon in months).
    pub fn horizon_months(&self) -> usize {
        self.t_max
    }

    /// Construct a `DasDpStrategy` from the outputs of `backward_induction`.
    pub fn new(
        id: StrategyId,
        policy: Vec<f32>,
        w_max: f64,
        i_max: usize,
        t_max: usize,
        start_at: Timestamp,
    ) -> Self {
        Self {
            id,
            policy,
            w_max,
            i_max,
            t_max,
            start_at,
            emits: vec![ActionKind::Allocation],
        }
    }
}

impl Strategy for DasDpStrategy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        self.id.clone()
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) {}

    fn emits(&self) -> &[ActionKind] {
        &self.emits
    }

    fn act<V: StrategyView>(&self, view: &V, _state: &(), t: Timestamp, _seed: u64) -> Vec<Action> {
        let m = (t.months_since(self.start_at) as usize).min(self.t_max - 1);
        let w = view.portfolio().balance_f64();
        let i = ((w / self.w_max * (self.i_max - 1) as f64) as usize).min(self.i_max - 1);
        let sf = self.policy[m * self.i_max + i];
        vec![Action::Allocation(AllocationDecision {
            stock_fraction: sf,
            per_account: BTreeMap::new(),
        })]
    }
}
