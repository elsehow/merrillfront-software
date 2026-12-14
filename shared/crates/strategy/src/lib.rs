//! Concrete strategy families that consume the `Strategy` trait + `Action`
//! types from `crates/sim/`.
//!
//! ## Module layout
//!
//! - `withdrawal/` — strategy-agnostic withdrawal-domain primitives +
//!   recorded outputs (`MonthResult`, `RunResult`). Shared across every
//!   concrete withdrawal strategy.
//! - `tpaw/` — `TpawStrategy` (selective port of `bengmathew/tpaw`'s
//!   withdrawal/allocation math). Phase 1d.5–1d.6.
//! - `spaw/` — `SpawStrategy` (Static-Plus-Adjustment Withdrawal,
//!   selective port). Phase 1d.10.
//!
//! The split is by **action domain**: future action domains
//! (`annuity/` in v0.11, `disability/` in v0.12, ...) sit as parallel
//! siblings of `withdrawal/`, not nested under or shared with it. See
//! `withdrawal/mod.rs` for the naming rationale.
//!
//! See [ADR 0002](../../../docs/architecture/decisions/0002-sampler-strategy-per-turn-unbundle-tpaw.md)
//! for the selective-port rationale; the strategy *trait* lives in `sim/`
//! to avoid a circular dep with `MCRunner` (see the Phase 1d.4 plan and
//! the canonical doc's § Workspace layout for that refinement).

/// Emit the `Strategy` impl for a single-field newtype wrapper that forwards
/// every `Strategy` method to its inner `self.0`.
///
/// The `_with_di` / `_with_annuity` / `_with_plan_schedule`
/// wrappers (and the per-base `*_annuity_composition!`
/// macros) are all
/// `struct W(Inner)` where `Inner: Strategy` and the wrapper's job is purely to
/// be a distinct named type carrying a curated product/whom axis — the `Strategy`
/// behavior is verbatim delegation. This macro is that delegation, once.
///
/// `$name` is the wrapper struct; `$inner` is the wrapped type (e.g.
/// `WithLifeInsurance<SpawStrategy>`). It forwards the COMPLETE `Strategy`
/// surface — `PathState`, `id`, `emits`, `init_path`, `act`, `events_bring`,
/// `fold_portfolio` — so the expansion is byte-for-byte the hand-rolled block
/// it replaces.
///
/// The runner→strategy builder seams (ADR 0080 / 0081 D1 / 0091) are NOT
/// forwarded here: the macro implements
/// [`DecoratesStrategy`](sim::strategy::DecoratesStrategy), and the single
/// blanket impl in `sim::strategy` forwards every
/// [`StrategySeams`](sim::strategy::StrategySeams) method to `self.0` (ADR
/// 0111 — the tzfe3v hand-copied forwarding block, written once).
macro_rules! impl_strategy_newtype {
    ($name:ty, $inner:ty) => {
        impl sim::strategy::Strategy for $name {
            type PathState = <$inner as sim::strategy::Strategy>::PathState;
            fn id(&self) -> events::StrategyId {
                self.0.id()
            }
            fn emits(&self) -> &[sim::action::ActionKind] {
                self.0.emits()
            }
            fn init_path<V: sim::StrategyView>(&self, view: &V, seed: u64) -> Self::PathState {
                self.0.init_path(view, seed)
            }
            fn act<V: sim::StrategyView>(
                &self,
                view: &V,
                state: &Self::PathState,
                t: domain::time::Timestamp,
                seed: u64,
            ) -> Vec<sim::action::Action> {
                self.0.act(view, state, t, seed)
            }
            fn events_bring<V: sim::StrategyView>(
                &self,
                view: &V,
                state: &Self::PathState,
                t: domain::time::Timestamp,
                seed: u64,
            ) -> Vec<sim::action::Action> {
                self.0.events_bring(view, state, t, seed)
            }
            fn fold_portfolio<V: sim::StrategyView>(
                &self,
                prior: sim::portfolio_state::PortfolioState,
                state: &Self::PathState,
                actions: &[sim::action::Action],
                view: &V,
                t: domain::time::Timestamp,
            ) -> sim::portfolio_state::PortfolioState {
                self.0.fold_portfolio(prior, state, actions, view, t)
            }
        }

        impl sim::strategy::DecoratesStrategy for $name {
            type Base = $inner;
            fn base(&self) -> &$inner {
                &self.0
            }
            fn map_base(self, f: impl FnOnce($inner) -> $inner) -> Self {
                Self(f(self.0))
            }
        }
    };
}

pub(crate) mod actuarial_pv;
pub mod annuity;
pub mod das_dp;
pub mod das_dp_with_plan_schedule;
pub mod disability_insurance;
pub mod fixed_plan;
pub mod flex_sleeve;
pub(crate) mod funding;
pub mod housing;
pub mod kaplan;
pub mod life;
pub mod overlay;
pub mod plan_schedule_withdrawal;
pub mod spaw;
pub mod spaw_with_di;
pub mod tpaw;
pub mod tpaw_allocation;
pub mod tpaw_allocation_with_plan_schedule;
pub mod tpaw_spend_fixed_alloc;
pub mod tpaw_with_di;
pub mod tpaw_with_di_diag;
pub mod tpaw_with_flex_sleeve;
pub mod tpaw_with_housing;
pub mod withdrawal;

pub use annuity::{AnnuityPolicy, SpiaProduct, WithAnnuity};
pub use das_dp_with_plan_schedule::DasDpWithPlanSchedule;
pub use disability_insurance::{DiTerms, DisabilityInsurancePolicy, WithDisabilityInsurance};
pub use flex_sleeve::{FlexSleevePolicy, SleeveGate, WithFlexDefenseSleeve};
pub use housing::{
    HomePurchase, HousingPhase, HousingPolicy, HousingSelection, HousingSelectionEntry, Mortgage,
    MortgageSchedule, RateConvention, WithHousingPlan, housing_policies_from_log,
    plan_has_housing_buy,
};
pub use kaplan::{
    KaplanBudgetStrategy, KaplanBudgetT55, KaplanBudgetT75, KaplanBudgetT100, KaplanHousingT55,
    KaplanHousingT75, KaplanHousingT100, KaplanParams, KaplanWithHousingParams,
};
pub use life::{InsureWhom, LifeInsurancePolicy, LifeProduct, WithLifeInsurance};
pub use overlay::{OverlayPolicy, WithOverlay};
pub use spaw_with_di::SpawWithDisabilityInsurance;
pub use tpaw_allocation::TpawAllocation;
pub use tpaw_allocation_with_plan_schedule::TpawAllocationWithPlanSchedule;
pub use tpaw_spend_fixed_alloc::{
    FixedAllocE75, FixedAllocE75H, FixedAllocE87, FixedAllocE87H, FixedAllocE90, FixedAllocE90H,
    FixedAllocE100, FixedAllocE100H, FixedAllocWithHousingParams, TpawSpendFixedAlloc,
};
pub use tpaw_with_di::TpawWithDisabilityInsurance;
pub use tpaw_with_flex_sleeve::{
    TpawFlexSleeveParams, TpawWithFlexDefenseSleeve, TpawWithUnconditionalFlexSleeve,
};
pub use tpaw_with_housing::{TpawWithHousing, TpawWithHousingParams};

pub mod conditional_plan;
