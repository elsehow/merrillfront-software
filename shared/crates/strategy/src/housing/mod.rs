//! Housing — the buy side of the rent-vs-buy decision (ADR 0074, v4 inc3).
//!
//! Mirrors the annuity / DI / life overlay families: a configured product
//! (here, owning a home over a need phase) that stacks onto any base withdrawal
//! strategy via [`WithOverlay`](crate::overlay::WithOverlay), the all-rent arm an
//! identity overlay (zero components ⇒ byte-identical to the bare base).
//!
//! Layout (built incrementally across inc3):
//! - [`mortgage`] — the pure amortization core: a `Mortgage` projects to the
//!   system's first signed (negative-quantity) CAD bond position; this module is
//!   the payment + outstanding-balance arithmetic with the Canadian
//!   semi-annual-compounding convention and the 5-year renewal re-strike.
//!
//! Still to land in inc3: the home asset + mortgage net-worth projection (Step
//! B), the `HousingPolicy` overlay carrying the down-payment trade + imputed-rent
//! dividend + carrying-cost streams (Step C), and the plan-loader cutover (Step
//! D). Sale-time tax is inc5.

pub mod build;
pub mod mortgage;
pub mod policy;
pub mod product;

pub use build::{
    HousingSelection, HousingSelectionEntry, housing_policies_from_log, plan_has_housing_buy,
};
pub use mortgage::{Mortgage, MortgageSchedule, RateConvention};
pub use policy::{HousingPathState, HousingPolicy};
pub use product::{HomePurchase, HousingPhase, PurchaseWindow};

/// Base strategy + OPTIONAL owned-home overlay (ADR 0074, v4 inc3):
/// [`WithOverlay`](crate::overlay::WithOverlay) over [`HousingPolicy`]. The
/// housing component contributes its down-payment `Trade` (runner L2 seam) +
/// per-turn `SetHousingPosition` (the net-worth ledger); the base owns the single
/// fold. With no component (the all-rent arm) it is byte-identical to the bare
/// base — the `fraction == 0` identity discipline.
pub type WithHousingPlan<Base> = crate::overlay::WithOverlay<Base, HousingPolicy>;
