//! Individual disability-insurance (IDI) cash-mechanics component (b4su;
//! CONFIGURED per-owner product per ADR 0070).
//!
//! A composable [`Strategy`](sim::strategy::Strategy) component that stacks a
//! CONFIGURED IDI overlay onto any base withdrawal strategy via
//! [`WithDisabilityInsurance`]. It hedges the disability hazard's income loss,
//! conditioning on the `DisabilitySampler`'s `Disabled` state +
//! `residual_loss_fraction` (read off the log). The product (premium + benefit +
//! terms) is vendored from the `household.yaml` `disability_insurance:` block,
//! NOT derived or BO-searched (ADR 0070); DI is an on/off intervention.
//!
//! Cash mechanics ONLY, both reaching the L1 cashflow ledger through
//! `Action::RegisterCashflowStream` (the runner synthesizes + folds at step 3c —
//! the income→either-ledger-side generalization of the annuity's ADR 0057 seam):
//! - the **premium** is an essential expense (`Out`) while in-force + not on
//!   claim (waiver-of-premium), reaching the score through `essential_per_month`;
//! - the **benefit** is income (`In`) each disabled month past the elimination
//!   period, residual-scaled (`product::DiTerms::scaled_benefit`), reaching the
//!   score through `net_income_at_mfn` (ADR 0055).
//!
//! The "value of DI" reads off the bare-vs-`+DI` essential-CVaR gap.
//!
//! Layout mirrors `annuity/` + `life/`:
//! - [`product`] — `DiTerms` + the residual-rider benefit mechanic.
//! - [`policy`] — `DisabilityInsurancePolicy`, the `Strategy` component.
//! - [`build`] — `di_policies_from_log` (config-driven construction).

pub mod build;
pub mod policy;
pub mod product;

pub use policy::{DiPathState, DisabilityInsurancePolicy};
pub use product::DiTerms;

/// Base strategy + ZERO-OR-MORE per-insured own-occ IDI policies (b4su, ADR
/// 0057 amendment + ADR 0051; generalized to multiple insureds by 5h34):
/// [`WithOverlay`](crate::overlay::WithOverlay) over
/// [`DisabilityInsurancePolicy`] — one policy per configured insured member. Each policy
/// contributes its premium (`Out`, essential) + benefit (`In`) L1
/// registrations through the runner's step-3c seam; the base owns the single
/// fold. An empty `Vec` is byte-identical to the bare base.
pub type WithDisabilityInsurance<Base> =
    crate::overlay::WithOverlay<Base, DisabilityInsurancePolicy>;
