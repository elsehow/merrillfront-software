//! Life-insurance cash-mechanics component (zrxu, ADR 0058 + ADR 0051).
//!
//! A composable [`Strategy`](sim::strategy::Strategy) component that stacks a
//! life-insurance policy (Term or Permanent) onto any base withdrawal strategy
//! via [`WithLifeInsurance`]. A PURE L3 overlay (ADR 0051 §2): the premium is a
//! post-fold `Action::ExogenousDebit { InsurancePremium }` each in-force turn,
//! the death benefit a post-fold `Action::ExogenousCredit { InsuranceProceeds }`
//! at the insured's death (ADR 0058). It touches neither the demand schedule nor
//! the income stream, so it composes cleanly onto ANY base — including the Das
//! DP lattice (unlike the annuity).
//!
//! Layout mirrors the annuity module:
//! - [`product`] — `LifeProduct` (Term / Permanent).
//! - [`pricing`] — the loaded level-premium solve, on the shared
//!   `crate::actuarial_pv` kernel.
//! - [`policy`] — `LifeInsurancePolicy`, the `Strategy` component.
//! - [`build`] — `life_from_params` + the `InsureWhom` curated study axis.

pub mod build;
pub mod policy;
pub mod pricing;
pub mod product;

pub use build::{InsureWhom, LifeParams, life_from_params};
pub use policy::{InsuredMember, LifeInsurancePolicy, LifePathState};
pub use product::LifeProduct;

/// Base strategy + OPTIONAL stacked life policy (zrxu, ADR 0058 + ADR 0051):
/// [`WithOverlay`](crate::overlay::WithOverlay) over [`LifeInsurancePolicy`].
/// A PURE L3 overlay: premium `ExogenousDebit` + (on death) proceeds
/// `ExogenousCredit` through the runner's post-fold seam; the base owns the
/// single fold. A life premium `ExogenousDebit` coexists with the tax
/// rewriter's settlement `ExogenousDebit` (both non-exclusive L3). When no
/// component is passed, byte-identical to the bare base.
pub type WithLifeInsurance<Base> = crate::overlay::WithOverlay<Base, LifeInsurancePolicy>;
