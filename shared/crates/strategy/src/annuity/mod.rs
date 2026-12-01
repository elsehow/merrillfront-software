//! Annuity (SPIA) cash-mechanics component (n7b, ADR 0051 + ADR 0057).
//!
//! A composable [`Strategy`](sim::strategy::Strategy) component that stacks a
//! single-premium immediate annuity onto any base withdrawal strategy via the
//! [`WithOverlay`](crate::overlay::WithOverlay) combinator (ADR 0111). Cash mechanics ONLY: the
//! premium is a pre-fold `Action::Trade` (L2) at the purchase month, the payout
//! is an L1 income stream registered via `Action::RegisterCashflowStream`
//! (`direction: In`; ADR 0057 + b4su amendment) that reaches the score through
//! `net_income_at_mfn` (ADR 0055). No
//! strategy-internal annuity-awareness (that is `merrillfront-tuem`, gated on
//! `4bnu`).
//!
//! Layout mirrors the action-domain split in `lib.rs`:
//! - [`product`] — `SpiaProduct` (Nominal / Graded).
//! - [`pricing`] — the loaded-actuarial-PV closed form + J&S-100 joint survival.
//! - [`policy`] — `AnnuityPolicy`, the `Strategy` component (+ its
//!   [`OverlayPolicy`](crate::overlay::OverlayPolicy) impl carrying the 4bnu
//!   floor-awareness `post_act` rewrite).

pub mod build;
pub mod policy;
pub mod pricing;
pub mod product;

pub use policy::{AnnuitantMember, AnnuityPathState, AnnuityPolicy};
pub use product::SpiaProduct;

/// Base strategy + OPTIONAL stacked annuity (n7b, ADR 0051 + ADR 0057):
/// [`WithOverlay`](crate::overlay::WithOverlay) over [`AnnuityPolicy`]. The
/// annuity contributes its premium `Trade` (runner L2 seam) + payout
/// registration (L1 ADR-0057 seam); the base owns the single fold. When no
/// component is passed, byte-identical to the bare base.
pub type WithAnnuity<Base> = crate::overlay::WithOverlay<Base, AnnuityPolicy>;
