//! Split-dial flex-defense sleeve (kptq3a): a USD-cash bucket sized to `N`
//! years of the household's FLEX plan, stacked on any base withdrawal strategy
//! via [`WithFlexDefenseSleeve`], with a DRAWDOWN-CONTINGENT spending rule.
//!
//! **Forcing case.** Every campaign arm applies ONE allocation to the whole
//! pot, so defending the flex plan costs median surplus ~1:1 — plan defense and
//! upside share one risk dial. This overlay splits the dial: a dedicated safe
//! sleeve pays the flex plan ONLY while the risk portfolio is in drawdown
//! (below its high-water mark), and refills to target ONLY at/above the HWM —
//! a sequence-risk-targeted spending source rather than a permanent allocation
//! drag. The contingent rule is the novel content; both triggers are
//! parameter-free (the single searched dim is the sleeve size `N`).
//!
//! **Pre-registered priors** (kptq3a; read any win against them): mechanical
//! bucket rules test as placebo (Estrada), and the HWM rule makes the payoff
//! path-dependent — the class Sharpe/Dybvig cost-efficiency (RISMAT ch. 15)
//! proves dominated in a frictionless complete market. The win condition lives
//! in that theorem's blind spots: path-dependent preference columns (YoY vol /
//! worst-year cut) and tax/instrument frictions. The
//! [`SleeveGate::Unconditional`] control arm is the path-independent twin that
//! discriminates the contingent rule from the generic safe-sleeve effect.
//!
//! Machinery is the overlay-managed bucket-sleeve pattern (sa3m, ADR 0068
//! §3/§4): a `Cash` overlay-managed account the base must not rebalance /
//! grow / draw (detach/reattach fold isolation), funded by a pre-fold sale +
//! fold credit two-leg split. The bucket is ALWAYS USD (no FX leg; sized to
//! the USD flex plan), draws are gated, and the refill clock is the HWM
//! condition, not an anniversary.
//!
//! Layout:
//! - [`policy`] — `FlexSleevePolicy`, the gated-bucket mechanics component +
//!   its [`OverlayPolicy`](crate::overlay::OverlayPolicy) impl (base-view
//!   masking, fold pre/post hooks, withdrawal-attribution rewrite — ADR 0111).
//! - [`build`] — `flex_sleeve_from_params` + the single `sleeve.flex_years`
//!   search dim.

pub mod build;
pub mod policy;

pub use policy::{FlexSleevePathState, FlexSleevePolicy, SleeveGate};

/// A base withdrawal+allocation strategy with an optional stacked
/// flex-defense sleeve (ADR 0111: the one
/// [`WithOverlay`](crate::overlay::WithOverlay) combinator over
/// [`FlexSleevePolicy`]). When a sleeve is present, the policy (a) emits the
/// refill funding sale through the pre-fold-trade seam, (b) masks the base's
/// act-time portfolio to bucket-free wealth, and (c) applies the gated draw +
/// refill credit around the base's single fold. With no component
/// (`flex_years == 0`), it is observationally the bare `Base`.
pub type WithFlexDefenseSleeve<Base> = crate::overlay::WithOverlay<Base, FlexSleevePolicy>;
