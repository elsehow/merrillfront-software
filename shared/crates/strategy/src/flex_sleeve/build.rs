//! Shared construction of the optional flex-defense sleeve overlay
//! ([`FlexSleevePolicy`]) from trial params (kptq3a). Used by every
//! `*WithFlexDefenseSleeve` composition's `from_params` so the build logic
//! lives in ONE place.
//!
//! The ONLY searched dim is `sleeve.flex_years` (`N`), the sleeve size in
//! years of the household's flex plan. There is **no second tunable
//! parameter** (the standing rule): the drawdown/HWM triggers are
//! parameter-free by design, the gate mode is a STRATEGY choice (split-dial
//! arm vs the unconditional placebo control — both arms share the single `N`
//! axis so `split-dial − unconditional` isolates the contingent rule), and
//! the sleeve's cost is endogenous to γ via the Merton safe budget (the ADR
//! 0068 §4 argument carries over). `N == 0` ⇒ no overlay ⇒ byte-identical to
//! the bare base.

use sim::optimizable::StrategyConstructionError;

use super::policy::{FlexSleevePolicy, SleeveGate};

/// The flex-sleeve overlay's BO axis (the `sleeve.*` search prefix, ADR 0026
/// prefixed param-union). Flattened into each composition's `Params`.
/// `flex_years == 0` ⇒ no overlay (byte-identical to bare).
#[derive(Debug, Clone, Copy, serde::Deserialize)]
pub struct FlexSleeveParams {
    /// Years of the flex plan to hold in the sleeve. Continuous search axis
    /// `[0, 3]` (kptq3a); `0` = no sleeve (no bucket → byte-identical to
    /// bare). Clamped `≥ 0`; NOT rounded (a fractional year is a meaningful
    /// sleeve size). Gate-neutral: BOTH the split-dial arm and the
    /// unconditional control search this single dim.
    #[serde(rename = "sleeve.flex_years")]
    pub flex_years: f64,
}

/// The `sleeve.*` BO dims appended to a base strategy's parameter space.
/// Shared by both gate arms. ONE dim — `N` (the sleeve size).
pub(crate) fn flex_sleeve_param_dims() -> Vec<sim::optimizable::ParameterBound> {
    use sim::optimizable::{ParameterBound, ParameterKind};
    vec![ParameterBound {
        name: "sleeve.flex_years".into(),
        min: 0.0,
        max: 3.0,
        kind: ParameterKind::Continuous,
    }]
}

/// Build the optional flex-defense sleeve overlay for a composition, with the
/// given draw/refill `gate` ([`SleeveGate::DrawdownContingent`] = the
/// split-dial arm; [`SleeveGate::Unconditional`] = the placebo control).
/// Returns `Ok(None)` when `flex_years <= 0` (the byte-identity
/// short-circuit).
pub fn flex_sleeve_from_params(
    params: FlexSleeveParams,
    gate: SleeveGate,
) -> Result<Option<FlexSleevePolicy>, StrategyConstructionError> {
    if params.flex_years <= 0.0 {
        return Ok(None);
    }
    Ok(Some(FlexSleevePolicy::new(params.flex_years, gate)))
}
