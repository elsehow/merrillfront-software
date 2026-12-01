//! `TpawgWithHousing` — the **risk-wealth dial** (`tpawg`, ADR 0085) STACKED with
//! the household's selected owned homes (ADR 0074 v4 inc4 Step G).
//!
//! Identical in structure to [`TpawWithHousing`](crate::tpaw_with_housing::TpawWithHousing),
//! except the base is [`TpawgStrategy`](crate::tpawg::TpawgStrategy) — the
//! production risk-wealth dial — rather than bare [`TpawStrategy`](crate::tpaw::TpawStrategy).
//!
//! ## Why a separate composition (the Step-G base-parity fix)
//!
//! The advised/canonical baseline is `tpawg`, and the inc4 parity bridge ran the
//! all-rent arm on `tpawg`. The rent-vs-buy **dominance report** therefore needs
//! its buy arms on the SAME base, or the comparison confounds tenure (rent vs buy)
//! with the funding rule (dial vs no-dial). `tpaw-with-housing` wraps plain `tpaw`;
//! this wraps `tpawg`, so `tpawg-with-housing` with an EMPTY selection is
//! byte-identical to bare `tpawg` (the all-rent identity arm the parity bridge
//! scored), and a buy selection is the same household under the same dial that
//! also owns the named `(phase, tier)` homes.
//!
//! Like `tpaw-with-housing`: NO housing search dims (ADR 0074 Decision 4) — the
//! parameter space is exactly TPAW's; the homes are a configured product engaged
//! by naming `(phase, tier)` pairs. `TpawgStrategy` forwards the live-income seam
//! (the imputed-rent dividend reaches the household as a live-income credit, ADR
//! 0055) through `impl_strategy_newtype!` to its inner `TpawStrategy`, so the base
//! is income-responsive exactly as the tpaw base is.

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::housing::{HousingSelection, WithHousingPlan, housing_policies_from_log};
use crate::tpaw::TpawParams;
use crate::tpawg::TpawgStrategy;

/// Union of the `tpawg` base's params (exactly TPAW's: γ/tilt/ρ) + the housing
/// **selection** (which homes the arm owns). Serde-flattened so a trial JSON
/// carries the TPAW dims at the top level and the selection under a `housing` key.
#[derive(Debug, Clone, serde::Deserialize)]
pub struct TpawgWithHousingParams {
    #[serde(flatten)]
    pub tpaw: TpawParams,
    /// The tenure×tier choice. Absent / `{ "buy": [] }` ⇒ the all-rent identity
    /// arm (byte-identical to bare `tpawg`).
    #[serde(default)]
    pub housing: HousingSelection,
}

/// The risk-wealth dial + the household's selected owned homes (the buy arm). An
/// empty selection is byte-identical to bare `tpawg` (the all-rent identity arm).
pub struct TpawgWithHousing(WithHousingPlan<TpawgStrategy>);

impl_strategy_newtype!(TpawgWithHousing, WithHousingPlan<TpawgStrategy>);

impl OptimizableStrategy for TpawgWithHousing {
    /// The parameter space is exactly the base's — housing carries no search dims
    /// (the homes are a configured, enumerated product, ADR 0074 Dec 4).
    type Params = TpawgWithHousingParams;
    fn parameter_space() -> ParameterSpace {
        TpawgStrategy::parameter_space()
    }
    fn from_params(
        params: TpawgWithHousingParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let base = TpawgStrategy::from_params(params.tpaw, plan, prefs)?;
        // One HousingPolicy per selected (phase, tier); empty selection ⇒
        // byte-identical to the bare dial.
        let homes = housing_policies_from_log(plan, &params.housing)?;
        Ok(TpawgWithHousing(WithHousingPlan::new(base, homes)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameter_space_is_exactly_tpaw_no_housing_dims() {
        let base = TpawgStrategy::parameter_space();
        let composed = TpawgWithHousing::parameter_space();
        assert_eq!(composed.dims.len(), base.dims.len());
        let names: Vec<&str> = composed.dims.iter().map(|d| d.name.as_str()).collect();
        assert!(
            !names.iter().any(|n| n.starts_with("housing")),
            "housing is a configured product (ADR 0074 Dec 4) — no housing.* search dims"
        );
    }

    #[test]
    fn params_deserialize_with_and_without_selection() {
        // No housing key ⇒ all-rent identity arm.
        let bare: TpawgWithHousingParams = serde_json::from_value(serde_json::json!({
            "gamma": 2.0, "additional_spending_tilt": 0.0, "time_preference": 0.0
        }))
        .expect("bare params parse");
        assert!(bare.housing.is_empty());

        // A buy selection under the `housing` key.
        let buy: TpawgWithHousingParams = serde_json::from_value(serde_json::json!({
            "gamma": 2.0, "additional_spending_tilt": 0.0, "time_preference": 0.0,
            "housing": { "buy": [{ "phase": "family", "tier": "Upgrade" }] }
        }))
        .expect("buy params parse");
        assert_eq!(buy.housing.buy.len(), 1);
        assert_eq!(buy.housing.buy[0].phase.as_str(), "family");
    }
}
