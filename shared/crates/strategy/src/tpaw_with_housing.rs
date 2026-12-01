//! `TpawWithHousing` — bare TPAW STACKED with the household's selected owned
//! homes (ADR 0074 v4 inc4 Step C). The buy-side analogue of
//! [`TpawWithDisabilityInsurance`](crate::tpaw_with_di::TpawWithDisabilityInsurance).
//!
//! The base is [`TpawStrategy`](crate::tpaw::TpawStrategy), composed with the
//! [`HousingPolicy`](crate::housing::HousingPolicy) `Vec` built from the plan
//! log's buyable-home catalogue + a tenure×tier **selection**
//! ([`housing_policies_from_log`](crate::housing::housing_policies_from_log)) via
//! [`WithHousingPlan`](crate::housing::WithHousingPlan).
//!
//! There are **no housing BO dims** (ADR 0074 Decision 4): the homes are a
//! configured product (the catalogue is compiled from `housing_needs`), and a
//! plan ENGAGES them by naming `(phase, tier)` pairs in its selection — an
//! enumerated arm, not a search. The parameter space is therefore exactly TPAW's
//! (γ, tilt, ρ); an EMPTY selection — the all-rent arm — makes this
//! BYTE-IDENTICAL to bare `TpawStrategy` (empty policy `Vec`). This keeps
//! rent-vs-buy a strategy comparison on ONE config (ADR 0074 Context §1), never a
//! config fork.
//!
//! **Base choice.** The base must be income-responsive — the imputed-rent
//! dividend reaches the household as a live-income credit through the runner's
//! cashflow registration, which only moves wealth/consumption on a strategy whose
//! fold reads `live_income` (ADR 0055). `TpawStrategy` is.

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::housing::{HousingSelection, WithHousingPlan, housing_policies_from_log};
use crate::tpaw::{TpawParams, TpawStrategy};

/// Union of the TPAW base's params + the housing **selection** (which homes the
/// arm owns). Serde-flattened so a trial JSON carries γ/tilt/ρ at the top level
/// and the selection under a `housing` key. The selection carries no search dims
/// (ADR 0074 Decision 4); a `goal-rank`/grid sweep varies only the TPAW dims.
#[derive(Debug, Clone, serde::Deserialize)]
pub struct TpawWithHousingParams {
    #[serde(flatten)]
    pub tpaw: TpawParams,
    /// The tenure×tier choice. Absent / `{ "buy": [] }` ⇒ the all-rent identity
    /// arm.
    #[serde(default)]
    pub housing: HousingSelection,
}

/// Bare TPAW + the household's selected owned homes (the buy arm). An empty
/// selection is byte-identical to bare TPAW (the all-rent identity arm).
pub struct TpawWithHousing(WithHousingPlan<TpawStrategy>);

impl_strategy_newtype!(TpawWithHousing, WithHousingPlan<TpawStrategy>);

impl OptimizableStrategy for TpawWithHousing {
    /// The parameter space is exactly the base's — housing carries no search
    /// dims (the homes are a configured, enumerated product, ADR 0074 Dec 4).
    type Params = TpawWithHousingParams;
    fn parameter_space() -> ParameterSpace {
        TpawStrategy::parameter_space()
    }
    fn from_params(
        params: TpawWithHousingParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let base = TpawStrategy::from_params(params.tpaw, plan, prefs)?;
        // One HousingPolicy per selected (phase, tier); empty selection ⇒
        // byte-identical to the bare base.
        let homes = housing_policies_from_log(plan, &params.housing)?;
        Ok(TpawWithHousing(WithHousingPlan::new(base, homes)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameter_space_is_exactly_tpaw_no_housing_dims() {
        let base = TpawStrategy::parameter_space();
        let composed = TpawWithHousing::parameter_space();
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
        let bare: TpawWithHousingParams = serde_json::from_value(serde_json::json!({
            "gamma": 2.0, "additional_spending_tilt": 0.0, "time_preference": 0.0
        }))
        .expect("bare params parse");
        assert!(bare.housing.is_empty());

        // A buy selection under the `housing` key.
        let buy: TpawWithHousingParams = serde_json::from_value(serde_json::json!({
            "gamma": 2.0, "additional_spending_tilt": 0.0, "time_preference": 0.0,
            "housing": { "buy": [{ "phase": "family", "tier": "Floor" }] }
        }))
        .expect("buy params parse");
        assert_eq!(buy.housing.buy.len(), 1);
        assert_eq!(buy.housing.buy[0].phase.as_str(), "family");
    }
}
