//! The Kaplan θ arms STACKED with the household's selected owned homes
//! (ADR 0122 follow-on; the `tpawg-with-housing` composition pattern).
//!
//! The canonical plan carries the home-purchase catalogue, and the inc5b
//! guardrail refuses every bare arm on such a plan (a strategy wearing no
//! housing overlay silently ignores the buy — a misleading all-rent result).
//! The tk 7q3vr8 dominance report therefore needs the Kaplan arms in this
//! composition: same θ arm, wearing [`WithHousingPlan`] so the configured
//! `(phase, tier, rung)` homes are actually bought, carried, and credited.
//!
//! Like the tpaw compositions: NO housing search dims (ADR 0074 Decision 4) —
//! the parameter space is exactly the base arm's (empty); the homes are a
//! configured product engaged per trial (`housing` key, or `finplan score
//! --housing_buy_rung <n>`). An EMPTY selection is byte-identical to the bare
//! arm — the all-rent identity leg.
//!
//! ## Modeling coarseness (documented, deliberate)
//!
//! The month's FUNDING is live (`KaplanBudgetStrategy::live_triple`): the
//! overlay-registered carrying costs and mortgage are funded as essentials,
//! and the imputed-rent dividend credits as live income. But the Kaplan
//! BALANCE SHEET (H, L_ess, Δ — the CD budget and the allocation) is
//! extracted from the PLAN's schedules at construction and does not reprice
//! for tenure: the arm allocates as the rent household while the sim owns
//! the home. Tenure-aware balance-sheet extraction is kaplan-ldi territory
//! (tk 6hya54, where the home is an explicit liability-matching asset), not
//! a patch to bolt on here.

use events::{EventLog, StrategyId};
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::housing::{HousingSelection, WithHousingPlan, housing_policies_from_log};

use super::strategy::{KaplanBudgetStrategy, KaplanParams};

/// The Kaplan dials (all serde-defaulted; the vanilla arm searches nothing) +
/// the housing **selection**. Serde-flattened so a trial JSON carries ρ/η/βs at
/// the top level and the selection under a `housing` key — the same shape as
/// `TpawgWithHousingParams`, and what `--housing_buy_rung` injects into.
#[derive(Debug, Clone, serde::Deserialize)]
pub struct KaplanWithHousingParams {
    #[serde(flatten)]
    pub kaplan: KaplanParams,
    /// The tenure×tier choice. Absent / empty ⇒ the all-rent identity leg
    /// (byte-identical to the bare θ arm).
    #[serde(default)]
    pub housing: HousingSelection,
}

macro_rules! kaplan_housing_variant {
    ($(#[$doc:meta])* $name:ident, $arm:literal, $theta:expr) => {
        $(#[$doc])*
        pub struct $name(WithHousingPlan<KaplanBudgetStrategy>);

        impl_strategy_newtype!($name, WithHousingPlan<KaplanBudgetStrategy>);

        impl $name {
            pub fn horizon_months(&self) -> usize {
                self.0.base().horizon_months()
            }
        }

        impl OptimizableStrategy for $name {
            type Params = KaplanWithHousingParams;
            /// Empty, exactly like the bare θ arms — housing carries no search
            /// dims (a configured product, ADR 0074 Dec 4).
            fn parameter_space() -> ParameterSpace {
                ParameterSpace::new(vec![])
            }
            fn from_params(
                params: KaplanWithHousingParams,
                plan: &EventLog,
                prefs: &PreferenceSnapshot,
            ) -> Result<Self, StrategyConstructionError> {
                let base = KaplanBudgetStrategy::from_plan(
                    StrategyId($arm.into()),
                    $theta,
                    params.kaplan,
                    plan,
                    prefs,
                )?;
                // One HousingPolicy per selected (phase, tier, rung); empty
                // selection ⇒ byte-identical to the bare arm.
                let homes = housing_policies_from_log(plan, &params.housing)?;
                Ok($name(WithHousingPlan::new(base, homes)))
            }
        }
    };
}

kaplan_housing_variant!(
    /// θ = 0.55 (the workbook's book default) + the selected owned homes.
    KaplanHousingT55,
    "kaplan-h-t55",
    0.55
);
kaplan_housing_variant!(
    /// θ = 0.75 (midpoint probe) + the selected owned homes.
    KaplanHousingT75,
    "kaplan-h-t75",
    0.75
);
kaplan_housing_variant!(
    /// θ = 1.0 (reproduces the household's ~91% equity posture) + the
    /// selected owned homes.
    KaplanHousingT100,
    "kaplan-h-t100",
    1.0
);

#[cfg(test)]
mod tests {
    use super::*;
    use sim::strategy::Strategy;

    #[test]
    fn parameter_space_is_empty_no_housing_dims() {
        assert_eq!(KaplanHousingT55::parameter_space().dims.len(), 0);
        assert_eq!(KaplanHousingT100::parameter_space().dims.len(), 0);
    }

    #[test]
    fn params_deserialize_with_and_without_selection() {
        // `{}` ⇒ every Kaplan dial defaulted, all-rent identity leg — the
        // shape a dim-less trial carries.
        let bare: KaplanWithHousingParams = serde_json::from_value(serde_json::json!({})).unwrap();
        assert!(bare.housing.is_empty());
        assert_eq!(bare.kaplan.rho, 0.02);

        // `--housing_buy_rung 3` injects `housing.buy_rung` into the raw
        // params (ADR 0117) — must land in the selection.
        let rung: KaplanWithHousingParams =
            serde_json::from_value(serde_json::json!({ "housing": { "buy_rung": 3 } })).unwrap();
        assert_eq!(rung.housing.buy_rung, Some(3));
        assert!(!rung.housing.is_empty());

        // Kaplan dials still override at the top level alongside a selection.
        let both: KaplanWithHousingParams = serde_json::from_value(serde_json::json!({
            "rho": 0.04, "housing": { "buy": [] }
        }))
        .unwrap();
        assert_eq!(both.kaplan.rho, 0.04);
    }

    #[test]
    fn empty_selection_keeps_the_arm_id() {
        // WithOverlay with zero components keeps the base id and behaves as
        // the bare base — the all-rent identity leg, under this arm's name.
        let plan = EventLog::in_memory();
        let prefs = PreferenceSnapshot::default();
        let params: KaplanWithHousingParams =
            serde_json::from_value(serde_json::json!({})).unwrap();
        let arm = KaplanHousingT55::from_params(params, &plan, &prefs).unwrap();
        assert_eq!(arm.id(), StrategyId("kaplan-h-t55".into()));
        assert_eq!(arm.horizon_months(), 720);
    }
}
