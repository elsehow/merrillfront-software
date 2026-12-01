//! The enumerated-θ arm variants (ADR 0122 §3): θ is the model's
//! unidentified risk-tolerance dial, so it is never a single trusted
//! constant — each value is a DISTINCT registry arm ranked by the
//! scorecard on shared CRN seeds. Same fixed-variant pattern as the
//! `tpaw-with-di-diag-*` family: newtypes sharing one parameter space
//! (empty — the vanilla arm has no BO search dims; ρ/η/βs ride
//! `KaplanParams` serde defaults, overridable per trial).

use events::{EventLog, StrategyId};
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use super::strategy::{KaplanBudgetStrategy, KaplanParams};

macro_rules! kaplan_theta_variant {
    ($(#[$doc:meta])* $name:ident, $arm:literal, $theta:expr) => {
        $(#[$doc])*
        pub struct $name(pub KaplanBudgetStrategy);

        impl_strategy_newtype!($name, KaplanBudgetStrategy);

        impl $name {
            pub fn horizon_months(&self) -> usize {
                self.0.horizon_months()
            }
        }

        impl OptimizableStrategy for $name {
            type Params = KaplanParams;
            fn parameter_space() -> ParameterSpace {
                ParameterSpace::new(vec![])
            }
            fn from_params(
                params: KaplanParams,
                plan: &EventLog,
                prefs: &PreferenceSnapshot,
            ) -> Result<Self, StrategyConstructionError> {
                Ok($name(KaplanBudgetStrategy::from_plan(
                    StrategyId($arm.into()),
                    $theta,
                    params,
                    plan,
                    prefs,
                )?))
            }
        }
    };
}

kaplan_theta_variant!(
    /// θ = 0.55 — the workbook's book-default risk tolerance.
    KaplanBudgetT55,
    "kaplan-b-t55",
    0.55
);
kaplan_theta_variant!(
    /// θ = 0.75 — midpoint probe.
    KaplanBudgetT75,
    "kaplan-b-t75",
    0.75
);
kaplan_theta_variant!(
    /// θ = 1.0 — unit market-price-of-risk probe.
    KaplanBudgetT100,
    "kaplan-b-t100",
    1.0
);

#[cfg(test)]
mod tests {
    use super::*;
    use sim::strategy::Strategy;

    #[test]
    fn variants_have_empty_parameter_spaces_and_distinct_ids() {
        assert_eq!(KaplanBudgetT55::parameter_space().dims.len(), 0);
        assert_eq!(KaplanBudgetT75::parameter_space().dims.len(), 0);
        assert_eq!(KaplanBudgetT100::parameter_space().dims.len(), 0);

        let plan = EventLog::in_memory();
        let prefs = PreferenceSnapshot::default();
        let params = KaplanParams::default();
        let t55 = KaplanBudgetT55::from_params(params, &plan, &prefs).unwrap();
        let t100 = KaplanBudgetT100::from_params(params, &plan, &prefs).unwrap();
        assert_eq!(t55.id(), StrategyId("kaplan-b-t55".into()));
        assert_eq!(t100.id(), StrategyId("kaplan-b-t100".into()));
        assert_eq!(t55.0.theta, 0.55);
        assert_eq!(t100.0.theta, 1.0);
    }

    #[test]
    fn empty_params_json_deserializes_to_defaults() {
        // `finplan score` trials for a dim-less space carry `{}` — the
        // serde defaults must fill every dial.
        let p: KaplanParams = serde_json::from_value(serde_json::json!({})).unwrap();
        assert_eq!(p.rho, 0.02);
        assert_eq!(p.eta, 0.40);
        assert_eq!(p.beta_hc, 0.20);
        assert_eq!(p.beta_liab, 0.0);
    }
}
