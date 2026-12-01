//! `SpawWithDisabilityInsurance` — SPAW-glide STACKED with the household's
//! CONFIGURED IDI overlays (ADR 0070; b4su / 5h34 lineage).
//!
//! `SpawStrategy` composed with the per-owner
//! [`DisabilityInsurancePolicy`](crate::disability_insurance::DisabilityInsurancePolicy)
//! `Vec` built from the plan log's configured products
//! ([`di_policies_from_log`](crate::disability_insurance::build::di_policies_from_log))
//! via [`WithDisabilityInsurance`](crate::disability_insurance::WithDisabilityInsurance).
//! There are **no `di.*` BO dims** (ADR 0070): the product is vendored from
//! `household.yaml`, and DI is engaged by selecting this variant (an on/off
//! intervention vs the bare base). The parameter space is exactly SPAW's
//! glide-endpoint dims; a household with no configured DI owners makes this
//! BYTE-IDENTICAL to bare `SpawStrategy` (empty policy `Vec`). This single
//! config-driven variant subsumes the former single/both-insured split (the
//! configured owner set determines how many policies are worn).

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::disability_insurance::WithDisabilityInsurance;
use crate::disability_insurance::build::di_policies_from_log;
use crate::spaw::{SpawParams, SpawStrategy};

/// SPAW-glide + the household's configured IDI overlays.
pub struct SpawWithDisabilityInsurance(WithDisabilityInsurance<SpawStrategy>);

impl_strategy_newtype!(
    SpawWithDisabilityInsurance,
    WithDisabilityInsurance<SpawStrategy>
);

impl OptimizableStrategy for SpawWithDisabilityInsurance {
    /// The parameter space is exactly the base's — DI carries no search dims
    /// (the product is configured, ADR 0070).
    type Params = SpawParams;
    fn parameter_space() -> ParameterSpace {
        SpawStrategy::parameter_space()
    }
    fn from_params(
        params: SpawParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let base = SpawStrategy::from_params(params, plan, prefs)?;
        // One policy per configured owner (stable log order); empty Vec ⇒
        // byte-identical to the bare base.
        let di = di_policies_from_log(plan)?;
        Ok(SpawWithDisabilityInsurance(WithDisabilityInsurance::new(
            base, di,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim::optimizable::OptimizableStrategy;

    #[test]
    fn parameter_space_is_exactly_spaw_no_di_dims() {
        let base = SpawStrategy::parameter_space();
        let composed = SpawWithDisabilityInsurance::parameter_space();
        assert_eq!(composed.dims.len(), base.dims.len());
        assert!(
            !composed.dims.iter().any(|d| d.name.starts_with("di.")),
            "DI is a configured product (ADR 0070) — no di.* search dims"
        );
    }
}
