//! `TpawWithDisabilityInsurance` — bare TPAW (allocation + wealth-aware
//! withdrawal) STACKED with the household's CONFIGURED IDI overlays (ADR 0070;
//! b4su / 5h34 lineage).
//!
//! The base is [`TpawStrategy`](crate::tpaw::TpawStrategy), composed with the
//! per-owner
//! [`DisabilityInsurancePolicy`](crate::disability_insurance::DisabilityInsurancePolicy)
//! `Vec` built from the plan log's configured products
//! ([`di_policies_from_log`](crate::disability_insurance::build::di_policies_from_log))
//! via [`WithDisabilityInsurance`](crate::disability_insurance::WithDisabilityInsurance).
//! There are **no `di.*` BO dims** (ADR 0070): the product is vendored from
//! `household.yaml`, and DI is engaged by selecting this variant (an on/off
//! intervention vs the bare base). The parameter space is therefore exactly
//! TPAW's (γ, tilt, ρ); a household with no configured DI owners makes this
//! BYTE-IDENTICAL to bare `TpawStrategy` (empty policy `Vec`).
//!
//! This single config-driven variant subsumes the former single-insured /
//! both-insured split — the configured owner set (zero, one, or two adults)
//! determines how many policies are worn.
//!
//! **Base choice (merrillfront-djar).** The base MUST be income-responsive: the
//! DI benefit reaches the household as a live-income credit through the runner's
//! step-3c cashflow registration, which only moves wealth/consumption on a
//! strategy whose fold reads `live_income` (ADR 0055) — `TpawStrategy` is.
//! DasDp+DI is DEFERRED (the DI benefit is an income stream → desyncs the Das DP
//! lattice, like the annuity; ties to annuity-awareness, tuem).

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::disability_insurance::WithDisabilityInsurance;
use crate::disability_insurance::build::di_policies_from_log;
use crate::tpaw::{TpawParams, TpawStrategy};

/// Bare TPAW (income-responsive allocation + wealth-aware withdrawal) + the
/// household's configured IDI overlays. The income-responsive base is
/// load-bearing — see the module doc (merrillfront-djar).
pub struct TpawWithDisabilityInsurance(WithDisabilityInsurance<TpawStrategy>);

impl_strategy_newtype!(
    TpawWithDisabilityInsurance,
    WithDisabilityInsurance<TpawStrategy>
);

impl OptimizableStrategy for TpawWithDisabilityInsurance {
    /// The parameter space is exactly the base's — DI carries no search dims
    /// (the product is configured, ADR 0070).
    type Params = TpawParams;
    fn parameter_space() -> ParameterSpace {
        TpawStrategy::parameter_space()
    }
    fn from_params(
        params: TpawParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let base = TpawStrategy::from_params(params, plan, prefs)?;
        // One policy per configured owner (stable log order); empty Vec ⇒
        // byte-identical to the bare base.
        let di = di_policies_from_log(plan)?;
        Ok(TpawWithDisabilityInsurance(WithDisabilityInsurance::new(
            base, di,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim::optimizable::OptimizableStrategy;
    use sim::strategy::StrategySeams;

    #[test]
    fn parameter_space_is_exactly_tpaw_no_di_dims() {
        let base = TpawStrategy::parameter_space();
        let composed = TpawWithDisabilityInsurance::parameter_space();
        assert_eq!(composed.dims.len(), base.dims.len());
        let names: Vec<&str> = composed.dims.iter().map(|d| d.name.as_str()).collect();
        assert!(
            !names.iter().any(|n| n.starts_with("di.")),
            "DI is a configured product (ADR 0070) — no di.* search dims"
        );
    }

    /// tk tzfe3v: the runner injects the ADR 0081-D1 spending horizon and the
    /// ADR 0080 tax anchor on the TOP-LEVEL strategy — a registered newtype. The
    /// `impl_strategy_newtype!` macro must forward those seams (and the
    /// `uses_tax_aware_anchor` gate) through `self.0` to the inner combinator,
    /// which forwards to the bare base. Without the macro forwarding the seams
    /// die at the newtype's no-op default and the registered arm silently runs
    /// the pre-0080/0081 engine — the exact production gap the
    /// `tests/seam_forwarding.rs` combinator test could not see (it skips the
    /// newtype layer). `TpawWithDisabilityInsurance` is a macro newtype over
    /// `WithDisabilityInsurance<TpawStrategy>`; build a real base, wrap it, and
    /// assert the seam reaches `self.0.base()`.
    #[test]
    fn registered_newtype_forwards_d1_and_tax_seams_to_inner_base() {
        const HORIZON: usize = 24;
        let base = probe_tpaw_base(HORIZON);
        let series: Vec<f64> = (0..HORIZON).map(|m| 50.0 + m as f64).collect();
        let nt = TpawWithDisabilityInsurance(WithDisabilityInsurance::new(base, vec![]))
            .with_spending_planning_horizon(11)
            .with_expected_investment_tax(series.clone());
        // `.0` is reachable in-module; drill newtype → WithOverlay → TpawStrategy.
        assert_eq!(nt.0.base().planning_horizon_months, Some(11));
        assert_eq!(nt.0.base().expected_investment_tax_by_mfn, Some(series));
        assert!(
            nt.uses_tax_aware_anchor(),
            "registered newtype must report the TPAW base's anchor gate"
        );
    }

    /// Build a minimal real `TpawStrategy` in-crate (inlined because the dev-dep
    /// cycle gives a unit test a different `strategy` crate instance than
    /// `testkit` links — so a testkit-returned `TpawStrategy` is a *distinct*
    /// type here).
    fn probe_tpaw_base(horizon: usize) -> crate::tpaw::strategy::TpawStrategy {
        use crate::tpaw::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
        use crate::tpaw::single_month::TpawRunParams;
        use crate::tpaw::strategy::TpawStrategy;
        use domain::time::{Date, Timestamp};
        use events::StrategyId;
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        TpawStrategy::new(
            StrategyId("tzfe3v-newtype-probe".into()),
            horizon,
            start,
            TpawRunParams {
                withdrawal_start_month: 0,
                discretionary_spending_ceiling: None,
                discretionary_spending_floor: None,
                funding_rule: Default::default(),
            },
            TpawPrecomputeShared {
                annual_empirical_log_variance_stocks: 0.04,
                time_preference: 0.0,
                annual_additional_spending_tilt: 0.0,
                bequest_gamma: 3.0,
                legacy_target: 0.0,
            },
            TpawPrecomputeRunInputs {
                expected_monthly_stocks: 1.05_f32.powf(1.0 / 12.0) - 1.0,
                expected_monthly_bonds: 1.02_f32.powf(1.0 / 12.0) - 1.0,
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.02,
            },
            vec![0.0; horizon],
            vec![3_000.0; horizon],
            vec![0.0; horizon],
            vec![3.0_f32; horizon],
        )
    }
}
