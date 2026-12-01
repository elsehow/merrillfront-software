//! ADR 0085: the **risk-wealth dial** strategy.
//!
//! A newtype over [`TpawStrategy`] that flips the funding rule to
//! [`FundingRule::Goals`] — the dial is driven by *risky financial
//! surplus* only. Two coordinated changes (both in `tpaw::single_month`) express
//! one boundary — committed, non-risky quantities are funding facts, not
//! risk-scaling inputs:
//!
//! 1. The realized-vs-expected surprise is normalized by FINANCIAL wealth
//!    (income NPV excluded from both the numerator and the anchor), so
//!    deterministic human capital no longer dilutes the boom-time response —
//!    fixing puzzle B (`an_extra_asset_funds_a_divisible_goal_less`).
//! 2. Flexible spending is limited by the affordability-constrained PV
//!    (already net of the modeled essential reserve). Priority goals reserve
//!    their remaining demand before funding junior goals — fixing puzzle A
//!    (`adding_a_flexible_goal_breaches_the_essential_floor_with_no_income`).
//!
//! Financial-wealth normalization can change the response to market surprises
//! even when scheduled flexible spending remains affordable, particularly with
//! substantial future income. This is a heuristic funding policy with no
//! general optimality guarantee. The reserve is model-dependent; future losses
//! can still leave essential spending unfunded. The canonical
//! [`FundingRule::Dial`] ships separately as `tpaw`.
//! Policy behavior and limits are described in
//! [prioritized spending](../../../docs/prioritized-spending.md).

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::tpaw::single_month::FundingRule;
use crate::tpaw::{TpawParams, TpawStrategy};

/// TPAW with the risk-wealth funding rule (ADR 0085). Registered as
/// `tpawg`; exposes exactly TPAW's parameter space (the funding rule
/// is fixed, not a search dim).
pub struct TpawgStrategy(TpawStrategy);

impl_strategy_newtype!(TpawgStrategy, TpawStrategy);

impl OptimizableStrategy for TpawgStrategy {
    type Params = TpawParams;
    fn parameter_space() -> ParameterSpace {
        TpawStrategy::parameter_space()
    }
    fn from_params(
        params: TpawParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let base =
            TpawStrategy::from_params(params, plan, prefs)?.with_funding_rule(FundingRule::Goals);
        Ok(TpawgStrategy(base))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The risk-wealth variant exposes exactly TPAW's parameter space — the
    /// funding rule is fixed, never a search dim.
    #[test]
    fn parameter_space_is_exactly_tpaw() {
        assert_eq!(
            TpawgStrategy::parameter_space().dims.len(),
            TpawStrategy::parameter_space().dims.len()
        );
    }
}
