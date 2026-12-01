//! `OptimizableStrategy` impl for the Das (2020) DP strategy.
//! Declares the 3 tier-weight dimensions as the BO search space and
//! constructs a `DasDpStrategy` from sampled params + fixed plan data.

use cashflow::{CashflowState, MfnWindow, YearMonth};
use events::EventLog;
use market::MarketState;
use market::calibration::Calibration;
use preference::PreferenceSnapshot;
use serde::Deserialize;
use sim::HouseholdSnapshot;
use sim::PortfolioState;
use sim::TaxState;
use sim::horizon::horizon_from_log;
use sim::optimizable::{
    OptimizableStrategy, ParameterBound, ParameterKind, ParameterSpace, StrategyConstructionError,
};
use sim::view::SimView;

use super::backward_induction::backward_induction;
use super::frontier::build_frontier;
use super::strategy::DasDpStrategy;

// --- Constants ---------------------------------------------------------------

/// W_max multiplier: W_max = K * W_0. Das (2020) base-case value.
pub const K: f64 = 5.0;
/// Number of wealth-grid points. Das (2020) Table 1 base case.
pub const I_MAX: usize = 25;
/// Number of points along the efficient frontier. Finer than Das base case
/// for smoother allocation surface.
pub const M_PORTFOLIOS: usize = 15;

// --- Params ------------------------------------------------------------------

/// BO-searchable + fixed parameters for a Das DP study run.
///
/// The three `tier_weight_*` fields are searched by BO.
/// The remaining fields are fixed by the CLI caller (derived from the
/// child-plan YAML or plan log) and are passed through unchanged.
#[derive(Debug, Clone, Copy, Deserialize)]
pub struct DasDpParams {
    /// Weight on the first bequest tier (BO-searched).
    pub tier_weight_1: f64,
    /// Weight on the second bequest tier (BO-searched).
    pub tier_weight_2: f64,
    /// Weight on the third bequest tier (BO-searched).
    pub tier_weight_3: f64,
    /// Initial portfolio wealth; sets W_max = K * initial_wealth (fixed).
    pub initial_wealth: f64,
    /// Bequest tier-1 threshold G_1 in dollars (fixed, from child plans).
    pub tier_threshold_g1: f64,
    /// Bequest tier-2 threshold G_2 in dollars (fixed, from child plans).
    pub tier_threshold_g2: f64,
    /// Bequest tier-3 threshold G_3 in dollars (fixed, from child plans).
    pub tier_threshold_g3: f64,
}

// --- OptimizableStrategy impl ------------------------------------------------

impl OptimizableStrategy for DasDpStrategy {
    type Params = DasDpParams;

    fn parameter_space() -> ParameterSpace {
        ParameterSpace::new(vec![
            ParameterBound {
                name: "tier_weight_1".into(),
                min: 0.0,
                max: 1.0,
                kind: ParameterKind::Continuous,
            },
            ParameterBound {
                name: "tier_weight_2".into(),
                min: 0.0,
                max: 1.0,
                kind: ParameterKind::Continuous,
            },
            ParameterBound {
                name: "tier_weight_3".into(),
                min: 0.0,
                max: 1.0,
                kind: ParameterKind::Continuous,
            },
        ])
    }

    fn from_params(
        params: Self::Params,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        // Build a minimal SimView (same pattern as TPAW's from_params).
        let portfolio = PortfolioState::default();
        let market = MarketState::empty();
        let cashflow = CashflowState::from_log(plan);
        let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
        })?;
        let horizon = horizon_from_log(plan);
        let tax = TaxState::default();
        let view = SimView::new(
            plan, &portfolio, &market, &cashflow, prefs, &household, &tax, &horizon,
        );

        // MFN window over the full horizon.
        let start_date = horizon.start_at.date();
        let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
        let horizon_months = horizon.len_months as usize;
        let window = MfnWindow::from_origin(window_origin, horizon_months);

        // Extract cashflow schedule: (withdrawal_t, income_t) per month.
        // withdrawal = essential + flex target; income = all income flows.
        let cashflow_view = view.cashflow();
        let essential = cashflow_view.essential_per_month(window);
        let flex = cashflow_view.flex_per_month(window);
        let income =
            cashflow_view.sum_by_mfn(window, |f| f.facets.has(cashflow::CategoryFacet::Income));

        let cashflows: Vec<(f64, f64)> = (0..horizon_months)
            .map(|t| (essential[t] + flex[t], income[t]))
            .collect();

        // Efficient frontier from calibration.
        let cal = Calibration::active();
        let frontier = build_frontier(cal, M_PORTFOLIOS);

        // Grid parameters.
        let w_max = K * params.initial_wealth;
        let g = [
            params.tier_threshold_g1,
            params.tier_threshold_g2,
            params.tier_threshold_g3,
        ];
        let w = [
            params.tier_weight_1,
            params.tier_weight_2,
            params.tier_weight_3,
        ];

        // Run backward induction.
        let policy = backward_induction(&frontier, &cashflows, w_max, I_MAX, &g, &w);

        use events::StrategyId;
        Ok(DasDpStrategy::new(
            StrategyId("das-dp-from-params".into()),
            policy,
            w_max,
            I_MAX,
            horizon_months,
            horizon.start_at,
        ))
    }
}

// --- Tests -------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameter_space_has_three_weight_dims() {
        let space = DasDpStrategy::parameter_space();
        assert_eq!(space.dims.len(), 3);
    }

    #[test]
    fn parameter_space_does_not_include_thresholds() {
        let space = DasDpStrategy::parameter_space();
        let names: Vec<&str> = space.dims.iter().map(|d| d.name.as_str()).collect();
        for name in &names {
            assert!(
                !name.contains("threshold"),
                "parameter_space should not expose fixed threshold fields; found: {name}"
            );
        }
        assert_eq!(names, ["tier_weight_1", "tier_weight_2", "tier_weight_3"]);
    }

    #[test]
    fn parameter_space_weight_dims_are_continuous_0_to_1() {
        let space = DasDpStrategy::parameter_space();
        for dim in space.dims.iter() {
            assert_eq!(dim.min, 0.0);
            assert_eq!(dim.max, 1.0);
            assert_eq!(dim.kind, ParameterKind::Continuous);
        }
    }

    #[test]
    fn das_dp_params_deserializes_from_json() {
        let j = r#"{
            "tier_weight_1": 0.5,
            "tier_weight_2": 0.3,
            "tier_weight_3": 0.2,
            "initial_wealth": 1000000.0,
            "tier_threshold_g1": 200000.0,
            "tier_threshold_g2": 500000.0,
            "tier_threshold_g3": 1000000.0
        }"#;
        let p: DasDpParams = serde_json::from_str(j).unwrap();
        assert!((p.tier_weight_1 - 0.5).abs() < 1e-9);
        assert!((p.tier_weight_2 - 0.3).abs() < 1e-9);
        assert!((p.tier_weight_3 - 0.2).abs() < 1e-9);
        assert!((p.initial_wealth - 1_000_000.0).abs() < 1e-9);
    }
}
