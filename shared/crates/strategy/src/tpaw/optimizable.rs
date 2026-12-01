//! `OptimizableStrategy` impl for TPAW. Declares (γ, tilt, ρ) as
//! the 3-dim BO search space and constructs a `TpawStrategy` from a
//! sampled triple.
//!
//! Per docs/plans/2026-05-14-phase-4-design.md §"OptimizableStrategy
//! extension trait".

use cashflow::{CashflowState, MfnWindow, YearMonth};
use domain::time::TimeRange;
use events::EventLog;
use market::MarketState;
use preference::{Gamma, PreferenceSnapshot, SpendingTilt, TimePreference};
use serde::Deserialize;
use sim::HouseholdSnapshot;
use sim::PortfolioState;
use sim::TaxState;
use sim::horizon::horizon_from_log;
use sim::optimizable::{
    OptimizableStrategy, ParameterBound, ParameterKind, ParameterSpace, StrategyConstructionError,
};
use sim::view::SimView;

use super::strategy::{TpawConfig, TpawStrategy};

/// BO-searchable TPAW parameters. Three dims: γ (risk aversion),
/// `additional_spending_tilt` (annual log rate), `time_preference`
/// (annual log rate ρ). The other TPAW preferences (`spending_floor`,
/// calibration, etc.) come from the elicited `PreferenceSnapshot` +
/// `TpawConfig` and stay fixed across the BO study.
#[derive(Debug, Clone, Copy, Deserialize)]
pub struct TpawParams {
    pub gamma: f64,
    pub additional_spending_tilt: f64,
    pub time_preference: f64,
}

impl OptimizableStrategy for TpawStrategy {
    type Params = TpawParams;

    fn parameter_space() -> ParameterSpace {
        ParameterSpace::new(vec![
            ParameterBound {
                // γ ∈ [0.1, 20.0]. Wide on purpose: γ* is calibration-regime
                // dependent (V7-historical: γ≈2-4; v1.0.2 RegressionPrediction:
                // γ≈1; v1.1.3 wide-γ probe lands frontier within [0.34, 1.56]).
                // Below γ≈0.78 the Merton clamp pegs equity at 100% — the
                // [0.1, 0.78) tail is a degenerate plateau, kept for future
                // calibrations where the clamp may not bind. The upper bound
                // was widened from 12.0 → 20.0 in v1.3.3 dex follow-up to
                // give BO native preference-γ headroom to match high EU-FR
                // welfare-evaluator γ (which sweeps to γ=16); the dex
                // findings doc records the result of that test.
                name: "gamma".into(),
                min: 0.1,
                max: 20.0,
                kind: ParameterKind::Continuous,
            },
            ParameterBound {
                // Upper bound widened from 0.05 → 0.15: the BO optimum on the
                // current household sits near +0.10, so the prior cap was
                // fencing the search off from the feasible region. The lower
                // bound stays at −0.05 (upstream TPAW UI minimum). ±5% was
                // the upstream UI slider domain; the upper half is now
                // extended to give BO room to explore well-funded
                // tilt-heavy households where the optimum exceeds +0.05.
                // Lockstep edit with `tools/bo/bo/strategy_spaces.py`
                // (dynamically sourced from `finplan param-space`, so no
                // separate Python edit is required — the subprocess picks up
                // the updated bound automatically).
                name: "additional_spending_tilt".into(),
                min: -0.05,
                max: 0.15,
                kind: ParameterKind::Continuous,
            },
            ParameterBound {
                name: "time_preference".into(),
                min: 0.0,
                max: 0.03,
                kind: ParameterKind::Continuous,
            },
        ])
    }

    fn from_params(
        params: Self::Params,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        // Inject the searched params into the prefs snapshot. The
        // elicited prefs (discretionary_spending_floor, etc.) come
        // through unchanged.
        let mut merged = prefs.clone();
        merged.gamma = Some(Gamma(params.gamma));
        merged.additional_spending_tilt = Some(SpendingTilt(params.additional_spending_tilt));
        merged.time_preference = Some(TimePreference(params.time_preference));

        // Build a default SimView from the plan log. The Phase 4
        // `finplan score` binary builds its own SimView with a real
        // portfolio / market chain; from_params is the minimal-wiring
        // path for unit-test + ad-hoc invocation.
        let portfolio = PortfolioState::default();
        let market = MarketState::empty();
        let cashflow = CashflowState::from_log(plan);
        let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
            StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
        })?;
        let horizon = horizon_from_log(plan);
        let tax = TaxState::default();
        let view = SimView::new(
            plan, &portfolio, &market, &cashflow, &merged, &household, &tax, &horizon,
        );

        let start_date = horizon.start_at.date();
        let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
        let window = MfnWindow::from_origin(window_origin, horizon.len_months as usize);

        let config = default_tpaw_config(&horizon);

        TpawStrategy::from_view(config, &view, window)
            .map_err(|e| StrategyConstructionError::BuildFailed(format!("{e:?}")))
    }
}

fn default_tpaw_config(horizon: &TimeRange) -> TpawConfig {
    use super::precompute::{TpawPrecomputeRunInputs, TpawPrecomputeShared};
    use events::StrategyId;
    use market::calibration::Calibration;
    use preference::{SpendingTilt, TimePreference};

    let horizon_months = horizon.len_months as usize;
    // `active()` returns the snapshot-pinned default unless a test/golden caller
    // installed an override via `Calibration::set_override_from_toml`.
    let cal = Calibration::active();

    TpawConfig {
        id: StrategyId("tpaw-from-params".into()),
        horizon_months,
        start_at: horizon.start_at,
        shared: TpawPrecomputeShared {
            annual_empirical_log_variance_stocks: cal.annual_empirical_log_variance_stocks,
            time_preference: 0.0,
            annual_additional_spending_tilt: 0.0,
            bequest_gamma: 4.0,
            legacy_target: 0.0,
        },
        run_inputs: TpawPrecomputeRunInputs {
            expected_monthly_stocks: cal.expected_monthly_stocks,
            expected_monthly_bonds: cal.expected_monthly_bonds,
            expected_annual_stocks: cal.expected_annual_stocks,
            expected_annual_bonds: cal.expected_annual_bonds,
        },
        withdrawal_start_month: 0,
        default_spending_ceiling: None,
        default_time_preference: TimePreference(0.0),
        default_additional_spending_tilt: SpendingTilt(0.0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameter_space_has_three_dims() {
        let space = TpawStrategy::parameter_space();
        assert_eq!(space.dims.len(), 3);
        let names: Vec<&str> = space.dims.iter().map(|d| d.name.as_str()).collect();
        assert_eq!(
            names,
            ["gamma", "additional_spending_tilt", "time_preference"]
        );
    }

    #[test]
    fn gamma_bound_is_wide() {
        // γ ∈ [0.1, 20.0]. Widened from [0.1, 12.0] in v1.3.3 dex follow-up
        // to give BO preference-γ headroom against EU-FR welfare-evaluator γ
        // up to 16. See the comment on the gamma ParameterBound for the
        // regime-dependence rationale.
        let space = TpawStrategy::parameter_space();
        let gamma_dim = space.dims.iter().find(|d| d.name == "gamma").unwrap();
        assert_eq!(gamma_dim.min, 0.1);
        assert_eq!(gamma_dim.max, 20.0);
        assert_eq!(gamma_dim.kind, ParameterKind::Continuous);
    }

    #[test]
    fn tpaw_params_deserializes_from_json() {
        let j = r#"{ "gamma": 4.2, "additional_spending_tilt": 0.008, "time_preference": 0.012 }"#;
        let p: TpawParams = serde_json::from_str(j).unwrap();
        assert!((p.gamma - 4.2).abs() < 1e-9);
        assert!((p.additional_spending_tilt - 0.008).abs() < 1e-9);
        assert!((p.time_preference - 0.012).abs() < 1e-9);
    }
}
