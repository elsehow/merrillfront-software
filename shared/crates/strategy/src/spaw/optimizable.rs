//! `OptimizableStrategy` impl for SPAW. Declares
//! `(initial_stock_pct, final_stock_pct)` as the 2-dim BO search space
//! and constructs a `SpawStrategy` whose `stock_allocation_by_mfn`
//! is a linear glide between the two endpoints.
//!
//! γ is intentionally NOT in SPAW's search space: SPAW does not consume
//! γ in its core math (see `spaw/strategy.rs:335` — `_gamma` is read
//! but unused). γ is still required to be set on the household by
//! `SpawStrategy::from_view`; `from_params` injects a default if the
//! supplied prefs are missing it.
//!
//! Per docs/plans/2026-05-14-phase-5-5-design.md §"strategy adapters".

use cashflow::{CashflowState, MfnWindow, YearMonth};
use domain::time::TimeRange;
use events::{EventLog, StrategyId};
use market::MarketState;
use preference::{Gamma, PreferenceSnapshot, SpendingTilt};
use serde::Deserialize;
use sim::HouseholdSnapshot;
use sim::PortfolioState;
use sim::TaxState;
use sim::horizon::horizon_from_log;
use sim::optimizable::{
    OptimizableStrategy, ParameterBound, ParameterKind, ParameterSpace, StrategyConstructionError,
};
use sim::view::SimView;

use super::precompute::{SpawPrecomputeRunInputs, SpawPrecomputeShared};
use super::strategy::{SpawConfig, SpawStrategy};

/// BO-searchable SPAW parameters. Two dims: the stock-allocation glide
/// endpoints. `from_params` linearly interpolates a per-MFN
/// allocation schedule between them.
#[derive(Debug, Clone, Copy, Deserialize)]
pub struct SpawParams {
    pub initial_stock_pct: f64,
    pub final_stock_pct: f64,
}

impl OptimizableStrategy for SpawStrategy {
    type Params = SpawParams;

    fn parameter_space() -> ParameterSpace {
        ParameterSpace::new(vec![
            ParameterBound {
                name: "initial_stock_pct".into(),
                min: 0.0,
                max: 1.0,
                kind: ParameterKind::Continuous,
            },
            ParameterBound {
                name: "final_stock_pct".into(),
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
        // SPAW's from_view requires γ to be set even though SPAW's
        // core math doesn't consume it. Inject a default if missing
        // so BO trials without a γ preference still construct.
        let mut merged = prefs.clone();
        if merged.gamma.is_none() {
            merged.gamma = Some(Gamma(4.0));
        }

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
        let horizon_months = horizon.len_months as usize;
        let window = MfnWindow::from_origin(window_origin, horizon_months);

        let stock_allocation_by_mfn = linear_glide(
            params.initial_stock_pct,
            params.final_stock_pct,
            horizon_months,
        );
        let config = default_spaw_config(&horizon, stock_allocation_by_mfn);

        SpawStrategy::from_view(config, &view, window)
            .map_err(|e| StrategyConstructionError::BuildFailed(format!("{e:?}")))
    }
}

/// Linearly interpolate `n` allocation values from `initial` to `final`.
/// Edge cases: `n == 0` → empty; `n == 1` → `[initial]`.
fn linear_glide(initial: f64, final_: f64, n: usize) -> Vec<f32> {
    match n {
        0 => Vec::new(),
        1 => vec![initial as f32],
        _ => (0..n)
            .map(|m| {
                let t = (m as f64) / ((n - 1) as f64);
                (initial + (final_ - initial) * t) as f32
            })
            .collect(),
    }
}

/// Build a default SpawConfig with the supplied stock-allocation glide.
/// Calibration constants from `market::calibration::Calibration::snapshot_pinned()`
/// (single source of truth shared with TPAW); v1.0.2 loads from
/// `data/calibration/snapshot.toml` via LazyLock. SPAW reads only
/// `expected_monthly_*`; TPAW reads the same source plus annual + log-variance.
/// See ADR 0014.
fn default_spaw_config(horizon: &TimeRange, stock_allocation_by_mfn: Vec<f32>) -> SpawConfig {
    use market::calibration::Calibration;

    let horizon_months = horizon.len_months as usize;
    // `active()` returns the snapshot-pinned default unless a test/golden caller
    // installed an override via `Calibration::set_override_from_toml`.
    let cal = Calibration::active();

    SpawConfig {
        id: StrategyId("spaw-from-params".into()),
        horizon_months,
        start_at: horizon.start_at,
        shared: SpawPrecomputeShared { legacy_target: 0.0 },
        run_inputs: SpawPrecomputeRunInputs {
            expected_monthly_stocks: cal.expected_monthly_stocks,
            expected_monthly_bonds: cal.expected_monthly_bonds,
        },
        withdrawal_start_month: 0,
        stock_allocation_by_mfn,
        spending_tilt_by_mfn: vec![0.0_f32; horizon_months],
        default_spending_ceiling: None,
        default_additional_spending_tilt: SpendingTilt(0.0),
    }
}

#[cfg(test)]
mod tests {
    use super::super::strategy::SpawStrategy;
    use sim::optimizable::OptimizableStrategy;

    #[test]
    fn parameter_space_has_two_dims() {
        let space = SpawStrategy::parameter_space();
        assert_eq!(space.dims.len(), 2);
        let names: Vec<&str> = space.dims.iter().map(|d| d.name.as_str()).collect();
        assert_eq!(names, ["initial_stock_pct", "final_stock_pct"]);
    }

    #[test]
    fn glide_bounds_zero_to_one() {
        let space = SpawStrategy::parameter_space();
        for dim in &space.dims {
            assert_eq!(dim.min, 0.0);
            assert_eq!(dim.max, 1.0);
        }
    }

    #[test]
    fn spaw_params_deserializes_from_json() {
        use super::SpawParams;
        let j = r#"{ "initial_stock_pct": 0.7, "final_stock_pct": 0.3 }"#;
        let p: SpawParams = serde_json::from_str(j).unwrap();
        assert!((p.initial_stock_pct - 0.7).abs() < 1e-9);
        assert!((p.final_stock_pct - 0.3).abs() < 1e-9);
    }

    #[test]
    fn linear_glide_interpolates_endpoints() {
        use super::linear_glide;
        // 1.0 → 0.0 over 5 steps: [1.0, 0.75, 0.5, 0.25, 0.0].
        let glide = linear_glide(1.0, 0.0, 5);
        assert_eq!(glide.len(), 5);
        assert!((glide[0] - 1.0).abs() < 1e-6);
        assert!((glide[2] - 0.5).abs() < 1e-6, "mid = {}", glide[2]);
        assert!((glide[4] - 0.0).abs() < 1e-6, "end = {}", glide[4]);
        // Strictly monotonically decreasing under a downward glide.
        for win in glide.windows(2) {
            assert!(win[0] >= win[1], "non-monotone: {:?}", win);
        }
    }

    #[test]
    fn linear_glide_handles_degenerate_lengths() {
        use super::linear_glide;
        assert_eq!(linear_glide(0.5, 0.5, 0).len(), 0);
        let one = linear_glide(0.7, 0.3, 1);
        assert_eq!(one.len(), 1);
        assert!((one[0] - 0.7).abs() < 1e-6, "n=1 uses initial: {}", one[0]);
    }

    #[test]
    fn linear_glide_flat_when_endpoints_equal() {
        use super::linear_glide;
        let glide = linear_glide(0.6, 0.6, 4);
        for v in &glide {
            assert!((v - 0.6).abs() < 1e-6, "flat glide: {}", v);
        }
    }
}
