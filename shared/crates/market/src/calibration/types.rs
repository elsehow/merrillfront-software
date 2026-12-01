//! Vendored type definitions for the upstream `RegressionPrediction_20YearTIPSYield`
//! pipeline.
//!
//! Sources (in ~/Projects/tpaw/packages/simulator-rust/src/lib/):
//!   - historical_monthly_returns/data.rs (SlopeAndIntercept, FiveTenTwentyThirty...,
//!     AnnualLogMeanFromOneOverCAPERegressionInfo, EmpiricalStats64,
//!     EmpiricalStatsByBlockSize)
//!
//! Upstream stores `EmpiricalStatsByBlockSize` as `BTreeMap<usize, EmpiricalStats64>`.
//! For `const`-construction we represent it as a struct with one named field per
//! block size; the matching keys live in `block_size_lookup`. v1.0.2 only uses the
//! `block_size = None` branches of the processor so the per-block-size table is
//! present only to keep the door open for future sensitivity work.

#[derive(Clone, Copy, Debug)]
pub struct SlopeAndIntercept {
    pub slope: f64,
    pub intercept: f64,
}

impl SlopeAndIntercept {
    pub fn y(&self, x: f64) -> f64 {
        self.slope * x + self.intercept
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FiveTenTwentyThirtyYearsSlopeAndIntercept {
    pub five_year: SlopeAndIntercept,
    pub ten_year: SlopeAndIntercept,
    pub twenty_year: SlopeAndIntercept,
    pub thirty_year: SlopeAndIntercept,
}

#[derive(Clone, Copy, Debug)]
pub struct AnnualLogMeanFromOneOverCAPERegressionInfo {
    pub full: FiveTenTwentyThirtyYearsSlopeAndIntercept,
    pub restricted: FiveTenTwentyThirtyYearsSlopeAndIntercept,
}

impl AnnualLogMeanFromOneOverCAPERegressionInfo {
    /// Returns 8 predictions: 4 horizon × 2 sets (full, restricted), evaluated at
    /// `log_one_over_cape`. Matches upstream's `CAPEBasedRegressionResults::iter`,
    /// which chains `full.iter().chain(restricted.iter())` — the order matters for
    /// the floating-point summation order in the downstream mean.
    pub fn y(&self, log_one_over_cape: f64) -> [f64; 8] {
        [
            // full
            self.full.five_year.y(log_one_over_cape),
            self.full.ten_year.y(log_one_over_cape),
            self.full.twenty_year.y(log_one_over_cape),
            self.full.thirty_year.y(log_one_over_cape),
            // restricted
            self.restricted.five_year.y(log_one_over_cape),
            self.restricted.ten_year.y(log_one_over_cape),
            self.restricted.twenty_year.y(log_one_over_cape),
            self.restricted.thirty_year.y(log_one_over_cape),
        ]
    }
}

/// Per-block-size empirical statistics, vendored from upstream tpaw as f32
/// (upstream's source representation; runtime promotes to f64 on lookup).
/// Used by the `Some(block_size)` branches of upstream's expected-return processor.
/// `RegressionPrediction_20YearTIPSYield` uses `block_size = None` and never reads
/// this table at runtime; it's vendored so future sensitivity work can expose
/// block-size-aware modes without another vendoring round.
#[derive(Clone, Copy, Debug)]
pub struct EmpiricalStats32 {
    pub annual_non_log_returns_mean: f32,
    pub annual_log_returns_variance: f32,
}

impl EmpiricalStats32 {
    pub const fn new(mean: f32, variance: f32) -> Self {
        Self {
            annual_non_log_returns_mean: mean,
            annual_log_returns_variance: variance,
        }
    }
}

/// Upstream stores 1441 entries indexed by block size; index 0 is a sentinel
/// (block size 0 is undefined). Block size `n` reads `table[n]`.
pub type EmpiricalStatsByBlockSize = [EmpiricalStats32; 1441];

/// Annualized & monthly-log scalars precomputed for the `block_size = None` branch of
/// upstream's `get_shift_correction` and `get_target_empirical_annual_log_variance`.
/// These are the only stats actually read by the `RegressionPrediction_20YearTIPSYield`
/// path. Upstream computes them at startup from the 1857-row raw monthly series; we
/// vendor them precomputed so we don't have to vendor the raw series.
#[derive(Clone, Copy, Debug)]
pub struct AnnualizedAndLogStats {
    /// `historical_monthly_returns.<series>.annualized_stats.non_log.mean`
    pub annualized_non_log_mean: f64,
    /// `historical_monthly_returns.<series>.annualized_stats.log.variance`
    pub annualized_log_variance: f64,
    /// `historical_monthly_returns.<series>.log.stats.mean` — monthly log series mean
    pub log_monthly_mean: f64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slope_and_intercept_evaluates_y() {
        let s = SlopeAndIntercept {
            slope: 2.0,
            intercept: 1.0,
        };
        assert!((s.y(3.0) - 7.0).abs() < 1e-9);
    }

    #[test]
    fn regression_info_returns_eight_horizons_full_then_restricted() {
        let info = AnnualLogMeanFromOneOverCAPERegressionInfo {
            full: FiveTenTwentyThirtyYearsSlopeAndIntercept {
                five_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.1,
                },
                ten_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.2,
                },
                twenty_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.3,
                },
                thirty_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.4,
                },
            },
            restricted: FiveTenTwentyThirtyYearsSlopeAndIntercept {
                five_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.5,
                },
                ten_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.6,
                },
                twenty_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.7,
                },
                thirty_year: SlopeAndIntercept {
                    slope: 1.0,
                    intercept: 0.8,
                },
            },
        };
        let ys = info.y(1.0);
        for (i, y) in ys.iter().enumerate().take(8) {
            let expected = 1.0 + 0.1 * (i as f64 + 1.0);
            assert!(
                (y - expected).abs() < 1e-9,
                "ys[{}]={} expected {}",
                i,
                y,
                expected
            );
        }
    }
}
