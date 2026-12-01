//! Vendored processor for upstream tpaw's `RegressionPrediction_20YearTIPSYield`
//! expected-return mode.
//!
//! Sources (in ~/Projects/tpaw/src/lib/):
//!   - historical_monthly_returns.rs (`get_shift_correction`,
//!     `get_empirical_annual_non_log_from_log_monthly_expected_value`,
//!     `get_target_empirical_annual_log_variance`)
//!   - simulate/process_plan_params_server/process_market_data_for_presets.rs
//!     (`process_market_data_for_presets`)
//!   - simulate/process_plan_params_server/process_returns_stats_for_planning.rs
//!     (`process_returns_stats_for_planning`)
//!
//! ## Mode surface
//!
//! Upstream's `EmpiricalAnnualNonLog` enum has seven variants; the processor here
//! exposes only `RegressionPrediction_20YearTIPSYield` publicly. The intermediates
//! computed in one pass are the same as upstream's, so adding a `mode` parameter
//! later is a constructor-widening change, not a vendoring change. The other six
//! modes and their live-input requirements:
//!
//!   - `OneOverCAPE_20YearTIPSYield`        — uses 1/CAPE for stocks; same inputs as below
//!   - `ConservativeEstimate_20YearTIPSYield` — mean of bottom-4 of [1/CAPE, 4 regressions]
//!   - `Historical`                          — no live inputs; pure historical means
//!   - `FixedEquityPremium { premium }`      — TIPS + premium; needs only TIPS yield
//!   - `Custom { stocks: {base, delta}, bonds: {base, delta} }`
//!   - `Fixed { stocks, bonds }`             — no live inputs

use thiserror::Error;

use crate::annualized_stats::V7_ANNUALIZED_AND_LOG_STATS_STOCKS;
use crate::calibration::types::{
    AnnualizedAndLogStats, EmpiricalStats32, EmpiricalStatsByBlockSize,
};
use crate::cape_regression_coefficients::V7_ANNUAL_LOG_MEAN_FROM_ONE_OVER_CAPE_REGRESSION_INFO_STOCKS;
use crate::empirical_stats_stocks::V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS;

/// Raw inputs that the refresh binary feeds the processor.
#[derive(Clone, Copy, Debug)]
pub struct ProcessorInputs {
    /// Latest SP500 closing value, e.g. 5950.12 (FRED `SP500`).
    pub sp500_closing_value: f64,
    /// Trailing-10yr mean of real S&P 500 earnings.
    pub real_earnings_10yr: f64,
    /// 20yr TIPS yield as a decimal (0.0234, not 2.34).
    pub tips_yield_20yr: f64,
}

/// Plausible band for the 20yr TIPS real yield (decimal, not percent).
/// US 20yr TIPS real yields have historically lived roughly in
/// `[-1.5%, +3%]`; the band here is deliberately wider so a genuine
/// regime shift isn't rejected, while still catching a unit error
/// (e.g. 2.48 instead of 0.0248) or a sign-flipped/garbage fetch.
const TIPS_YIELD_PLAUSIBLE: std::ops::RangeInclusive<f64> = -0.05..=0.20;

/// Why a set of [`ProcessorInputs`] was rejected before feeding the processor.
///
/// The processor itself does **not** validate its inputs (see
/// `process_zero_sp500_yields_nonfinite_constants` below): a degenerate
/// FRED/Shiller/Treasury fetch (zero/negative/non-finite price or earnings,
/// or an implausible TIPS yield) silently produces non-finite derived
/// constants that would then poison every Monte-Carlo path. The refresh
/// binary calls [`ProcessorInputs::validate`] so such a fetch fails loudly
/// rather than being written into `data/calibration/snapshot.toml`.
#[derive(Debug, Error, Clone, PartialEq)]
pub enum InputValidationError {
    #[error(
        "sp500_closing_value = {0} is not a finite, positive price; \
         a degenerate FRED SP500 fetch (zero/negative/NaN) would make \
         1/CAPE non-finite and poison every MC path"
    )]
    Sp500NotPositiveFinite(f64),
    #[error(
        "real_earnings_10yr = {0} is not a finite, positive USD/share value; \
         a broken Shiller column lookup would silently distort 1/CAPE"
    )]
    RealEarningsNotPositiveFinite(f64),
    #[error(
        "tips_yield_20yr = {value} is outside the plausible band \
         [{lo}, {hi}] (decimal, not percent); likely a unit error \
         (e.g. 2.48 vs 0.0248) or a garbage Treasury fetch",
        lo = TIPS_YIELD_PLAUSIBLE.start(),
        hi = TIPS_YIELD_PLAUSIBLE.end(),
    )]
    TipsYieldImplausible { value: f64 },
}

impl ProcessorInputs {
    /// Reject a degenerate live fetch before it can be processed into
    /// calibration constants. Called by the `refresh_calibration` binary
    /// (and unit-tested without the `refresh-bin` feature). Rejects:
    ///
    ///   - `sp500_closing_value` not finite or `<= 0`
    ///   - `real_earnings_10yr` not finite or `<= 0`
    ///   - `tips_yield_20yr` not finite or outside `[-0.05, 0.20]`
    pub fn validate(&self) -> Result<(), InputValidationError> {
        if !self.sp500_closing_value.is_finite() || self.sp500_closing_value <= 0.0 {
            return Err(InputValidationError::Sp500NotPositiveFinite(
                self.sp500_closing_value,
            ));
        }
        if !self.real_earnings_10yr.is_finite() || self.real_earnings_10yr <= 0.0 {
            return Err(InputValidationError::RealEarningsNotPositiveFinite(
                self.real_earnings_10yr,
            ));
        }
        if !self.tips_yield_20yr.is_finite()
            || !TIPS_YIELD_PLAUSIBLE.contains(&self.tips_yield_20yr)
        {
            return Err(InputValidationError::TipsYieldImplausible {
                value: self.tips_yield_20yr,
            });
        }
        Ok(())
    }
}

/// Five derived constants consumed by TPAW + SPAW.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DerivedConstants {
    pub expected_annual_stocks: f64,
    pub expected_annual_bonds: f64,
    pub expected_monthly_stocks: f64,
    pub expected_monthly_bonds: f64,
    pub annual_empirical_log_variance_stocks: f64,
}

/// Compute the five derived calibration constants for upstream tpaw's
/// `RegressionPrediction_20YearTIPSYield` mode.
pub fn process_regression_prediction_20yr_tips_yield(inputs: ProcessorInputs) -> DerivedConstants {
    // 1. CAPE intermediates.
    //    Matches upstream `process_market_data_for_presets.rs`:
    //      one_over_cape = real_earnings / sp500.value
    //      log(1 + 1/CAPE) feeds the four regressions
    let one_over_cape = inputs.real_earnings_10yr / inputs.sp500_closing_value;
    let log_one_over_cape = one_over_cape.ln_1p();

    // 2. Run the 8 CAPE-based regressions (4 horizons × {full, restricted}).
    //    Matches upstream's `annual_log_mean_from_one_over_cape_regression_info.y(...)`
    //    + `CAPEBasedRegressionResults::iter` which chains full then restricted.
    let annual_log_means: [f64; 8] =
        V7_ANNUAL_LOG_MEAN_FROM_ONE_OVER_CAPE_REGRESSION_INFO_STOCKS.y(log_one_over_cape);

    // 3. Convert each annual-log mean to empirical annual non-log under upstream's
    //    block_size = None, log_volatility_scale = 1.0 conventions.
    //    Matches upstream's `get_empirical_annual_non_log_from_log_monthly_expected_value`.
    let regression_results: [f64; 8] = annual_log_means.map(|alm| {
        empirical_annual_non_log_from_log_monthly_expected_value(
            alm / 12.0,
            &V7_ANNUALIZED_AND_LOG_STATS_STOCKS,
            // mf8: the table is now a LazyLock loaded from CSV; the borrow
            // auto-derefs to &[EmpiricalStats32; 1441] at the call boundary.
            &V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS,
            /* block_size */ None,
            /* log_volatility_scale */ 1.0,
        )
    });

    // 4. regression_prediction = mean of the 8 horizon predictions, rounded to 3dp.
    let mean_8: f64 = regression_results.iter().sum::<f64>() / 8.0;
    let regression_prediction = round_p(mean_8, 3);

    // 5. Bonds: 20yr TIPS, rounded to 3dp (matches upstream's source-side rounding
    //    in `process_market_data_for_presets.rs` `daily_data_rounded`).
    let tips_yield_20_year = round_p(inputs.tips_yield_20yr, 3);

    // 6. Annual non-log -> monthly non-log.
    //    Matches upstream's `annual_non_log_to_monthly_non_log_return_rate`.
    let expected_annual_stocks = regression_prediction;
    let expected_annual_bonds = tips_yield_20_year;
    let expected_monthly_stocks = annual_non_log_to_monthly_non_log(expected_annual_stocks);
    let expected_monthly_bonds = annual_non_log_to_monthly_non_log(expected_annual_bonds);

    // 7. annual_empirical_log_variance_stocks: from upstream's
    //    `get_target_empirical_annual_log_variance(Some(60), log_volatility_scale=1.0)`
    //    against V7 stocks. Upstream's `process_returns_stats_for_planning` reads
    //    block_size from the user's plan params; merrillfront's BlockBootstrapSampler
    //    is constructed with block_size=60 (see crates/cli/src/bin/finplan/score.rs:206
    //    and crates/sim/src/joint_mc.rs), matching upstream's plan-params-server
    //    MonteCarlo default of `block_size: 5 * 12`.
    let annual_empirical_log_variance_stocks = target_empirical_annual_log_variance(
        &V7_ANNUALIZED_AND_LOG_STATS_STOCKS,
        &V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS,
        /* block_size */ Some(60),
        /* log_volatility_scale */ 1.0,
    );

    DerivedConstants {
        expected_annual_stocks,
        expected_annual_bonds,
        expected_monthly_stocks,
        expected_monthly_bonds,
        annual_empirical_log_variance_stocks,
    }
}

/// Match upstream's `.round_p(p)` extension (round to `p` decimal places).
fn round_p(x: f64, p: i32) -> f64 {
    let factor = 10f64.powi(p);
    (x * factor).round() / factor
}

/// Match upstream `annual_non_log_to_monthly_non_log_return_rate`.
fn annual_non_log_to_monthly_non_log(annual: f64) -> f64 {
    // annual = (1 + monthly)^12 - 1  ⇒  monthly = (1 + annual)^(1/12) - 1
    (1.0 + annual).powf(1.0 / 12.0) - 1.0
}

/// Vendored from upstream `historical_monthly_returns.rs:181-193`:
///
/// ```ignore
/// fn get_empirical_annual_non_log_from_log_monthly_expected_value(
///     &self, log_monthly_expected_value, block_size, log_volatility_scale,
/// ) -> EmpiricalAnnualNonLogExpectedReturnInfo {
///     let correction = self.get_shift_correction(&block_size, log_volatility_scale);
///     EmpiricalAnnualNonLogExpectedReturnInfo {
///         value: ((log_monthly_expected_value + correction) * 12.0).exp_m1(),
///         block_size, log_volatility_scale,
///     }
/// }
/// ```
fn empirical_annual_non_log_from_log_monthly_expected_value(
    log_monthly_expected_value: f64,
    annualized_stats: &AnnualizedAndLogStats,
    per_block_size: &EmpiricalStatsByBlockSize,
    block_size: Option<usize>,
    log_volatility_scale: f64,
) -> f64 {
    let correction = shift_correction(
        annualized_stats,
        per_block_size,
        block_size,
        log_volatility_scale,
    );
    ((log_monthly_expected_value + correction) * 12.0).exp_m1()
}

/// Vendored from upstream `historical_monthly_returns.rs:163-179`.
fn shift_correction(
    annualized_stats: &AnnualizedAndLogStats,
    per_block_size: &EmpiricalStatsByBlockSize,
    block_size: Option<usize>,
    log_volatility_scale: f64,
) -> f64 {
    let empirical_unadjusted_annual_non_log_mean = match block_size {
        Some(n) => lookup_block_size(per_block_size, n).annual_non_log_returns_mean as f64,
        None => annualized_stats.annualized_non_log_mean,
    };
    (empirical_unadjusted_annual_non_log_mean.ln_1p() / 12.0 - annualized_stats.log_monthly_mean)
        * log_volatility_scale.powi(2)
}

/// Vendored from upstream `historical_monthly_returns.rs:209-228`.
fn target_empirical_annual_log_variance(
    annualized_stats: &AnnualizedAndLogStats,
    per_block_size: &EmpiricalStatsByBlockSize,
    block_size: Option<usize>,
    log_volatility_scale: f64,
) -> f64 {
    let unscaled = match block_size {
        Some(n) => lookup_block_size(per_block_size, n).annual_log_returns_variance as f64,
        None => annualized_stats.annualized_log_variance,
    };
    unscaled * log_volatility_scale.powi(2)
}

/// Map upstream's `BTreeMap<usize, EmpiricalStats64>::get(&n)` onto our array.
/// For v1.0.2 only the `None`-block-size branches are reachable; this exists
/// for forward compatibility.
fn lookup_block_size(t: &EmpiricalStatsByBlockSize, n: usize) -> &EmpiricalStats32 {
    &t[n]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Independently selected validation inputs, not an archived market snapshot.
    const EXAMPLE_INPUTS: ProcessorInputs = ProcessorInputs {
        sp500_closing_value: 1000.0,
        real_earnings_10yr: 100.0,
        tips_yield_20yr: 0.03,
    };

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    #[ignore = "explicit private historical validation; requires external regression snapshot"]
    fn processor_matches_external_historical_snapshot() {
        let path = std::env::var("MERRILLFRONT_CALIBRATION_REGRESSION")
            .expect("Select the preserved private calibration regression snapshot explicitly");
        assert!(std::path::Path::new(&path).is_absolute());
        let expected: super::super::snapshot::SnapshotToml =
            toml::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
        let actual = process_regression_prediction_20yr_tips_yield(ProcessorInputs {
            sp500_closing_value: expected.inputs.sp500_closing_value,
            real_earnings_10yr: expected.inputs.real_earnings_10yr,
            tips_yield_20yr: expected.inputs.tips_yield_20yr,
        });
        assert_eq!(
            actual.expected_annual_stocks,
            expected.outputs.expected_annual_stocks
        );
        assert_eq!(
            actual.expected_annual_bonds,
            expected.outputs.expected_annual_bonds
        );
        assert_eq!(
            actual.expected_monthly_stocks,
            expected.outputs.expected_monthly_stocks
        );
        assert_eq!(
            actual.expected_monthly_bonds,
            expected.outputs.expected_monthly_bonds
        );
        assert_eq!(
            actual.annual_empirical_log_variance_stocks,
            expected.outputs.annual_empirical_log_variance_stocks
        );
    }

    // --- robustness: derived constants must stay finite over the live domain --
    //
    // The refresh binary feeds this processor live FRED/Shiller values. A
    // finiteness regression here would silently ship NaN/Inf into
    // data/calibration/snapshot.toml and from there into every MC path. The
    // snapshot_pinned() plausibility test (calibration.rs) is the committed-data
    // backstop; this proptest guards the *math* across the plausible input box.
    //
    // Note: this box is intentionally TIGHTER than `ProcessorInputs::validate`'s
    // accept band (e.g. tips here is [-0.02, 0.08] vs validate's [-0.05, 0.20]).
    // This guards the math over a realistic regime; validate() is the wider
    // outer gate that rejects degenerate fetches. Keep them decoupled — don't
    // widen one to match the other.

    proptest::proptest! {
        #[test]
        fn process_produces_finite_constants_across_plausible_inputs(
            sp500 in 1_000.0_f64..15_000.0,
            earnings in 50.0_f64..400.0,
            tips in -0.02_f64..0.08,
        ) {
            let out = process_regression_prediction_20yr_tips_yield(ProcessorInputs {
                sp500_closing_value: sp500,
                real_earnings_10yr: earnings,
                tips_yield_20yr: tips,
            });
            proptest::prop_assert!(out.expected_annual_stocks.is_finite(), "stocks not finite for sp500={sp500} earnings={earnings}");
            proptest::prop_assert!(out.expected_annual_bonds.is_finite());
            proptest::prop_assert!(out.expected_monthly_stocks.is_finite());
            proptest::prop_assert!(out.expected_monthly_bonds.is_finite());
            // Variance comes from the fixed V7 table → must be strictly positive
            // and finite regardless of the live inputs.
            proptest::prop_assert!(
                out.annual_empirical_log_variance_stocks.is_finite()
                    && out.annual_empirical_log_variance_stocks > 0.0,
                "variance {} not positive-finite", out.annual_empirical_log_variance_stocks
            );
            // Monthly is the 12th-root deannualization of annual — must agree.
            let derived = (1.0_f64 + out.expected_annual_stocks).powf(1.0 / 12.0) - 1.0;
            proptest::prop_assert!((out.expected_monthly_stocks - derived).abs() < 1e-9);
        }
    }

    // --- input validation: reject degenerate fetches before processing ------

    #[test]
    fn validate_accepts_invented_inputs() {
        // Regression guard: good live data must NOT be rejected.
        assert_eq!(EXAMPLE_INPUTS.validate(), Ok(()));
    }

    #[test]
    fn validate_rejects_nonpositive_or_nonfinite_sp500() {
        // NaN handled separately: NaN != NaN, so the carried value can't be
        // compared by equality — match the variant instead.
        for bad in [0.0, -1.0, f64::INFINITY, f64::NEG_INFINITY] {
            let inputs = ProcessorInputs {
                sp500_closing_value: bad,
                ..EXAMPLE_INPUTS
            };
            assert_eq!(
                inputs.validate(),
                Err(InputValidationError::Sp500NotPositiveFinite(bad)),
                "sp500={bad} should be rejected"
            );
        }
        let nan = ProcessorInputs {
            sp500_closing_value: f64::NAN,
            ..EXAMPLE_INPUTS
        };
        assert!(matches!(
            nan.validate(),
            Err(InputValidationError::Sp500NotPositiveFinite(v)) if v.is_nan()
        ));
    }

    #[test]
    fn validate_rejects_nonpositive_or_nonfinite_earnings() {
        for bad in [0.0, -50.0, f64::INFINITY] {
            let inputs = ProcessorInputs {
                real_earnings_10yr: bad,
                ..EXAMPLE_INPUTS
            };
            assert_eq!(
                inputs.validate(),
                Err(InputValidationError::RealEarningsNotPositiveFinite(bad)),
                "earnings={bad} should be rejected"
            );
        }
        let nan = ProcessorInputs {
            real_earnings_10yr: f64::NAN,
            ..EXAMPLE_INPUTS
        };
        assert!(matches!(
            nan.validate(),
            Err(InputValidationError::RealEarningsNotPositiveFinite(v)) if v.is_nan()
        ));
    }

    #[test]
    fn validate_rejects_implausible_tips_yield() {
        // Below band, above band, unit error (2.48 vs 0.0248), and Inf.
        for bad in [-0.10, 0.25, 2.48, f64::INFINITY] {
            let inputs = ProcessorInputs {
                tips_yield_20yr: bad,
                ..EXAMPLE_INPUTS
            };
            assert_eq!(
                inputs.validate(),
                Err(InputValidationError::TipsYieldImplausible { value: bad }),
                "tips={bad} should be rejected"
            );
        }
        let nan = ProcessorInputs {
            tips_yield_20yr: f64::NAN,
            ..EXAMPLE_INPUTS
        };
        assert!(matches!(
            nan.validate(),
            Err(InputValidationError::TipsYieldImplausible { value }) if value.is_nan()
        ));
    }

    #[test]
    fn validate_accepts_tips_yield_band_edges() {
        for ok in [-0.05, 0.0, 0.20] {
            let inputs = ProcessorInputs {
                tips_yield_20yr: ok,
                ..EXAMPLE_INPUTS
            };
            assert_eq!(inputs.validate(), Ok(()), "tips={ok} should be accepted");
        }
    }

    #[test]
    fn process_zero_sp500_yields_nonfinite_constants() {
        // CHARACTERIZATION of an unguarded failure mode: sp500_closing_value = 0
        // makes one_over_cape = earnings/0 = +inf, which propagates through the
        // CAPE regressions into a non-finite expected_annual_stocks. The
        // processor does NOT validate its inputs — the refresh binary is
        // responsible for rejecting absurd FRED values before they reach here
        // (and snapshot_pinned()'s plausibility test catches a bad committed
        // snapshot). This test pins the current behavior so the gap is visible;
        // if input validation is later added to the processor, update this.
        let out = process_regression_prediction_20yr_tips_yield(ProcessorInputs {
            sp500_closing_value: 0.0,
            real_earnings_10yr: 170.8,
            tips_yield_20yr: 0.0248,
        });
        assert!(
            !out.expected_annual_stocks.is_finite(),
            "expected non-finite stocks for sp500=0, got {}; if the processor \
             gained input validation, update this characterization test",
            out.expected_annual_stocks
        );
    }
}
