//! Calibration constants — expected returns and log-variance — used by
//! all strategy implementations (TPAW, SPAW). Single source of truth.
//!
//! v1.0.2 in-flight: vendored processor + refresh_calibration binary;
//! `Calibration` is loaded from `data/calibration/snapshot.toml` via
//! `Calibration::snapshot_pinned()` (LazyLock parsing the embedded TOML).
//!
//! See:
//!   - data/calibration/snapshot.toml (raw inputs + provenance)
//!   - docs/architecture/decisions/0014-tpaw-calibration-pinned-to-snapshot.md
//!   - docs/plans/2026-05-14-v1.0.2-live-calibration-design.md (rationale)

/// The exact calibration compiled into this engine, including its provenance.
/// Study preparation freezes these bytes instead of reading a source checkout.
pub const EMBEDDED_TOML: &str = include_str!(concat!(env!("OUT_DIR"), "/snapshot.toml"));

pub mod process;
pub mod snapshot;
pub mod types;

#[cfg(feature = "refresh-bin")]
pub mod fetch;
#[cfg(feature = "refresh-bin")]
pub mod shiller;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Calibration {
    pub expected_annual_stocks: f32,
    pub expected_annual_bonds: f32,
    pub expected_monthly_stocks: f32,
    pub expected_monthly_bonds: f32,
    pub annual_empirical_log_variance_stocks: f32,
    /// Annuity money's-worth LOADING factor λ (n7b / ADR 0057) — a GLOBAL
    /// swappable constant for SPIA pricing, NOT a market-fetched return.
    /// Default `0.06` (Boyer, Box-Couillard & Michaud 2019, JEBO — Canadian
    /// MWR 0.94); range `[0, 0.2]`. Alternatives documented at the pricing
    /// site: `0.07` (Mitchell-Poterba-Warshawsky-Brown 1999, US); `0.0` =
    /// fair-pricing (pure-Yaari) sensitivity. Lives on `Calibration` so it
    /// rides the snapshot single-source-of-truth + `--calibration_toml`
    /// override; sourced from `Outputs::annuity_loading_lambda`.
    pub annuity_loading_lambda: f32,
    /// TERM life-insurance calibration FACTOR (zrxu / ADR 0058) — a GLOBAL
    /// swappable BARE multiplier for term-life pricing
    /// (`premium = coverage · (NSP/ä) · factor`). Default `0.4168` (< 1):
    /// population mortality over-prices term, so the factor discounts the net to
    /// the npq0 quote ($50–65/mo 20-yr, ~$79/mo 30-yr per $1M, healthy ~36yo).
    /// Sourced from `Outputs::term_life_factor`.
    pub term_life_factor: f32,
    /// PERMANENT (whole-life) calibration FACTOR (zrxu / ADR 0058) — same role as
    /// `term_life_factor`. Default `1.3871` (> 1), calibrated to the PolicyAdvisor
    /// participating-whole-life band (npq0: $13–17k/yr per $1M). Also absorbs the
    /// deferred exempt-policy cash-value pre-funding (the `{premium out, benefit
    /// in}` simplification → conservatively over-prices permanent). Sourced from
    /// `Outputs::permanent_life_factor`.
    pub permanent_life_factor: f32,
    // NB: the IDI premium is no longer a calibration factor — it is a CONFIGURED
    // per-owner product in `household.yaml` (ADR 0070, merrillfront-izio). The
    // former `di_premium_factor` was removed with the endogenous DI pricing.
}

use std::sync::{LazyLock, OnceLock};

use crate::calibration::snapshot::{Outputs, SnapshotToml};

/// Runtime override for `Calibration::active()`. Set once at process startup
/// (e.g. by `finplan score --calibration-toml <path>`); thereafter `active()`
/// returns the override instead of the snapshot-pinned default.
///
/// **Test-time use.** The intended consumer is the score-binary golden tests,
/// which pass a V7-historical-reference TOML so goldens stay calibration-
/// independent (the goldens test math against a fixed reference; live
/// `snapshot.toml` is for production code).
static OVERRIDE: OnceLock<Calibration> = OnceLock::new();

impl Calibration {
    /// Returns the active calibration: the override (if set) or the
    /// snapshot-pinned default. Call sites in `default_tpaw_config` /
    /// `default_spaw_config` use this rather than `snapshot_pinned()` directly
    /// so test-time overrides work without rewiring the call chain.
    pub fn active() -> &'static Self {
        OVERRIDE.get().unwrap_or_else(Self::snapshot_pinned)
    }

    /// Install a runtime override. Must be called before any consumer reads
    /// `active()`; the override is one-shot (subsequent calls return an error).
    /// `toml_text` is the contents of a snapshot-shaped TOML file.
    pub fn set_override_from_toml(toml_text: &str) -> Result<(), CalibrationOverrideError> {
        let parsed: SnapshotToml =
            toml::from_str(toml_text).map_err(CalibrationOverrideError::TomlParse)?;
        let cal = Calibration::from_outputs(&parsed.outputs);
        OVERRIDE
            .set(cal)
            .map_err(|_| CalibrationOverrideError::AlreadySet)
    }

    /// Returns the `RegressionPrediction_20YearTIPSYield` calibration pinned to
    /// `data/calibration/snapshot.toml` (embedded via `include_str!` and parsed
    /// lazily on first access).
    ///
    /// Other upstream modes (`ConservativeEstimate`, `OneOverCAPE`, `Historical`,
    /// `FixedEquityPremium`, `Custom`, `Fixed`) are computed by the same processor
    /// as intermediates — see `crates/market/src/calibration/process.rs` module
    /// docstring. Adding them is a constructor-widening change here; no new
    /// fetching required.
    ///
    /// Panics on first call if the TOML is malformed — regenerate via:
    ///   `cargo run -p market --features refresh-bin --bin refresh_calibration`
    pub fn snapshot_pinned() -> &'static Self {
        static PINNED: LazyLock<Calibration> = LazyLock::new(|| {
            let parsed: SnapshotToml = toml::from_str(EMBEDDED_TOML).expect(
                "data/calibration/snapshot.toml is malformed — regenerate via \
                 `cargo run -p market --features refresh-bin --bin refresh_calibration`",
            );
            Calibration::from_outputs(&parsed.outputs)
        });
        &PINNED
    }

    fn from_outputs(o: &Outputs) -> Self {
        Calibration {
            expected_annual_stocks: o.expected_annual_stocks as f32,
            expected_annual_bonds: o.expected_annual_bonds as f32,
            expected_monthly_stocks: o.expected_monthly_stocks as f32,
            expected_monthly_bonds: o.expected_monthly_bonds as f32,
            annual_empirical_log_variance_stocks: o.annual_empirical_log_variance_stocks as f32,
            annuity_loading_lambda: o.annuity_loading_lambda as f32,
            term_life_factor: o.term_life_factor as f32,
            permanent_life_factor: o.permanent_life_factor as f32,
        }
    }
}

#[derive(Debug, thiserror::Error)]
pub enum CalibrationOverrideError {
    #[error("calibration TOML parse: {0}")]
    TomlParse(#[from] toml::de::Error),
    #[error("Calibration::set_override_from_toml called more than once")]
    AlreadySet,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snapshot_pinned_parses_and_has_plausible_values() {
        let c = Calibration::snapshot_pinned();
        // Stocks expected return: positive, within a sane real-return
        // band (1% to 15%). Catches the placeholder zero values.
        assert!(
            c.expected_annual_stocks > 0.01 && c.expected_annual_stocks < 0.15,
            "expected_annual_stocks = {} outside sane range",
            c.expected_annual_stocks
        );
        assert!(
            c.expected_annual_bonds > 0.0 && c.expected_annual_bonds < 0.06,
            "expected_annual_bonds = {} outside sane range",
            c.expected_annual_bonds
        );
        assert!(
            c.annual_empirical_log_variance_stocks > 0.005
                && c.annual_empirical_log_variance_stocks < 0.10,
            "variance = {} outside sane range",
            c.annual_empirical_log_variance_stocks
        );
        // Equity premium positive.
        assert!(
            c.expected_annual_stocks > c.expected_annual_bonds,
            "stocks {} <= bonds {}",
            c.expected_annual_stocks,
            c.expected_annual_bonds
        );
        // Monthly should be derivable from annual; loose check.
        let derived_monthly_stocks = (1.0_f32 + c.expected_annual_stocks).powf(1.0 / 12.0) - 1.0;
        assert!(
            (c.expected_monthly_stocks - derived_monthly_stocks).abs() < 1e-5,
            "monthly_stocks {} disagrees with derived {}",
            c.expected_monthly_stocks,
            derived_monthly_stocks
        );
        let derived_monthly_bonds = (1.0_f32 + c.expected_annual_bonds).powf(1.0 / 12.0) - 1.0;
        assert!(
            (c.expected_monthly_bonds - derived_monthly_bonds).abs() < 1e-5,
            "monthly_bonds {} disagrees with derived {}",
            c.expected_monthly_bonds,
            derived_monthly_bonds
        );
    }
}
