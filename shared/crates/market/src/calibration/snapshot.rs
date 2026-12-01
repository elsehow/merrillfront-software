//! Serde schema for `data/calibration/snapshot.toml`.
//!
//! Three sections:
//!   - `[provenance]` — refresh date, upstream SHA, source attributions
//!   - `[inputs]`     — raw market values fed to the processor
//!   - `[outputs]`    — five derived constants consumed by TPAW + SPAW
//!
//! v1.0.1 used the same shape with `[outputs]` rather than `[derived]`;
//! v1.0.2 preserves field names for continuity.

use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct SnapshotToml {
    pub provenance: Provenance,
    pub inputs: Inputs,
    pub outputs: Outputs,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct Provenance {
    pub snapshot_date: String,
    pub upstream_repo: String,
    pub upstream_git_sha: String,
    /// `"v7"` etc. — bumps when we re-vendor upstream's historical-returns module.
    pub historical_returns_version: String,
    pub sp500_source: String,
    pub real_earnings_source: String,
    pub tips_yield_source: String,
    /// v1.0.3+ — URL the Shiller xls was fetched from. Pre-v1.0.3 snapshots
    /// (which read from the vendored const table) omitted this field.
    #[serde(default)]
    pub shiller_url: Option<String>,
    /// v1.0.3+ — year-month of the newest populated `Real Earnings` row in
    /// the xls (typically 1-2 months behind today).
    #[serde(default)]
    pub shiller_last_row_date: Option<String>,
    /// v1.0.3+ — SHA256 (hex) of the raw xls bytes. Lets a future audit
    /// detect Shiller's silent historical revisions (CPI rebasings).
    #[serde(default)]
    pub shiller_xls_sha256: Option<String>,
}

#[derive(Serialize, Deserialize, Debug, Clone)]
pub struct Inputs {
    pub sp500_closing_value: f64,
    pub real_earnings_10yr: f64,
    /// 20yr TIPS yield as a decimal (0.03, not 2.48).
    pub tips_yield_20yr: f64,
    /// Refresh-binary wall-clock time, ms epoch.
    pub snapshot_date_ms: i64,
    /// SP500 row date at 4pm NY close, ms epoch. Optional in v1.0.1's TOML
    /// where this field didn't exist; refresh binary always writes it.
    #[serde(default)]
    pub sp500_closing_time_ms: Option<i64>,
    /// TIPS row date at 4pm NY close, ms epoch. Optional, same reasoning.
    #[serde(default)]
    pub tips_closing_time_ms: Option<i64>,
    /// v1.0.3+ — start of the 120-month window backing `real_earnings_10yr`
    /// (YYYY-MM). Pre-v1.0.3 (vendored const) snapshots omitted this field.
    #[serde(default)]
    pub real_earnings_window_start: Option<String>,
    /// v1.0.3+ — end of the 120-month window (YYYY-MM).
    #[serde(default)]
    pub real_earnings_window_end: Option<String>,
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
pub struct Outputs {
    pub expected_annual_stocks: f64,
    pub expected_annual_bonds: f64,
    pub expected_monthly_stocks: f64,
    pub expected_monthly_bonds: f64,
    pub annual_empirical_log_variance_stocks: f64,
    /// Annuity money's-worth LOADING factor λ (n7b / ADR 0057). NOT a
    /// market-fetched output — a GLOBAL swappable constant for the SPIA
    /// pricing sensitivity, carried here so it rides the existing
    /// `Calibration` single-source-of-truth + `--calibration_toml` override
    /// path. `#[serde(default)]` → `default_lambda()` (0.06) so pre-n7b
    /// snapshots (and any TOML omitting it) deserialize unchanged and goldens
    /// don't churn. Range `[0, 0.2]`; `0.06` = Boyer, Box-Couillard & Michaud
    /// (2019, JEBO) Canadian MWR 0.94; `0.07` = Mitchell-Poterba-Warshawsky-
    /// Brown (1999) US alternative; `0.0` = the fair-pricing (pure-Yaari)
    /// sensitivity.
    #[serde(default = "default_lambda")]
    pub annuity_loading_lambda: f64,
    /// TERM life-insurance calibration FACTOR (zrxu / ADR 0058). NOT a
    /// market-fetched output — a GLOBAL swappable constant for term-life pricing,
    /// carried here so it rides the `Calibration` SSOT + `--calibration_toml`
    /// override path (mirrors `annuity_loading_lambda`). The model charges the
    /// constant monthly premium `coverage · (NSP / ä) · factor`, where `NSP / ä`
    /// is the NET level monthly premium from the household survival curve.
    /// `#[serde(default)]` → `default_term_life_factor()` (0.4168).
    ///
    /// **A bare factor (may be `< 1`), NOT `1 + loading`.** The NET premium is
    /// priced off the StatCan **population** table (×0.75 household-select), which
    /// OVER-states medically-**underwritten insured** mortality. At the model's
    /// bootstrap-mean `r̄_nom ≈ 0.0237` the population NET monthly premium for a
    /// healthy 36-yo male's $1M term is **~$137/mo (20-yr)** and **~$191/mo
    /// (30-yr)** — ~2.4× the npq0 quotes (~$57 / ~$79). A `(1+loading)` form could
    /// never reach the quote; the factor `< 1` DISCOUNTS the population net down
    /// to the underwritten level. It subsumes the **population→select-insured
    /// mortality adjustment + the insurer load** in one calibrated multiplier.
    ///
    /// **Calibration (cited — `npq0`):** factor **0.4168** charges **$57.1/mo
    /// (20-yr)** and **$79.6/mo (30-yr)** — both inside the PolicyMe /
    /// PolicyAdvisor Canadian bands ($50–65/mo 20-yr, ~$79/mo 30-yr). A SINGLE
    /// factor reproducing BOTH tenors validates it (not a per-tenor fudge).
    ///
    /// **Dual of the annuity's one-table direction:** for the annuity, population
    /// mortality is conservative (understates annuitant longevity → SPIA cheap);
    /// for life insurance the SAME population table OVER-prices (overstates
    /// insured death rates), so the factor corrects in the opposite direction.
    #[serde(default = "default_term_life_factor")]
    pub term_life_factor: f64,
    /// PERMANENT (whole-life) life-insurance calibration FACTOR (zrxu / ADR 0058).
    /// Same pricing identity + override path as `term_life_factor`, calibrated to
    /// the permanent quote band. `#[serde(default)]` → `default_permanent_life_factor()`
    /// (1.3871).
    ///
    /// **Calibration (cited — `npq0`):** the population NET whole-life level
    /// premium for a 36-yo male's $1M is **~$901/mo (~$10.8k/yr)** at the model's
    /// discount rate. Factor **1.3871** charges **$1,250/mo = $15,000/yr**, the
    /// midpoint of the PolicyAdvisor participating-whole-life band ($13–17k/yr per
    /// $1M; npq0). Note the permanent factor is `> 1` while term is `< 1`:
    /// population mortality over-prices the rare near-term death (term) much more
    /// than the eventual-certain death (permanent), and the permanent factor also
    /// ABSORBS the deferred exempt-policy cash-value pre-funding.
    ///
    /// **The permanent factor ABSORBS the deferred cash-value pre-funding** (the
    /// `{premium out, benefit in}` simplification): the real quoted premium
    /// pre-funds a tax-sheltered cash value the model does NOT credit, so charging
    /// the full quoted premium while crediting only the death benefit
    /// conservatively OVER-prices permanent — the correct bias for the study's
    /// thesis ("permanent only if the tail arbitrage pencils"). A follow-up bead
    /// models the cash-value accumulation explicitly.
    #[serde(default = "default_permanent_life_factor")]
    pub permanent_life_factor: f64,
    // NB: the IDI premium left calibration entirely (ADR 0070, merrillfront-izio).
    // It is now a CONFIGURED per-owner product in `household.yaml`
    // (`disability_insurance:`), not a derived `base × di_premium_factor`. The
    // former `di_premium_factor` output was removed; any stale TOML key is ignored
    // (serde tolerates unknown fields here), so old snapshots still deserialize.
}

/// Default annuity loading λ when a snapshot TOML omits it: 0.06 (Boyer 2019,
/// Canadian primary source). See `Outputs::annuity_loading_lambda`.
fn default_lambda() -> f64 {
    0.06
}

/// Default term-life calibration factor (0.4168) — see `Outputs::term_life_factor`
/// for the npq0 calibration (population→select-insured adjustment + load; < 1).
fn default_term_life_factor() -> f64 {
    0.4168
}

/// Default permanent-life calibration factor (1.3871) — see
/// `Outputs::permanent_life_factor` for the npq0 calibration (includes the
/// deferred cash-value absorption; > 1).
fn default_permanent_life_factor() -> f64 {
    1.3871
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrips_through_toml() {
        let snap = SnapshotToml {
            provenance: Provenance {
                snapshot_date: "2026-05-14".into(),
                upstream_repo: "https://example.invalid/invented-upstream".into(),
                upstream_git_sha: "abc123".into(),
                historical_returns_version: "v7".into(),
                sp500_source: "FRED SP500".into(),
                real_earnings_source: "Shiller ie_data.xls (live)".into(),
                tips_yield_source: "Treasury.gov".into(),
                shiller_url: Some("https://econ.yale.edu/~shiller/data/ie_data.xls".into()),
                shiller_last_row_date: Some("2026-04".into()),
                shiller_xls_sha256: Some("abc".into()),
            },
            inputs: Inputs {
                sp500_closing_value: 5950.12,
                real_earnings_10yr: 100.00,
                tips_yield_20yr: 0.0234,
                snapshot_date_ms: 1_747_234_800_000,
                sp500_closing_time_ms: Some(1_747_234_800_000),
                tips_closing_time_ms: Some(1_747_234_800_000),
                real_earnings_window_start: Some("2016-05".into()),
                real_earnings_window_end: Some("2026-04".into()),
            },
            outputs: Outputs {
                expected_annual_stocks: 0.05,
                expected_annual_bonds: 0.023,
                expected_monthly_stocks: 0.004,
                expected_monthly_bonds: 0.002,
                annual_empirical_log_variance_stocks: 0.02,
                annuity_loading_lambda: 0.06,
                term_life_factor: 0.4168,
                permanent_life_factor: 1.3871,
            },
        };
        let text = toml::to_string_pretty(&snap).expect("serialize");
        let parsed: SnapshotToml = toml::from_str(&text).expect("deserialize");
        assert_eq!(parsed.outputs, snap.outputs);
        assert_eq!(
            parsed.inputs.sp500_closing_value,
            snap.inputs.sp500_closing_value
        );
    }

    #[test]
    fn parses_v1_0_1_style_snapshot_without_optional_timestamp_fields() {
        // v1.0.1's TOML didn't have sp500_closing_time_ms / tips_closing_time_ms.
        // Confirm we still deserialize cleanly.
        let v101 = r#"
[provenance]
snapshot_date = "2026-05-14"
upstream_repo = "https://example.invalid/invented-upstream"
upstream_git_sha = "492c3819ae5b54d451da8b049dff2dc05a1b0087"
historical_returns_version = "v7"
sp500_source = "FRED SP500"
real_earnings_source = "upstream bundled"
tips_yield_source = "Treasury.gov"

[inputs]
sp500_closing_value = 1000.0
real_earnings_10yr = 100.0
tips_yield_20yr = 0.03
snapshot_date_ms = 1778716800000

[outputs]
expected_annual_stocks = 0.05
expected_annual_bonds = 0.025
expected_monthly_stocks = 0.004
expected_monthly_bonds = 0.002
annual_empirical_log_variance_stocks = 0.04
"#;
        let parsed: SnapshotToml = toml::from_str(v101).expect("parse v1.0.1-shape");
        assert_eq!(parsed.outputs.expected_annual_stocks, 0.05);
        assert!(parsed.inputs.sp500_closing_time_ms.is_none());
        // A pre-n7b snapshot omits `annuity_loading_lambda` → defaults to 0.06
        // (Boyer 2019), so goldens / existing TOMLs don't churn.
        assert_eq!(parsed.outputs.annuity_loading_lambda, 0.06);
        // A pre-zrxu snapshot omits the life-insurance factors → defaults
        // (npq0-calibrated 0.4168 / 1.3871), so existing TOMLs don't churn.
        assert_eq!(parsed.outputs.term_life_factor, 0.4168);
        assert_eq!(parsed.outputs.permanent_life_factor, 1.3871);
        // (The former `di_premium_factor` output is gone — DI is a configured
        // household product now, ADR 0070.)
    }
}
