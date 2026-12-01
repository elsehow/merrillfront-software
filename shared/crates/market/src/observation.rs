//! `MarketObservation` — one month of joint market state. The unit of
//! `BlockBootstrapSampler` emission. Replaces `HistoricalReturnQuadruple`
//! per ADR 0040. Carries per-asset decomposed returns plus orthogonal
//! macro indicators.

use crate::AssetReturn;
use domain::YearMonth;
use domain::rate::InterestRate;
use domain::{AssetClass, Country};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MarketObservation {
    pub date: YearMonth,
    /// Per-asset decomposed return. Keys are stable `AssetId` tags.
    /// Sparse: an `AssetId` variant may be absent from a given month
    /// if its underlying series doesn't cover that month (e.g. TSX
    /// total returns are not yet vendored — see ADR 0040).
    pub assets: BTreeMap<AssetId, AssetReturn>,
    /// Macro indicators orthogonal to asset returns.
    pub macros: MacroIndicators,
}

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct MacroIndicators {
    pub real_rate: InterestRate,
    pub inflation: InterestRate,
    /// CAD/USD real exchange-rate **level** for this month: the value of
    /// one U.S. dollar in Canadian dollars (USD/CAD; 1.38 = USD 1 → CAD
    /// 1.38), CPI-deflated. Like `real_rate`/`inflation`, this is a
    /// rate-like scalar carried as a level (NOT a month-over-month
    /// return). The block-bootstrap emits it as the 5th macro leg
    /// (`SYNTH_CADUSD`, bead 1th) sampled by the SAME `hist_idx` as the
    /// equity/rate quadruple, so equity↔FX co-movement (incl. crash-time
    /// flight-to-USD) is preserved by construction — the same additive
    /// move SYNTH_TIPS made (ADR 0029 / ADR 0054). Source: vendored
    /// `data/calibration/fx/cad_usd_real.csv` (bead idjy), joined onto the
    /// V7 calendar in `observations.rs`. Default 1.0 (parity numéraire) on
    /// synthetic fixtures that don't model FX.
    pub cad_usd: InterestRate,
    /// Canadian REAL short rate for this month: the realized nominal
    /// 3-month Government of Canada Treasury-bill rate, CPI-deflated by
    /// realized 12-month trailing Canadian inflation. Like `real_rate`,
    /// this is an annualized real rate-like scalar carried as a LEVEL (NOT
    /// a month-over-month return). The block-bootstrap can emit it as a
    /// `Sampled` macro leg (`CAD_SHORT_RATE`, bead s71e) read by the SAME
    /// `hist_idx` as the equity/rate quadruple, so it co-moves with equity
    /// / FX / `real_rate` by construction (ADR 0029). It feeds the FX-hedge
    /// CAD-cash bucket return (bead sa3m) and CAD SPIA pricing (bead 7l0y).
    /// Source: vendored `data/calibration/yields/cad_short_rate_real.csv`
    /// (StatCan v122531, nominal→real), joined onto the V7 calendar in
    /// `observations.rs` via `cad_short_rate::level_at`. Default 0.0 on
    /// synthetic fixtures that don't model the CAD short rate.
    pub cad_short_rate: InterestRate,
    /// Canadian REAL long rate for this month: the realized nominal long-term
    /// (over 10 years) Government of Canada benchmark bond yield, CPI-deflated
    /// by realized 12-month trailing Canadian inflation. Like `real_rate` and
    /// `cad_short_rate`, this is an annualized real rate-like scalar carried as
    /// a LEVEL (NOT a month-over-month return). The block-bootstrap can emit it
    /// as a `Sampled` macro leg (`CAD_LONG_RATE`, bead eopk) read by the SAME
    /// `hist_idx` as the equity/rate quadruple, so it co-moves with equity /
    /// FX / `real_rate` / `cad_short_rate` by construction (ADR 0029). It is
    /// reserved for CAD-denominated long-horizon discounting follow-ons; the
    /// leg ships opt-in/unused for now (pricing route deferred). Source:
    /// vendored `data/calibration/yields/cad_long_rate_real.csv` (StatCan
    /// v122544, nominal→real), joined onto the V7 calendar in `observations.rs`
    /// via `cad_long_rate::level_at`. Default 0.0 on synthetic fixtures that
    /// don't model the CAD long rate.
    pub cad_long_rate: InterestRate,
}

impl MacroIndicators {
    /// The synthetic-fixture default FX level: `1.0` (1 USD = 1 CAD,
    /// parity numéraire). Fixtures that don't model FX read this; the
    /// production V7 series overrides it from the vendored CAD/USD series.
    pub const DEFAULT_CAD_USD: Decimal = Decimal::ONE;

    /// The synthetic-fixture default CAD short rate: `0.0` (no rate
    /// modeled). Fixtures that don't model the CAD short rate read this;
    /// the production V7 series overrides it from the vendored
    /// `cad_short_rate_real.csv` via `cad_short_rate::level_at`.
    pub const DEFAULT_CAD_SHORT_RATE: Decimal = Decimal::ZERO;

    /// The synthetic-fixture default CAD long rate: `0.0` (no rate
    /// modeled). Fixtures that don't model the CAD long rate read this;
    /// the production V7 series overrides it from the vendored
    /// `cad_long_rate_real.csv` via `cad_long_rate::level_at`.
    pub const DEFAULT_CAD_LONG_RATE: Decimal = Decimal::ZERO;
}

impl MarketObservation {
    /// Build a synthetic [`MarketObservation`] for tests + examples.
    ///
    /// The four scalar inputs mirror the legacy `HistoricalReturnQuadruple`
    /// shape (stocks, bonds, real_rate, inflation as f64 monthly returns)
    /// — convenient drop-in for fixtures that don't care about
    /// yield/withholding decomposition. Stocks/bonds totals flow entirely
    /// into `price_appreciation` (zero yield); macros use
    /// `Decimal::from_f64_retain` for fidelity. Source country defaults to
    /// US.
    ///
    /// For the production V7 series, use [`crate::V7_OBSERVATIONS`].
    pub fn test_fixture(
        date: YearMonth,
        stocks: f64,
        bonds: f64,
        real_rate: f64,
        inflation: f64,
    ) -> Self {
        let mut assets = BTreeMap::new();
        assets.insert(
            AssetId::Sp500Us,
            AssetReturn {
                dividend_yield: 0.0,
                interest_yield: 0.0,
                foreign_withholding: 0.0,
                price_appreciation: stocks,
                source_country: Country::US,
                asset_class: AssetClass::Equity,
            },
        );
        assets.insert(
            AssetId::Treasury10YrUs,
            AssetReturn {
                dividend_yield: 0.0,
                interest_yield: 0.0,
                foreign_withholding: 0.0,
                price_appreciation: bonds,
                source_country: Country::US,
                asset_class: AssetClass::Bond,
            },
        );
        MarketObservation {
            date,
            assets,
            macros: MacroIndicators {
                real_rate: InterestRate::new(
                    Decimal::from_f64_retain(real_rate).unwrap_or(Decimal::ZERO),
                ),
                inflation: InterestRate::new(
                    Decimal::from_f64_retain(inflation).unwrap_or(Decimal::ZERO),
                ),
                // Synthetic fixtures don't model FX: parity numéraire
                // (1 USD = 1 CAD). The production V7 series overrides this
                // from the vendored CAD/USD series. See
                // `MacroIndicators::DEFAULT_CAD_USD`.
                cad_usd: InterestRate::new(MacroIndicators::DEFAULT_CAD_USD),
                // Synthetic fixtures don't model the CAD short rate: 0.0.
                // The production V7 series overrides this from the vendored
                // cad_short_rate_real.csv. See
                // `MacroIndicators::DEFAULT_CAD_SHORT_RATE`.
                cad_short_rate: InterestRate::new(MacroIndicators::DEFAULT_CAD_SHORT_RATE),
                // Synthetic fixtures don't model the CAD long rate: 0.0.
                // The production V7 series overrides this from the vendored
                // cad_long_rate_real.csv. See
                // `MacroIndicators::DEFAULT_CAD_LONG_RATE`.
                cad_long_rate: InterestRate::new(MacroIndicators::DEFAULT_CAD_LONG_RATE),
            },
        }
    }

    /// Build a synthetic [`MarketObservation`] that also sets the FX
    /// (`cad_usd`) leg — for tests exercising the SYNTH_CADUSD bootstrap
    /// leg / the currency-conversion seam (bead 1th). All other fields
    /// match [`Self::test_fixture`].
    pub fn test_fixture_with_fx(
        date: YearMonth,
        stocks: f64,
        bonds: f64,
        real_rate: f64,
        inflation: f64,
        cad_usd: f64,
    ) -> Self {
        let mut obs = Self::test_fixture(date, stocks, bonds, real_rate, inflation);
        obs.macros.cad_usd =
            InterestRate::new(Decimal::from_f64_retain(cad_usd).unwrap_or(Decimal::ONE));
        obs
    }
}

/// Stable identifiers for the vendored asset return series. Closed
/// universe; extends additively. The `source_country` + `asset_class`
/// metadata lives on the `AssetReturn` value, not on the key — the key
/// is just a stable identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum AssetId {
    /// S&P 500 (US qualified-dividend equity). Sourced from V7 stocks
    /// total + Shiller dividend yield CSV.
    Sp500Us,
    /// 10-year Treasury (US ordinary-interest bond proxy). Sourced from
    /// V7 bonds total + Shiller long-rate CSV.
    Treasury10YrUs,
    /// TSX Composite (CA eligible-dividend equity). Reserved variant;
    /// not populated in `V7_OBSERVATIONS` until a TSX total-return
    /// series is vendored. Yield-only data is read from the TSX CSV
    /// directly by the tax projection in the interim.
    TsxCa,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    #[test]
    fn asset_id_serde_roundtrip() {
        for id in [AssetId::Sp500Us, AssetId::Treasury10YrUs, AssetId::TsxCa] {
            let s = serde_json::to_string(&id).unwrap();
            let back: AssetId = serde_json::from_str(&s).unwrap();
            assert_eq!(id, back);
        }
    }

    #[test]
    fn asset_id_ordering_stable() {
        let mut v = vec![AssetId::TsxCa, AssetId::Sp500Us, AssetId::Treasury10YrUs];
        v.sort();
        assert_eq!(
            v,
            vec![AssetId::Sp500Us, AssetId::Treasury10YrUs, AssetId::TsxCa]
        );
    }

    #[test]
    fn market_observation_serde_roundtrip() {
        let date = YearMonth::new(2026, 5).unwrap();
        let mut assets = BTreeMap::new();
        assets.insert(
            AssetId::Sp500Us,
            AssetReturn {
                dividend_yield: 0.015,
                interest_yield: 0.0,
                foreign_withholding: 0.0,
                price_appreciation: 0.08,
                source_country: Country::US,
                asset_class: AssetClass::Equity,
            },
        );
        let obs = MarketObservation {
            date,
            assets,
            macros: MacroIndicators {
                real_rate: InterestRate::new(Decimal::from_str("0.02").unwrap()),
                inflation: InterestRate::new(Decimal::from_str("0.025").unwrap()),
                cad_usd: InterestRate::new(Decimal::from_str("1.37").unwrap()),
                cad_short_rate: InterestRate::new(Decimal::from_str("0.015").unwrap()),
                cad_long_rate: InterestRate::new(Decimal::from_str("0.025").unwrap()),
            },
        };
        let json = serde_json::to_string(&obs).unwrap();
        let back: MarketObservation = serde_json::from_str(&json).unwrap();
        assert_eq!(obs, back);
    }
}
