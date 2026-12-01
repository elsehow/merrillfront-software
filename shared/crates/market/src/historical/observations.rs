//! `V7_OBSERVATIONS` — materializes the new [`MarketObservation`] series
//! by joining the untouched V7 totals (`v7::SERIES`) and the macro
//! companion series (`v7_extension::{REAL_RATE,INFLATION}_SERIES`) with
//! the vendored yield CSVs at module load via [`LazyLock`]. See ADR 0040.
//!
//! ## Why this lives separate from `v7.rs`
//!
//! `v7.rs` is upstream-vendored byte-identical Rust literals. The byte-
//! identity gate (re-derivation parity tests in
//! `crates/market/tests/v7_derivation_parity.rs`) depends on those bytes
//! never being touched here. The loader builds the decomposed
//! [`MarketObservation`] rows downstream of the literal arrays.
//!
//! ## Annual yield → monthly yield
//!
//! The yield CSVs (`data/calibration/yields/`) carry **annualized**
//! decimal yields (e.g. `0.0586` = 5.86%/yr). The V7 series carries
//! **monthly** raw returns (`new = old * (1 + r_monthly)`). Conversion:
//!
//! ```ignore
//! monthly_yield = (1.0 + annual_yield).powf(1.0 / 12.0) - 1.0;
//! ```
//!
//! ## Yield CSV coverage gap
//!
//! Yield CSVs cover `1871-01 → 2023-06` (S&P 500 dividend yield) and
//! `1871-01 → 2023-09` (10-yr Treasury). V7 covers `1871-01 → 2025-09`
//! (1857 months). For months where the CSV has no entry, the loader
//! falls back to `monthly_yield = 0.0`, so that month's full V7 total
//! becomes pure `price_appreciation`. The tax projection treats these
//! months as appreciation-only (no realized yield); see ADR 0040 and
//! `data/calibration/yields/PROVENANCE.toml` for the gap inventory.
//!
//! ## Bit-exact recomposition
//!
//! The derivation-parity test asserts
//! `(dividend_yield + interest_yield + price_appreciation) as f32 ==
//! v7::SERIES[i].stocks` (bitwise) — and likewise for bonds. To
//! preserve bits we compute `price_appreciation` as
//! `v7_total_as_f64 - monthly_yield` (`interest_yield` is `0.0` on
//! stocks; `dividend_yield` is `0.0` on bonds). The recomposition then
//! reduces to `(monthly_yield + (v7_total_as_f64 - monthly_yield)) as
//! f32`. For the magnitudes in play this round-trips identically in
//! f64 — the addition cancels the subtraction's rounding when both
//! operands sit at the same f64 ULP. See the parity tests for the
//! load-bearing assertion.

use crate::AssetReturn;
use crate::historical::{v7, v7_extension};
use crate::observation::{AssetId, MacroIndicators, MarketObservation};
use crate::vendored::{VendoredDataError, parse_year_month};
use domain::YearMonth;
use domain::rate::InterestRate;
use domain::{AssetClass, Country};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::sync::LazyLock;

const SP500_YIELD_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/sp500_dividend_yield.csv"));
const TREASURY_YIELD_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/treasury_10yr_yield.csv"));
const SP500_YIELD_FILE: &str = "data/calibration/yields/sp500_dividend_yield.csv";
const TREASURY_YIELD_FILE: &str = "data/calibration/yields/treasury_10yr_yield.csv";

/// Parses a yield CSV with header `date,<column_name>` into a
/// `YearMonth → annualized_decimal_yield` map. Errors on malformed rows
/// — the CSVs are vendored fixtures, so malformedness is a vendoring
/// bug; the `V7_OBSERVATIONS` loader `.expect()`s so it still fails
/// loud at module load.
fn parse_yield_csv(
    csv: &str,
    file: &'static str,
) -> Result<BTreeMap<YearMonth, f64>, VendoredDataError> {
    let mut map = BTreeMap::new();
    for line in csv.lines().skip(1) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let (date_str, yield_str) = line.split_once(',').ok_or_else(|| {
            VendoredDataError::new(file, format!("yield CSV row missing comma: {line:?}"))
        })?;
        let ym = parse_year_month(date_str, file)?;
        let val: f64 = yield_str.parse().map_err(|_| {
            VendoredDataError::new(file, format!("yield CSV value not f64: {yield_str:?}"))
        })?;
        map.insert(ym, val);
    }
    Ok(map)
}

/// V7 series as decomposed [`MarketObservation`] rows. Same length and
/// calendar as `v7::SERIES`; per-month asset returns split into
/// yield/withholding/price components so the tax projection can resolve
/// character. Macro indicators carry through verbatim from
/// `v7_extension::{REAL_RATE,INFLATION}_SERIES`.
pub static V7_OBSERVATIONS: LazyLock<Vec<MarketObservation>> =
    LazyLock::new(|| build_v7_observations().expect("vendored calibration data: V7 observations"));

/// Fallible core of [`V7_OBSERVATIONS`]: joins the V7 totals with the yield
/// CSVs and the macro companion series. Errors carry file/row context; any
/// failure is a vendoring bug (the static `.expect()`s at module load).
fn build_v7_observations() -> Result<Vec<MarketObservation>, VendoredDataError> {
    let sp500_annual = parse_yield_csv(SP500_YIELD_CSV, SP500_YIELD_FILE)?;
    let treasury_annual = parse_yield_csv(TREASURY_YIELD_CSV, TREASURY_YIELD_FILE)?;
    let mut out = Vec::with_capacity(v7::SERIES.len());
    for (i, q) in v7::SERIES.iter().enumerate() {
        // V7 series is position-indexed from (START_YEAR, START_MONTH).
        // With START_MONTH = 1, the calendar reduces to:
        //   year  = START_YEAR + i / 12
        //   month = (i % 12) + 1
        let total_months = i as u32;
        let year = v7::START_YEAR + (total_months / 12) as i32;
        let month = ((v7::START_MONTH - 1 + total_months % 12) % 12) + 1;
        let date = YearMonth::new(year, month).map_err(|e| {
            VendoredDataError::new("v7::SERIES", format!("calendar overflow at i={i}: {e}"))
        })?;

        // Annual → monthly yield. Missing months fall back to 0.0 so the
        // full V7 total becomes pure price_appreciation (see module docs).
        let sp500_y_monthly = sp500_annual
            .get(&date)
            .map(|a| (1.0_f64 + *a).powf(1.0 / 12.0) - 1.0)
            .unwrap_or(0.0);
        let treasury_y_monthly = treasury_annual
            .get(&date)
            .map(|a| (1.0_f64 + *a).powf(1.0 / 12.0) - 1.0)
            .unwrap_or(0.0);

        // f32 → f64 widening is lossless. `price_appreciation` is the
        // residual that makes `dividend_yield + price_appreciation`
        // recompose back to the original f32 bit-for-bit (see module
        // docs + the v7_derivation_parity test for the gate).
        let stocks_total_f64 = q.stocks as f64;
        let bonds_total_f64 = q.bonds as f64;

        let mut assets = BTreeMap::new();
        assets.insert(
            AssetId::Sp500Us,
            AssetReturn {
                dividend_yield: sp500_y_monthly,
                interest_yield: 0.0,
                foreign_withholding: 0.0,
                price_appreciation: stocks_total_f64 - sp500_y_monthly,
                source_country: Country::US,
                asset_class: AssetClass::Equity,
            },
        );
        assets.insert(
            AssetId::Treasury10YrUs,
            AssetReturn {
                dividend_yield: 0.0,
                interest_yield: treasury_y_monthly,
                foreign_withholding: 0.0,
                price_appreciation: bonds_total_f64 - treasury_y_monthly,
                source_country: Country::US,
                asset_class: AssetClass::Bond,
            },
        );

        // `from_f32_retain` preserves the f32's 7 digits of precision exactly,
        // matching the legacy `BlockBootstrapSampler`'s per-construction
        // conversion of `v7_extension::{REAL_RATE,INFLATION}_SERIES[i]`. The
        // bit-stability of `f32 → Decimal::from_f32_retain → Decimal → to_f32`
        // is what lets the sampler's emission stay byte-identical after the
        // migration off `HistoricalReturnQuadruple` (ADR 0040).
        let real_rate_dec = Decimal::from_f32_retain(v7_extension::REAL_RATE_SERIES[i])
            .ok_or_else(|| {
                VendoredDataError::new(
                    "v7_extension::REAL_RATE_SERIES",
                    format!("real_rate not convertible to Decimal at i={i}"),
                )
            })?;
        let inflation_dec = Decimal::from_f32_retain(v7_extension::INFLATION_SERIES[i])
            .ok_or_else(|| {
                VendoredDataError::new(
                    "v7_extension::INFLATION_SERIES",
                    format!("inflation not convertible to Decimal at i={i}"),
                )
            })?;

        // FX (CAD/USD real LEVEL) joined onto the same V7 calendar month —
        // the SYNTH_CADUSD macro leg (bead 1th). Exact Decimal from the
        // vendored series (`fx::level_at`); pre-1971 V7 months fall back to
        // the 1971-01 base level (≈ parity) per the FX module's documented
        // calendar-join fallback. Sampling FX by the same `hist_idx` as the
        // equity/rate quadruple carries equity↔FX co-movement for free
        // (ADR 0054). Distinct from `real_rate`/`inflation` (which are
        // rate-like too): all three are macro indicators carried as levels,
        // not asset returns.
        let cad_usd_dec = crate::historical::fx::level_at(date);

        // CAD real short rate (annualized real LEVEL) joined onto the same V7
        // calendar month — the CAD_SHORT_RATE macro leg (bead s71e). Exact
        // Decimal from the vendored series (`cad_short_rate::level_at`);
        // pre-1962 V7 months fall back to the 1962-01 base level per the
        // module's documented calendar-join fallback (same shape as the FX
        // pre-1971 fallback). Carried as a level like `real_rate`/`cad_usd`,
        // not an asset return.
        let cad_short_rate_dec = crate::historical::cad_short_rate::level_at(date);

        // CAD real long rate (annualized real LEVEL) joined onto the same V7
        // calendar month — the CAD_LONG_RATE macro leg (bead eopk). Exact
        // Decimal from the vendored series (`cad_long_rate::level_at`);
        // pre-1976 V7 months fall back to the 1976-01 base level per the
        // module's documented calendar-join fallback (same shape as the FX
        // pre-1971 fallback and the CAD short-rate pre-1962 fallback). Carried
        // as a level like `real_rate`/`cad_usd`/`cad_short_rate`, not an asset
        // return.
        let cad_long_rate_dec = crate::historical::cad_long_rate::level_at(date);

        out.push(MarketObservation {
            date,
            assets,
            macros: MacroIndicators {
                real_rate: InterestRate::new(real_rate_dec),
                inflation: InterestRate::new(inflation_dec),
                cad_usd: InterestRate::new(cad_usd_dec),
                cad_short_rate: InterestRate::new(cad_short_rate_dec),
                cad_long_rate: InterestRate::new(cad_long_rate_dec),
            },
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn parses_sp500_csv_first_row() {
        let map = parse_yield_csv(SP500_YIELD_CSV, SP500_YIELD_FILE).expect("vendored CSV parses");
        let ym = YearMonth::new(1871, 1).unwrap();
        let v = map.get(&ym).copied().expect("1871-01 in S&P yield CSV");
        // Header: date,sp500_dividend_yield_annual; first row 0.058559.
        assert!((v - 0.058559).abs() < 1e-12);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn parses_treasury_csv_last_row() {
        let map =
            parse_yield_csv(TREASURY_YIELD_CSV, TREASURY_YIELD_FILE).expect("vendored CSV parses");
        let ym = YearMonth::new(2023, 9).unwrap();
        let v = map
            .get(&ym)
            .copied()
            .expect("2023-09 in Treasury yield CSV");
        assert!((v - 0.040900).abs() < 1e-12);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn observation_at_i0_uses_first_csv_yield() {
        // 1871-01: S&P 500 annual yield = 0.058559; monthly = (1.058559)^(1/12) - 1.
        let expected = (1.0_f64 + 0.058559_f64).powf(1.0 / 12.0) - 1.0;
        let obs = &V7_OBSERVATIONS[0];
        let a = obs.assets.get(&AssetId::Sp500Us).unwrap();
        assert_eq!(a.dividend_yield, expected);
        assert_eq!(obs.date, YearMonth::new(1871, 1).unwrap());
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn observation_after_yield_csv_gap_falls_back_to_zero_yield() {
        // S&P CSV ends at 2023-06; 2023-09 has no S&P yield row, so
        // dividend_yield = 0.0 and the V7 total flows entirely into
        // price_appreciation.
        let target = YearMonth::new(2023, 9).unwrap();
        let obs = V7_OBSERVATIONS
            .iter()
            .find(|o| o.date == target)
            .expect("2023-09 observation present");
        let a = obs.assets.get(&AssetId::Sp500Us).unwrap();
        assert_eq!(a.dividend_yield, 0.0);
        // 2023-09 V7 stocks total flows to price_appreciation.
        let v7_idx = V7_OBSERVATIONS
            .iter()
            .position(|o| o.date == target)
            .unwrap();
        let expected_pa = v7::SERIES[v7_idx].stocks as f64;
        assert_eq!(a.price_appreciation, expected_pa);
    }

    // ---- V7 derivation parity (ADR 0040 byte-identity gate) -----------
    //
    // The decomposed `V7_OBSERVATIONS` MUST recompose back to the
    // original V7 f32 totals bit-for-bit. These tests live in the loader
    // because `HistoricalReturnQuadruple` is `pub(crate)` post-ADR 0040
    // and the parity check needs to read its fields. Previously hosted
    // at `crates/market/tests/v7_derivation_parity.rs`; moved inward at
    // task `merrillfront-9zk.52` (HRQ retirement).

    #[test]
    fn v7_observations_round_trip_stocks_bit_identical() {
        for (i, obs) in V7_OBSERVATIONS.iter().enumerate() {
            let a = obs
                .assets
                .get(&AssetId::Sp500Us)
                .expect("Sp500Us present in every V7 observation");
            let derived = (a.dividend_yield + a.interest_yield + a.price_appreciation) as f32;
            let expected = v7::SERIES[i].stocks;
            assert_eq!(
                derived.to_bits(),
                expected.to_bits(),
                "stocks mismatch at i={i}: derived={derived} ({:#010x}), v7={expected} ({:#010x})",
                derived.to_bits(),
                expected.to_bits(),
            );
        }
    }

    #[test]
    fn v7_observations_round_trip_bonds_bit_identical() {
        for (i, obs) in V7_OBSERVATIONS.iter().enumerate() {
            let a = obs
                .assets
                .get(&AssetId::Treasury10YrUs)
                .expect("Treasury10YrUs present in every V7 observation");
            let derived = (a.dividend_yield + a.interest_yield + a.price_appreciation) as f32;
            let expected = v7::SERIES[i].bonds;
            assert_eq!(
                derived.to_bits(),
                expected.to_bits(),
                "bonds mismatch at i={i}: derived={derived} ({:#010x}), v7={expected} ({:#010x})",
                derived.to_bits(),
                expected.to_bits(),
            );
        }
    }

    #[test]
    fn v7_observations_date_monotonic() {
        let mut prev = None;
        for obs in V7_OBSERVATIONS.iter() {
            if let Some(p) = prev {
                assert!(obs.date > p, "dates not monotonic: {p:?} -> {:?}", obs.date);
            }
            prev = Some(obs.date);
        }
    }

    #[test]
    fn v7_observations_length_matches_v7_series() {
        assert_eq!(V7_OBSERVATIONS.len(), v7::SERIES.len());
    }

    #[test]
    fn v7_observations_first_and_last_dates() {
        let first = V7_OBSERVATIONS.first().expect("non-empty");
        let last = V7_OBSERVATIONS.last().expect("non-empty");
        assert_eq!(first.date, YearMonth::new(1871, 1).unwrap());
        assert_eq!(last.date, YearMonth::new(2025, 9).unwrap());
    }
}
