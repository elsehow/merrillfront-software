//! CAD/USD real exchange-rate series — the SYNTH_CADUSD bootstrap leg's
//! data source (bead idjy → 1th).
//!
//! Parses the vendored `data/calibration/fx/cad_usd_real.csv` (monthly,
//! 1971-01 → 2026-04) into a `YearMonth → level` map at module load via
//! [`LazyLock`]. The level is **USD/CAD** (the value of one U.S. dollar in
//! Canadian dollars; 1.38 = USD 1 → CAD 1.38), CPI-deflated — see
//! `data/calibration/fx/PROVENANCE.toml` [real] for the construction
//! identity and direction note.
//!
//! ## Why a level, not a return
//!
//! Unlike the equity/bond legs (monthly returns) but LIKE the
//! `real_rate`/`inflation` macro legs, FX is carried as a **level**. The
//! consumption seams (spending numéraire + tax) need the realized
//! CAD-per-USD rate at a point in time to convert a CAD liability into the
//! USD ledger, not a month-over-month FX return. The block-bootstrap
//! samples this level by the SAME `hist_idx` as the equity/rate quadruple,
//! so a crash-month index draws BOTH the equity drawdown AND that month's
//! flight-to-USD FX level together — the co-movement is free (ADR 0054 /
//! ADR 0029; the same additive move SYNTH_TIPS made off the real-rate
//! process).
//!
//! ## Calendar join (V7 1871 vs FX 1971)
//!
//! V7's macro calendar runs 1871-01 → 2025-09; this FX series only starts
//! 1971-01 (CAD floats post-1970; PROVENANCE [window_decision]). Months
//! before the FX series begins fall back to the **base level** (1971-01,
//! ≈ 1.0118) — the earliest realized real rate. This is a documented
//! availability-vs-coverage fallback (mirrors the yield-CSV gap fallback in
//! `observations.rs` and ADR 0029's TIPS-coverage call): pre-1971
//! bootstrap months convert CAD↔USD at ≈ parity, which is exactly the
//! real rate at the series' base by construction. No synthetic FX
//! *variance* is injected for those months — they carry a flat level.

use crate::vendored::parse_month_level_csv;
use domain::YearMonth;
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::sync::LazyLock;

const CAD_USD_REAL_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/cad_usd_real.csv"));

/// The base month of the vendored real-rate series (PROVENANCE [real]
/// base_month). The real level equals the nominal level here by
/// construction (`Q_base == S_base`).
pub const FX_BASE_MONTH: (i32, u32) = (1971, 1);

/// Parsed CAD/USD real series: `YearMonth → USD/CAD real level` (exact
/// `Decimal`, full CSV precision retained — see
/// [`crate::vendored::parse_month_level_csv`]). A malformed row is a
/// vendoring bug; the `.expect()` fails loud at module load.
pub static CAD_USD_REAL: LazyLock<BTreeMap<YearMonth, Decimal>> = LazyLock::new(|| {
    parse_month_level_csv(CAD_USD_REAL_CSV, "data/calibration/fx/cad_usd_real.csv")
        .expect("vendored calibration data: CAD/USD real FX series")
});

/// The base-month FX level (1971-01), used as the pre-1971 fallback for
/// V7 calendar months that predate the FX series. Computed once.
pub static FX_BASE_LEVEL: LazyLock<Decimal> = LazyLock::new(|| {
    let base = YearMonth::new(FX_BASE_MONTH.0, FX_BASE_MONTH.1).unwrap();
    *CAD_USD_REAL
        .get(&base)
        .expect("FX series must contain its declared base month 1971-01")
});

/// The realized USD/CAD real level at `ym`, or the base-month fallback for
/// months before the FX series begins (pre-1971; see module docs). Months
/// AFTER the series ends (post-2026-04) also fall back to the latest
/// available level via the same base fallback only if absent — but the V7
/// calendar ends 2025-09, inside the FX coverage, so that case does not
/// arise for the production join.
pub fn level_at(ym: YearMonth) -> Decimal {
    CAD_USD_REAL.get(&ym).copied().unwrap_or(*FX_BASE_LEVEL)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::prelude::ToPrimitive;
    #[cfg(not(feature = "synthetic-data"))]
    use std::str::FromStr;

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn parses_first_and_last_rows() {
        let first = CAD_USD_REAL
            .get(&YearMonth::new(1971, 1).unwrap())
            .copied()
            .expect("1971-01 present");
        assert_eq!(first, Decimal::from_str("1.011800").unwrap());
        let last = CAD_USD_REAL
            .get(&YearMonth::new(2026, 4).unwrap())
            .copied()
            .expect("2026-04 present");
        assert_eq!(last, Decimal::from_str("1.359599").unwrap());
    }

    #[test]
    fn series_is_contiguous_monthly_1971_2026() {
        // PROVENANCE row_count = 664 contiguous months 1971-01..2026-04.
        assert_eq!(CAD_USD_REAL.len(), 664, "expected 664 monthly rows");
        let mut year = 1971;
        let mut month = 1u32;
        let mut count = 0;
        loop {
            let ym = YearMonth::new(year, month).unwrap();
            assert!(
                CAD_USD_REAL.contains_key(&ym),
                "missing FX month {ym:?} — series not contiguous"
            );
            count += 1;
            if year == 2026 && month == 4 {
                break;
            }
            if month == 12 {
                month = 1;
                year += 1;
            } else {
                month += 1;
            }
        }
        assert_eq!(count, 664);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn base_level_is_1971_01() {
        assert_eq!(*FX_BASE_LEVEL, Decimal::from_str("1.011800").unwrap());
    }

    #[test]
    fn level_at_falls_back_to_base_pre_1971() {
        // V7 calendar reaches back to 1871; FX only to 1971. A pre-series
        // month returns the base level (≈ parity), not a panic / zero.
        let pre = level_at(YearMonth::new(1871, 1).unwrap());
        assert_eq!(pre, *FX_BASE_LEVEL);
        let pre2 = level_at(YearMonth::new(1970, 12).unwrap());
        assert_eq!(pre2, *FX_BASE_LEVEL);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn level_at_reads_realized_in_coverage() {
        // 2020-03 COVID flight-to-USD: real USD/CAD spiked to ~1.445.
        let covid = level_at(YearMonth::new(2020, 3).unwrap());
        assert_eq!(covid, Decimal::from_str("1.445211").unwrap());
    }

    /// Calibration: the vendored series' annualized monthly-log-return
    /// volatility reproduces PROVENANCE [validation].vol_measured_real_monthly
    /// = 0.0517 (×√12). This guards the SERIES we bootstrap against a
    /// botched re-vendor; it is NOT a tuned target (PROVENANCE: "No tuning
    /// was applied to hit 7.4% — these are measured").
    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn realized_volatility_matches_provenance() {
        let levels: Vec<f64> = CAD_USD_REAL.values().map(|d| d.to_f64().unwrap()).collect();
        let log_rets: Vec<f64> = levels.windows(2).map(|w| (w[1] / w[0]).ln()).collect();
        let n = log_rets.len() as f64;
        let mean = log_rets.iter().sum::<f64>() / n;
        let var = log_rets.iter().map(|r| (r - mean).powi(2)).sum::<f64>() / (n - 1.0);
        let annualized_vol = var.sqrt() * (12.0_f64).sqrt();
        // PROVENANCE records 0.0517 (5.17%). Allow a small tolerance for
        // the f64 vs whatever the provenance pipeline used.
        assert!(
            (annualized_vol - 0.0517).abs() < 0.003,
            "annualized real-FX vol {annualized_vol} should be ≈ 0.0517 (PROVENANCE)"
        );
    }

    /// Calibration: AR(1) ρ on the log real level reproduces PROVENANCE
    /// [validation].ppp_half_life_ar1_rho_monthly = 0.99283 (the high
    /// persistence / slow PPP reversion of the CAD/USD pair). Guards the
    /// series' autocorrelation structure (the slow-reversion tail that is
    /// the genuine FX risk per the research memo).
    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn ar1_persistence_matches_provenance() {
        let logs: Vec<f64> = CAD_USD_REAL
            .values()
            .map(|d| d.to_f64().unwrap().ln())
            .collect();
        let n = logs.len();
        let x = &logs[..n - 1];
        let y = &logs[1..];
        let mx = x.iter().sum::<f64>() / x.len() as f64;
        let my = y.iter().sum::<f64>() / y.len() as f64;
        let cov: f64 = x
            .iter()
            .zip(y)
            .map(|(a, b)| (a - mx) * (b - my))
            .sum::<f64>();
        let var_x: f64 = x.iter().map(|a| (a - mx).powi(2)).sum::<f64>();
        let rho = cov / var_x;
        assert!(
            (rho - 0.99283).abs() < 0.01,
            "AR(1) ρ {rho} should be ≈ 0.99283 (PROVENANCE — high CAD/USD persistence)"
        );
    }

    #[test]
    fn all_levels_finite_and_in_sane_band() {
        // Floating CAD/USD has lived in ~[0.9, 1.6] over 1971-2026. A value
        // outside [0.5, 2.5] is a vendoring corruption (misplaced decimal),
        // mirroring the V7 finiteness guard.
        for (ym, lvl) in CAD_USD_REAL.iter() {
            let v = lvl.to_f64().unwrap();
            assert!(
                v.is_finite() && (0.5..=2.5).contains(&v),
                "FX level at {ym:?} = {v} outside sane band [0.5, 2.5]"
            );
        }
    }
}
