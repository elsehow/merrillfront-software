//! Canadian REAL long-rate series — the `CAD_LONG_RATE` bootstrap leg's
//! data source (bead eopk).
//!
//! Parses the vendored `data/calibration/yields/cad_long_rate_real.csv`
//! (monthly, 1976-01 → 2025-09) into a `YearMonth → real annualized rate`
//! map at module load via [`LazyLock`]. The value is the realized nominal
//! long-term (over 10 years) Government of Canada benchmark bond yield,
//! CPI-deflated by realized 12-month trailing Canadian inflation — see
//! `data/calibration/yields/cad_long_rate_PROVENANCE.toml` [real] for the
//! construction identity (it transposes `v7_extension.rs`'s `real_rate`
//! recipe to the Canadian long bond).
//!
//! ## Why a level, not a return
//!
//! Like the `real_rate`/`inflation` macro legs and the sibling CAD short
//! rate (and unlike the equity/bond return legs), the CAD long rate is
//! carried as a rate-like **level** (an annualized real rate). Downstream
//! consumers — CAD-denominated long-horizon discounting (e.g. CAD SPIA /
//! long-bond pricing follow-ons) — need the realized real rate at a point
//! in time, not a month-over-month change. The block-bootstrap samples this
//! level by the SAME `hist_idx` as the equity/rate quadruple, so it co-moves
//! with equity / FX / `real_rate` for free (ADR 0029 / the same additive
//! move SYNTH_TIPS + SYNTH_CADUSD + CAD_SHORT_RATE made).
//!
//! ## Calendar join (V7 1871 vs CAD long rate 1976)
//!
//! V7's macro calendar runs 1871-01 → 2025-09; this series only starts
//! 1976-01 (first month the StatCan benchmark long-bond series v122544
//! publishes a non-null value; see PROVENANCE [window_decision]). Months
//! before the series begins fall back to the **base level** (1976-01,
//! -0.002526 = -0.25% real) — the earliest realized real rate. This is a
//! documented availability-vs-coverage fallback (mirrors the FX leg's
//! pre-1971 fallback in `fx.rs`, the CAD short rate's pre-1962 fallback in
//! `cad_short_rate.rs`, and the yield-CSV gap fallback in `observations.rs`,
//! ADR 0029 / ADR 0054): pre-1976 bootstrap months carry a flat base level;
//! no synthetic rate *variance* is injected for those months.

use crate::vendored::parse_month_level_csv;
use domain::YearMonth;
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::sync::LazyLock;

const CAD_LONG_RATE_REAL_CSV: &str =
    include_str!(concat!(env!("OUT_DIR"), "/cad_long_rate_real.csv"));

/// The base month of the vendored CAD real long-rate series (PROVENANCE
/// [real] base_month). Pre-1976 V7 months fall back to this month's level.
pub const CAD_LONG_RATE_BASE_MONTH: (i32, u32) = (1976, 1);

/// Parsed CAD real long-rate series: `YearMonth → real annualized rate`
/// (exact `Decimal`, full CSV precision retained — see
/// [`crate::vendored::parse_month_level_csv`]). A malformed row is a
/// vendoring bug; the `.expect()` fails loud at module load.
pub static CAD_LONG_RATE_REAL: LazyLock<BTreeMap<YearMonth, Decimal>> = LazyLock::new(|| {
    parse_month_level_csv(
        CAD_LONG_RATE_REAL_CSV,
        "data/calibration/yields/cad_long_rate_real.csv",
    )
    .expect("vendored calibration data: CAD real long-rate series")
});

/// The base-month real rate (1976-01), used as the pre-1976 fallback for
/// V7 calendar months that predate the series. Computed once.
pub static CAD_LONG_RATE_BASE_LEVEL: LazyLock<Decimal> = LazyLock::new(|| {
    let base = YearMonth::new(CAD_LONG_RATE_BASE_MONTH.0, CAD_LONG_RATE_BASE_MONTH.1).unwrap();
    *CAD_LONG_RATE_REAL
        .get(&base)
        .expect("CAD long-rate series must contain its declared base month 1976-01")
});

/// The realized real CAD long rate at `ym`, or the base-month fallback for
/// months before the series begins (pre-1976; see module docs). The V7
/// calendar ends 2025-09, inside coverage, so the post-series case does not
/// arise for the production join.
pub fn level_at(ym: YearMonth) -> Decimal {
    CAD_LONG_RATE_REAL
        .get(&ym)
        .copied()
        .unwrap_or(*CAD_LONG_RATE_BASE_LEVEL)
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
        let first = CAD_LONG_RATE_REAL
            .get(&YearMonth::new(1976, 1).unwrap())
            .copied()
            .expect("1976-01 present");
        assert_eq!(first, Decimal::from_str("-0.002526").unwrap());
        let last = CAD_LONG_RATE_REAL
            .get(&YearMonth::new(2025, 9).unwrap())
            .copied()
            .expect("2025-09 present");
        assert_eq!(last, Decimal::from_str("0.013112").unwrap());
    }

    #[test]
    fn series_is_contiguous_monthly_1976_2025() {
        // PROVENANCE row_count = 597 contiguous months 1976-01..2025-09.
        assert_eq!(CAD_LONG_RATE_REAL.len(), 597, "expected 597 monthly rows");
        let mut year = 1976;
        let mut month = 1u32;
        let mut count = 0;
        loop {
            let ym = YearMonth::new(year, month).unwrap();
            assert!(
                CAD_LONG_RATE_REAL.contains_key(&ym),
                "missing CAD long-rate month {ym:?} — series not contiguous"
            );
            count += 1;
            if year == 2025 && month == 9 {
                break;
            }
            if month == 12 {
                month = 1;
                year += 1;
            } else {
                month += 1;
            }
        }
        assert_eq!(count, 597);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn base_level_is_1976_01() {
        assert_eq!(
            *CAD_LONG_RATE_BASE_LEVEL,
            Decimal::from_str("-0.002526").unwrap()
        );
    }

    #[test]
    fn level_at_falls_back_to_base_pre_1976() {
        // V7 calendar reaches back to 1871; this series only to 1976. A
        // pre-series month returns the base level, not a panic / zero.
        let pre = level_at(YearMonth::new(1871, 1).unwrap());
        assert_eq!(pre, *CAD_LONG_RATE_BASE_LEVEL);
        let pre2 = level_at(YearMonth::new(1975, 12).unwrap());
        assert_eq!(pre2, *CAD_LONG_RATE_BASE_LEVEL);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn level_at_reads_realized_in_coverage() {
        // 1984-06 is the series high-water real long rate (PROVENANCE
        // [validation].max_real_annualized): the early-1980s real-yield peak
        // as nominal long yields stayed high while inflation receded.
        let peak = level_at(YearMonth::new(1984, 6).unwrap());
        assert_eq!(peak, Decimal::from_str("0.097471").unwrap());
    }

    #[test]
    fn all_rates_finite_and_in_sane_band() {
        // A real long rate has lived in ~[-5.0%, +9.7%] over 1976-2025
        // (briefly negative in the 2021-2022 inflation spike, sharply positive
        // in the early-1980s real-yield peak). A value outside [-0.20, 0.20]
        // is a vendoring corruption (misplaced decimal), mirroring the FX band
        // guard, the CAD short-rate band guard, and the V7 finiteness guard.
        for (ym, r) in CAD_LONG_RATE_REAL.iter() {
            let v = r.to_f64().unwrap();
            assert!(
                v.is_finite() && (-0.20..=0.20).contains(&v),
                "CAD long rate at {ym:?} = {v} outside sane band [-0.20, 0.20]"
            );
        }
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn full_window_mean_in_plausible_band() {
        // PROVENANCE [validation].mean_real_annualized ~= 0.0297 (~3.0% real
        // p.a.). Guards the SERIES against a botched re-vendor; not a tuned
        // target.
        let n = Decimal::from(CAD_LONG_RATE_REAL.len() as i64);
        let sum: Decimal = CAD_LONG_RATE_REAL.values().copied().sum();
        let mean = (sum / n).to_f64().unwrap();
        assert!(
            (mean - 0.0297).abs() < 0.002,
            "full-window mean real CAD long rate {mean} should be ≈ 0.0297 (PROVENANCE)"
        );
    }
}
