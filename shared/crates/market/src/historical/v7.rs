//! V7 raw monthly non-log returns series — vendored from upstream
//! `bengmathew/tpaw` at SHA `61304acda77f14acf3e7c6c2e0fb80ff6b9eb2d5`
//! (see SYNC.md).
//!
//! **Loader-internal as of ADR 0040.** The canonical public series is
//! [`super::V7_OBSERVATIONS`], which decomposes each row into per-asset
//! yield/price components for the tax projection. This module keeps the
//! upstream byte-identical f32 entries as the source-of-truth defended
//! by the sampler-emission parity tests. New consumers should not depend
//! on these entries directly.
//!
//! Source: `~/Projects/tpaw/src/lib/historical_monthly_returns/data/v7/v7_raw_monthly_non_log_series.rs`
//! Vendored 2026-05-12 by Phase 1d.7 to break our default-build's
//! dependency on the upstream path-dep. As of merrillfront-mf8 the ~17.9k
//! literal rows live as data files (`data/historical_monthly_returns/
//! v7_series.csv` etc.) loaded via `include_str!` — matching the yields
//! precedent in `observations.rs` and the arch-doc rule that calibration
//! belongs in data files. The CSV columns hold each f32's shortest
//! round-trippable decimal (`f32::to_string`), which `f32::from_str`
//! re-parses bit-for-bit; the `stocks,bonds` columns came from upstream's
//! `RawMonthlyNonLogSeriesEntry::new(year, month, stocks, bonds)`
//! (year/month dropped — upstream's `new()` discards them), and the
//! `real_rate,inflation` columns mirror `v7_extension::REAL_RATE_SERIES` /
//! `INFLATION_SERIES` (vendored 2026-05-20 from Shiller `ie_data.xls`;
//! see ADR 0029).
//!
//! Series covers 1871-01 through 2025-09 (1857 entries). Per-entry
//! returns are *monthly non-log* (raw r where new = old * (1 + r)).
//!
//! Redistribution permission for the external historical inputs is not
//! established here. They remain in the private dataset directory; development
//! builds use arithmetic fixtures and never read them.
//!
//! **Integrity check (historical):** prior to the Phase 2 oracle
//! retirement, `vendored_v7_matches_upstream` (in the now-deleted
//! `crates/strategy/tests/cross_check.rs`) asserted bit-for-bit equality
//! vs upstream's `V7_RAW_MONTHLY_NON_LOG_SERIES`. Drift detection now
//! lives in `tools/capture_layer1_fixtures/` (re-run on upstream-SHA
//! bumps) — that binary still depends on upstream and would surface a
//! V7 change at the next fixture refresh.

use super::HistoricalReturnQuadruple;
use std::sync::LazyLock;

/// Starting year of `SERIES[0]`.
pub(crate) const START_YEAR: i32 = 1871;
/// Starting month (1-indexed) of `SERIES[0]`.
pub(crate) const START_MONTH: u32 = 1;

/// Vendored V7 quadruple table as CSV (`stocks,bonds,real_rate,inflation`
/// header + 1857 rows). Each cell is the shortest round-trippable decimal
/// of the original f32 literal.
const SERIES_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/v7_series.csv"));

/// Parse one f32 cell from a vendored data file. Panics on a malformed cell —
/// the CSV is a vendored fixture, so malformedness is a vendoring bug that must
/// fail loud at first use.
pub(super) fn parse_f32_cell(s: &str) -> f32 {
    s.trim()
        .parse::<f32>()
        .unwrap_or_else(|e| panic!("vendored V7 cell not f32: {s:?}: {e}"))
}

/// Monthly non-log historical returns series. Length: 1857 entries
/// (1871-01 through 2025-09). Loader-internal — the canonical public
/// series is [`super::V7_OBSERVATIONS`] (ADR 0040). Parsed once at first
/// use from [`SERIES_CSV`]; the f32 cells re-parse bit-for-bit identically
/// to the pre-mf8 literals (guarded by the sampler-emission parity tests
/// and `tests/v7_table_load_parity.rs`).
pub(crate) static SERIES: LazyLock<Vec<HistoricalReturnQuadruple>> = LazyLock::new(|| {
    let mut rows = Vec::with_capacity(1857);
    for line in SERIES_CSV.lines().skip(1) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut cols = line.split(',');
        let stocks = parse_f32_cell(cols.next().expect("v7 series row missing stocks"));
        let bonds = parse_f32_cell(cols.next().expect("v7 series row missing bonds"));
        let real_rate = parse_f32_cell(cols.next().expect("v7 series row missing real_rate"));
        let inflation = parse_f32_cell(cols.next().expect("v7 series row missing inflation"));
        rows.push(HistoricalReturnQuadruple {
            stocks,
            bonds,
            real_rate,
            inflation,
        });
    }
    rows
});

#[cfg(test)]
mod tests {
    use super::*;
    use crate::historical::v7_extension::{INFLATION_SERIES, REAL_RATE_SERIES};

    #[test]
    fn series_is_1857_quadruples() {
        assert_eq!(SERIES.len(), 1857);
        assert_eq!(REAL_RATE_SERIES.len(), 1857);
        assert_eq!(INFLATION_SERIES.len(), 1857);
    }

    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn first_entry_stocks_bonds_unchanged() {
        // The v1.0.x byte-identity gate against upstream — stocks + bonds
        // f32 literals for 1871-01 must remain bit-exact.
        assert_eq!(SERIES[0].stocks, -0.011_781_082_5);
        assert_eq!(SERIES[0].bonds, -0.025_576_314);
    }

    #[cfg(feature = "synthetic-data")]
    #[test]
    fn invented_observations_have_explicit_arithmetic_anchors() {
        assert_eq!(SERIES[0].stocks, -0.055_f32);
        assert_eq!(SERIES[0].bonds, 0.0065_f32);
        assert_eq!(SERIES[0].real_rate, 0.01_f32);
        assert_eq!(SERIES[0].inflation, 0.001_f32);
        assert!(SERIES.iter().any(|r| r.stocks > 0.0));
        assert!(SERIES.iter().any(|r| r.bonds < 0.0));
    }

    #[test]
    fn first_entry_carries_vendored_rate_inflation() {
        assert_eq!(SERIES[0].real_rate, REAL_RATE_SERIES[0]);
        assert_eq!(SERIES[0].inflation, INFLATION_SERIES[0]);
    }

    #[test]
    fn start_constants_match() {
        assert_eq!(START_YEAR, 1871);
        assert_eq!(START_MONTH, 1);
    }
}
