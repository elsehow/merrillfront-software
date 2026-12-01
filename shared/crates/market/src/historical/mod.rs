//! Historical market data — types + bundled series.
//!
//! Owns the vocabulary for the V7 vendored monthly series and the
//! decomposed [`V7_OBSERVATIONS`] loader (the canonical public series
//! per ADR 0040). The `v7` submodule is `pub mod`-gated rather than
//! re-exported to keep "which series am I using" explicit at the call
//! site; downstream consumers should reach for `V7_OBSERVATIONS`, not
//! the raw V7 literals.

/// A paired (stocks, bonds, real_rate, inflation) historical observation
/// for one month. **Loader-internal**: the public series is
/// [`V7_OBSERVATIONS`] (ADR 0040). This struct backs the
/// upstream-vendored byte-identical `v7::SERIES` literals; no public
/// re-export at the `market::` crate root.
///
/// Returns/rates are non-log (i.e., raw r where new = old * (1 + r));
/// monthly. f32 throughout to match upstream's bundled-data precision —
/// the byte-identity gate at the sampler-emission layer preserves these
/// bits across the `Decimal::from_f32_retain` boundary.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct HistoricalReturnQuadruple {
    pub(crate) stocks: f32,
    pub(crate) bonds: f32,
    pub(crate) real_rate: f32,
    pub(crate) inflation: f32,
}

pub mod bond_ladder;
pub mod cad_long_rate;
pub mod cad_short_rate;
pub mod fund_comparison;
pub mod fund_history;
pub mod fx;
pub mod global_panel;
pub mod housing_panel;
pub mod observations;
pub mod v7;
pub mod v7_extension;

pub use observations::V7_OBSERVATIONS;

#[cfg(test)]
mod finiteness_tests {
    //! Guard the vendored historical/empirical tables against a stray NaN/Inf
    //! creeping in via a botched re-vendoring (sed transform, manual edit). A
    //! single non-finite literal here would propagate into samplers and the
    //! calibration processor and silently poison every Monte-Carlo path. These
    //! scans are cheap (a few thousand f32/f64 literals) and run on the default
    //! feature set.

    use super::v7;
    use super::v7_extension::{INFLATION_SERIES, REAL_RATE_SERIES};
    use crate::annualized_stats::{
        V7_ANNUALIZED_AND_LOG_STATS_BONDS, V7_ANNUALIZED_AND_LOG_STATS_STOCKS,
    };
    use crate::empirical_stats_bonds::V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_BONDS;
    use crate::empirical_stats_stocks::V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS;

    /// Plausible bound on a monthly non-log return / rate. Real V7 entries sit
    /// well inside ±0.5 (the worst months are ~−30%); a value past ±5 is a
    /// vendoring corruption (e.g. a misplaced decimal), not a market month.
    const MONTHLY_MAGNITUDE_SANITY: f32 = 5.0;

    #[test]
    fn v7_series_is_finite_and_in_sane_range() {
        assert!(!v7::SERIES.is_empty(), "V7 SERIES unexpectedly empty");
        for (i, q) in v7::SERIES.iter().enumerate() {
            for (name, x) in [
                ("stocks", q.stocks),
                ("bonds", q.bonds),
                ("real_rate", q.real_rate),
                ("inflation", q.inflation),
            ] {
                assert!(x.is_finite(), "V7 SERIES[{i}].{name} = {x} is not finite");
                assert!(
                    x.abs() < MONTHLY_MAGNITUDE_SANITY,
                    "V7 SERIES[{i}].{name} = {x} exceeds the monthly sanity bound \
                     ±{MONTHLY_MAGNITUDE_SANITY}; likely a vendoring corruption"
                );
            }
        }
    }

    #[test]
    fn v7_extension_series_are_finite_and_in_sane_range() {
        // `&` borrows the LazyLock static (mf8: now loaded from CSV, not `Copy`).
        for (label, series) in [
            ("REAL_RATE_SERIES", &REAL_RATE_SERIES),
            ("INFLATION_SERIES", &INFLATION_SERIES),
        ] {
            assert!(!series.is_empty(), "{label} unexpectedly empty");
            for (i, &x) in series.iter().enumerate() {
                assert!(x.is_finite(), "{label}[{i}] = {x} is not finite");
                assert!(
                    x.abs() < MONTHLY_MAGNITUDE_SANITY,
                    "{label}[{i}] = {x} exceeds the monthly sanity bound \
                     ±{MONTHLY_MAGNITUDE_SANITY}"
                );
            }
        }
    }

    #[test]
    fn empirical_stats_tables_are_finite() {
        // Index 0 is the sentinel (block size 0 undefined); a 0.0 mean/variance
        // there is expected. Real entries must be finite and non-negative
        // (means/variances of returns).
        for (label, table) in [
            (
                "V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS",
                &V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS,
            ),
            (
                "V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_BONDS",
                &V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_BONDS,
            ),
        ] {
            for (i, s) in table.iter().enumerate() {
                assert!(
                    s.annual_non_log_returns_mean.is_finite(),
                    "{label}[{i}].annual_non_log_returns_mean not finite"
                );
                assert!(
                    s.annual_log_returns_variance.is_finite()
                        && s.annual_log_returns_variance >= 0.0,
                    "{label}[{i}].annual_log_returns_variance = {} not finite/non-negative",
                    s.annual_log_returns_variance
                );
            }
        }
    }

    #[test]
    fn annualized_stats_scalars_are_finite() {
        for (label, s) in [
            ("STOCKS", V7_ANNUALIZED_AND_LOG_STATS_STOCKS),
            ("BONDS", V7_ANNUALIZED_AND_LOG_STATS_BONDS),
        ] {
            assert!(
                s.annualized_non_log_mean.is_finite(),
                "{label}.annualized_non_log_mean not finite"
            );
            assert!(
                s.annualized_log_variance.is_finite() && s.annualized_log_variance > 0.0,
                "{label}.annualized_log_variance = {} not positive-finite",
                s.annualized_log_variance
            );
            assert!(
                s.log_monthly_mean.is_finite(),
                "{label}.log_monthly_mean not finite"
            );
        }
    }

    /// merrillfront-mf8 byte-identity guard for the CSV-loaded migration.
    ///
    /// The ~17.9k f32 tables (`v7::SERIES`, `v7_extension::{REAL_RATE,
    /// INFLATION}_SERIES`, the two empirical-stats tables) moved out of Rust
    /// `const`/literal arrays into CSV data files loaded via `include_str!`.
    /// The migration must be value-preserving to the bit. This compares every
    /// loaded f32's `to_bits()` against an independent snapshot of the original
    /// pre-mf8 literals' bits (`tests/fixtures/v7_table_bits_snapshot.txt`,
    /// one hex `u32` per line, `# <section>` delimiters), generated once from
    /// the literals before they were deleted.
    #[cfg(not(feature = "synthetic-data"))]
    #[test]
    fn loaded_tables_byte_identical_to_literals() {
        const SNAPSHOT: &str = include_str!(concat!(
            env!("MERRILLFRONT_MARKET_DATA_DIR"),
            "/crates/market/tests/fixtures/v7_table_bits_snapshot.txt"
        ));

        // Section name -> the ordered loaded bit-patterns for that table.
        let series_bits: Vec<u32> = v7::SERIES
            .iter()
            .flat_map(|q| {
                [
                    q.stocks.to_bits(),
                    q.bonds.to_bits(),
                    q.real_rate.to_bits(),
                    q.inflation.to_bits(),
                ]
            })
            .collect();
        let real_rate_bits: Vec<u32> = REAL_RATE_SERIES.iter().map(|x| x.to_bits()).collect();
        let inflation_bits: Vec<u32> = INFLATION_SERIES.iter().map(|x| x.to_bits()).collect();
        let stats_bits = |table: &crate::calibration::types::EmpiricalStatsByBlockSize| {
            table
                .iter()
                .flat_map(|s| {
                    [
                        s.annual_non_log_returns_mean.to_bits(),
                        s.annual_log_returns_variance.to_bits(),
                    ]
                })
                .collect::<Vec<u32>>()
        };
        let stocks_bits = stats_bits(&V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS);
        let bonds_bits = stats_bits(&V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_BONDS);

        let expected_for = |name: &str| -> &[u32] {
            match name {
                "series" => series_bits.as_slice(),
                "real_rate_series" => real_rate_bits.as_slice(),
                "inflation_series" => inflation_bits.as_slice(),
                "empirical_stats_stocks" => stocks_bits.as_slice(),
                "empirical_stats_bonds" => bonds_bits.as_slice(),
                other => panic!("unknown snapshot section {other:?}"),
            }
        };

        let mut section: Option<String> = None;
        let mut idx = 0usize;
        let mut seen: Vec<String> = Vec::new();
        for line in SNAPSHOT.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            if let Some(name) = line.strip_prefix("# ") {
                let name = name.trim().to_string();
                // Each prior section must have been fully consumed.
                if let Some(prev) = &section {
                    assert_eq!(
                        idx,
                        expected_for(prev).len(),
                        "snapshot section {prev:?} length mismatch vs loaded table"
                    );
                }
                assert!(!seen.contains(&name), "duplicate section {name:?}");
                seen.push(name.clone());
                section = Some(name);
                idx = 0;
                continue;
            }
            let name = section
                .as_deref()
                .expect("snapshot value before any section header");
            let expected: u32 = u32::from_str_radix(line, 16).expect("snapshot line not hex u32");
            let loaded = expected_for(name);
            assert!(
                idx < loaded.len(),
                "snapshot section {name:?} has more entries than the loaded table"
            );
            assert_eq!(
                loaded[idx], expected,
                "{name}[{idx}] loaded bits {:#010x} != snapshot {:#010x}",
                loaded[idx], expected
            );
            idx += 1;
        }
        // Final section fully consumed, and all five sections present.
        if let Some(prev) = &section {
            assert_eq!(
                idx,
                expected_for(prev).len(),
                "snapshot section {prev:?} length mismatch vs loaded table"
            );
        }
        assert_eq!(seen.len(), 5, "expected 5 snapshot sections, saw {seen:?}");
    }
}
