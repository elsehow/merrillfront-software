//! V7 empirical stats by block size for the long-term bond monthly return series.
//!
//! Vendored verbatim from upstream tpaw:
//!   historical_monthly_returns/data/v7/v7_empirical_stats_by_block_size_bonds.rs
//!
//! 1441 entries; index n = block size n statistics. Index 0 is a sentinel.
//! Unused by v1.0.2's `RegressionPrediction_20YearTIPSYield` path
//! (block_size = None branch); vendored to keep future sensitivity work cheap.
//!
//! As of merrillfront-mf8 the entries load from
//! `data/historical_monthly_returns/v7_empirical_stats_bonds.csv` (see
//! `crate::empirical_stats_loader` for the parser + round-trip rationale).

use crate::calibration::types::EmpiricalStatsByBlockSize;
use crate::empirical_stats_loader::parse_empirical_stats;
use std::sync::LazyLock;

const EMPIRICAL_STATS_BONDS_CSV: &str =
    include_str!(concat!(env!("OUT_DIR"), "/v7_empirical_stats_bonds.csv"));

pub static V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_BONDS: LazyLock<EmpiricalStatsByBlockSize> =
    LazyLock::new(|| {
        parse_empirical_stats(
            EMPIRICAL_STATS_BONDS_CSV,
            "data/historical_monthly_returns/v7_empirical_stats_bonds.csv",
        )
        .expect("vendored calibration data: v7 empirical stats (bonds)")
    });
