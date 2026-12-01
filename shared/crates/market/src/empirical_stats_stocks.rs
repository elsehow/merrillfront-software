//! V7 empirical stats by block size for the S&P 500 monthly return series.
//!
//! Vendored verbatim from upstream tpaw:
//!   historical_monthly_returns/data/v7/v7_empirical_stats_by_block_size_stocks.rs
//!
//! 1441 entries; index n = block size n statistics. Index 0 is a sentinel.
//! Unused by v1.0.2's `RegressionPrediction_20YearTIPSYield` path
//! (block_size = None branch); vendored to keep future sensitivity work cheap.
//!
//! As of merrillfront-mf8 the entries load from
//! `data/historical_monthly_returns/v7_empirical_stats_stocks.csv` (see
//! `crate::empirical_stats_loader` for the parser + round-trip rationale).

use crate::calibration::types::EmpiricalStatsByBlockSize;
use crate::empirical_stats_loader::parse_empirical_stats;
use std::sync::LazyLock;

const EMPIRICAL_STATS_STOCKS_CSV: &str =
    include_str!(concat!(env!("OUT_DIR"), "/v7_empirical_stats_stocks.csv"));

pub static V7_EMPIRICAL_STATS_BY_BLOCK_SIZE_STOCKS: LazyLock<EmpiricalStatsByBlockSize> =
    LazyLock::new(|| {
        parse_empirical_stats(
            EMPIRICAL_STATS_STOCKS_CSV,
            "data/historical_monthly_returns/v7_empirical_stats_stocks.csv",
        )
        .expect("vendored calibration data: v7 empirical stats (stocks)")
    });
