//! Real-rate + inflation series aligned to V7's 1871-01 → 2025-09 calendar.
//!
//! Vendored 2026-05-20 by `tools/vendor_rate_inflation/` (one-shot).
//! Source: Shiller `ie_data.xls` (see `data/vendored/shiller_real_rate_inflation_1871_2025.csv`).
//!
//! - `real_rate[i]` = nominal 10-yr Treasury (decimal) − 12-mo trailing CPI change
//! - `inflation[i]` = monthly CPI change as decimal fraction
//!
//! First entry (1871-01): inflation set to 0.0 (no prior month).
//! First 12 entries: 12-mo trailing inflation proxied by 12×monthly. See ADR 0029.
//!
//! As of merrillfront-mf8 the 1857 f32 entries per series live as one-column
//! data files (`data/historical_monthly_returns/v7_{real_rate,inflation}_series.csv`)
//! loaded via `include_str!`, parsed once at first use. Each cell is the
//! shortest round-trippable decimal of the original f32 literal, so
//! `f32::from_str` reconstitutes the exact bits (see `v7.rs` module docs).

use super::v7::parse_f32_cell;
use std::sync::LazyLock;

const REAL_RATE_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/v7_real_rate_series.csv"));
const INFLATION_CSV: &str = include_str!(concat!(env!("OUT_DIR"), "/v7_inflation_series.csv"));

/// Parse a one-column f32 data file (no header) into a `Vec<f32>`, panicking
/// on a malformed cell — these are vendored fixtures, so malformedness is a
/// vendoring bug that must fail loud at first use.
fn parse_series(csv: &str) -> Vec<f32> {
    csv.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(parse_f32_cell)
        .collect()
}

pub static REAL_RATE_SERIES: LazyLock<Vec<f32>> = LazyLock::new(|| parse_series(REAL_RATE_CSV));
pub static INFLATION_SERIES: LazyLock<Vec<f32>> = LazyLock::new(|| parse_series(INFLATION_CSV));
