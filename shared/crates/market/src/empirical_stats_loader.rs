//! Shared loader for the vendored V7 per-block-size empirical-stats tables.
//!
//! As of merrillfront-mf8 the 1441 `EmpiricalStats32` entries per asset live
//! as two-column data files (`data/historical_monthly_returns/
//! v7_empirical_stats_{stocks,bonds}.csv`, header `mean,variance`) loaded via
//! `include_str!`, replacing the prior `[EmpiricalStats32::new(...); 1441]`
//! literal arrays. Each cell is the shortest round-trippable decimal of the
//! original f32 literal, so `f32::from_str` reconstitutes the exact bits
//! (see `historical/v7.rs` module docs for the round-trip rationale).
//!
//! Index `n` = block size `n` statistics; index 0 is a sentinel (block size 0
//! is undefined). Unused by v1.0.2's `RegressionPrediction_20YearTIPSYield`
//! path (`block_size = None` branch); vendored to keep future sensitivity work
//! cheap.
//!
//! These tables are upstream-vendored constants; see
//! `tools/drift_check_calibration/check.sh` for upstream-diff detection.

use crate::calibration::types::{EmpiricalStats32, EmpiricalStatsByBlockSize};
use crate::vendored::VendoredDataError;

/// Parse a `mean,variance` empirical-stats CSV (header + 1441 rows) into the
/// fixed-size [`EmpiricalStatsByBlockSize`] array. Errors on a malformed cell
/// or a row-count mismatch — these are vendored fixtures, so any deviation is
/// a vendoring bug; the `LazyLock` callers `.expect()` so it still fails loud
/// at first use.
pub(crate) fn parse_empirical_stats(
    csv: &str,
    file: &'static str,
) -> Result<EmpiricalStatsByBlockSize, VendoredDataError> {
    let mut rows: Vec<EmpiricalStats32> = Vec::new();
    for line in csv.lines().skip(1).map(str::trim).filter(|l| !l.is_empty()) {
        let (mean, var) = line.split_once(',').ok_or_else(|| {
            VendoredDataError::new(file, format!("empirical-stats row missing comma: {line:?}"))
        })?;
        rows.push(EmpiricalStats32::new(
            parse_f32_cell(mean, file)?,
            parse_f32_cell(var, file)?,
        ));
    }
    rows.try_into().map_err(|v: Vec<_>| {
        VendoredDataError::new(
            file,
            format!("empirical-stats table expected 1441 rows, got {}", v.len()),
        )
    })
}

/// Parse one f32 cell from a vendored data file.
fn parse_f32_cell(s: &str, file: &'static str) -> Result<f32, VendoredDataError> {
    s.trim().parse::<f32>().map_err(|e| {
        VendoredDataError::new(file, format!("empirical-stats cell not f32: {s:?}: {e}"))
    })
}
