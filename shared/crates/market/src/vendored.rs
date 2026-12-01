//! Shared plumbing for parsing vendored calibration data files.
//!
//! Vendored data files are committed fixtures embedded at compile time via
//! `include_str!` (or the `build.rs` GFD embedding). A parse failure is a
//! vendoring bug, never a runtime condition — so the top-level loaders
//! (`LazyLock` statics / `load_*` entry points) `.expect()` on the parse
//! result and still fail loud at first use. The parse functions themselves
//! return `Result` so they are unit-testable and so every failure carries
//! file + row context in one typed error instead of a scattered `panic!`.

use domain::YearMonth;
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use std::str::FromStr;

/// A malformed row or cell in a vendored calibration data file.
///
/// `file` is the repo-relative path of the vendored file (or a logical name,
/// e.g. a GFD ticker, where one file embeds many series); `message` quotes
/// the offending row/cell.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("vendored data {file}: {message}")]
pub struct VendoredDataError {
    /// Repo-relative path (or logical name) of the vendored file.
    pub file: &'static str,
    /// What went wrong, with the offending row/cell quoted.
    pub message: String,
}

impl VendoredDataError {
    pub(crate) fn new(file: &'static str, message: impl Into<String>) -> Self {
        Self {
            file,
            message: message.into(),
        }
    }
}

/// Parse a `YYYY-MM` date cell into a [`YearMonth`].
pub(crate) fn parse_year_month(
    date_str: &str,
    file: &'static str,
) -> Result<YearMonth, VendoredDataError> {
    let (y, m) = date_str
        .split_once('-')
        .ok_or_else(|| VendoredDataError::new(file, format!("date not YYYY-MM: {date_str:?}")))?;
    let year: i32 = y
        .parse()
        .map_err(|_| VendoredDataError::new(file, format!("year not i32: {y:?}")))?;
    let month: u32 = m
        .parse()
        .map_err(|_| VendoredDataError::new(file, format!("month not u32: {m:?}")))?;
    YearMonth::new(year, month).map_err(|e| {
        VendoredDataError::new(file, format!("invalid YearMonth({year},{month}): {e}"))
    })
}

/// Parse a two-column `date,value` monthly-level CSV (header + `YYYY-MM` rows,
/// exact `Decimal` values — no f64 round-trip, so levels are bit-stable across
/// reloads) into a `YearMonth → level` map. Shared by the FX and CAD-rate
/// level series, which are structurally identical.
pub(crate) fn parse_month_level_csv(
    csv: &str,
    file: &'static str,
) -> Result<BTreeMap<YearMonth, Decimal>, VendoredDataError> {
    let mut map = BTreeMap::new();
    for line in csv.lines().skip(1) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let (date_str, val_str) = line
            .split_once(',')
            .ok_or_else(|| VendoredDataError::new(file, format!("row missing comma: {line:?}")))?;
        let ym = parse_year_month(date_str, file)?;
        let level = Decimal::from_str(val_str)
            .map_err(|_| VendoredDataError::new(file, format!("value not Decimal: {val_str:?}")))?;
        map.insert(ym, level);
    }
    if map.is_empty() {
        return Err(VendoredDataError::new(file, "series unexpectedly empty"));
    }
    Ok(map)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_a_well_formed_level_csv() {
        let csv = "date,level\n1971-01,1.011800\n1971-02,1.020000\n";
        let map = parse_month_level_csv(csv, "test.csv").expect("well-formed");
        assert_eq!(map.len(), 2);
        assert_eq!(
            map[&YearMonth::new(1971, 1).unwrap()],
            Decimal::from_str("1.011800").unwrap()
        );
    }

    #[test]
    fn malformed_rows_yield_contextful_errors() {
        for (csv, needle) in [
            ("h\nno-comma-here", "row missing comma"),
            ("h\n1971,1.0", "date not YYYY-MM"),
            ("h\nabcd-01,1.0", "year not i32"),
            ("h\n1971-xx,1.0", "month not u32"),
            ("h\n1971-13,1.0", "invalid YearMonth"),
            ("h\n1971-01,not-a-number", "value not Decimal"),
            ("h\n", "series unexpectedly empty"),
        ] {
            let err = parse_month_level_csv(csv, "test.csv").expect_err(csv);
            assert!(
                err.to_string().contains(needle),
                "error {err} should mention {needle:?}"
            );
            assert_eq!(err.file, "test.csv");
        }
    }
}
