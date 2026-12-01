//! Invariants on the extracted yield series.
//!
//! Sources: `data/calibration/yields/sp500_dividend_yield.csv` and
//! `data/calibration/yields/treasury_10yr_yield.csv`, both produced by
//! `tools/extract_shiller_yields/` from the vendored Shiller XLS. The
//! CSVs are committed (not regenerated at test time) so these tests
//! catch silent corruption / bad refreshes.

// Historical source integrity is a private-data gate, not a demo dependency.
#![cfg(not(feature = "synthetic-data"))]

use std::path::PathBuf;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("MERRILLFRONT_MARKET_DATA_DIR"))
}

fn yield_csv_path() -> PathBuf {
    workspace_root().join("data/calibration/yields/sp500_dividend_yield.csv")
}

fn treasury_csv_path() -> PathBuf {
    workspace_root().join("data/calibration/yields/treasury_10yr_yield.csv")
}

fn tsx_csv_path() -> PathBuf {
    workspace_root().join("data/calibration/yields/tsx_dividend_yield.csv")
}

#[test]
fn sp500_dividend_yield_csv_exists() {
    let path = yield_csv_path();
    assert!(
        path.exists(),
        "sp500_dividend_yield.csv missing at {}",
        path.display()
    );
}

#[test]
fn sp500_dividend_yield_in_plausible_range() {
    let csv = std::fs::read_to_string(yield_csv_path()).expect("read csv");
    let mut lines = csv.lines();
    let header = lines.next().expect("csv has header");
    assert_eq!(
        header, "date,sp500_dividend_yield_annual",
        "unexpected header"
    );

    let mut row_count = 0usize;
    let mut first_date: Option<String> = None;
    let mut last_date: Option<String> = None;
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let parts: Vec<&str> = line.split(',').collect();
        assert_eq!(parts.len(), 2, "row has wrong column count: {line:?}");

        // Date is YYYY-MM.
        let date = parts[0];
        assert_eq!(date.len(), 7, "date not YYYY-MM: {date:?}");
        let bytes = date.as_bytes();
        assert!(bytes[4] == b'-', "date missing dash: {date:?}");

        let yield_f: f64 = parts[1].parse().expect("yield parses as f64");
        // Historical range: ~1% in 2000-era trough, ~14% in 1932 trough
        // (Shiller's annualized-dividend / price-index ratio). Pad both
        // sides to catch arithmetic errors without false alarms.
        assert!(
            (0.0..0.20).contains(&yield_f),
            "yield {yield_f} on {date} outside [0, 20%]"
        );

        if first_date.is_none() {
            first_date = Some(date.to_string());
        }
        last_date = Some(date.to_string());
        row_count += 1;
    }

    assert!(
        row_count > 1500,
        "expected >1500 monthly rows, got {row_count}"
    );
    // 1871-01 is Shiller's series start; anchor it so a future refresh
    // that accidentally drops early rows is caught.
    assert_eq!(
        first_date.as_deref(),
        Some("1871-01"),
        "series should start at 1871-01"
    );
    // The last date depends on the vendored snapshot; we just require
    // it's strictly later than 1900 (sanity check).
    let last = last_date.expect("at least one row");
    let last_year: i32 = last[..4].parse().unwrap();
    assert!(last_year > 1900, "last year suspiciously old: {last}");
}

#[test]
fn treasury_yield_csv_exists() {
    let path = treasury_csv_path();
    assert!(
        path.exists(),
        "treasury_10yr_yield.csv missing at {}",
        path.display()
    );
}

#[test]
fn treasury_yield_in_plausible_range() {
    let csv = std::fs::read_to_string(treasury_csv_path()).expect("read csv");
    let mut lines = csv.lines();
    let header = lines.next().expect("csv has header");
    assert_eq!(
        header, "date,treasury_10yr_yield_annual",
        "unexpected header"
    );

    let mut row_count = 0usize;
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let parts: Vec<&str> = line.split(',').collect();
        assert_eq!(parts.len(), 2, "row has wrong column count: {line:?}");

        // Date is YYYY-MM.
        let date = parts[0];
        assert_eq!(date.len(), 7, "date not YYYY-MM: {date:?}");
        let bytes = date.as_bytes();
        assert!(bytes[4] == b'-', "date missing dash: {date:?}");

        let yield_f: f64 = parts[1].parse().expect("yield parses as f64");
        // Historical range: ~0.6% in early-2020s low-rate trough, ~15.3%
        // peak in 1981-09. Pad the upper bound generously to 30% so a
        // future refresh that catches a higher peak doesn't false-alarm.
        assert!(
            (0.0..0.30).contains(&yield_f),
            "treasury yield {yield_f} on {date} outside [0, 30%]"
        );
        row_count += 1;
    }

    assert!(
        row_count > 1500,
        "expected >1500 monthly Treasury rows, got {row_count}"
    );
}

#[test]
fn tsx_yield_csv_exists() {
    let path = tsx_csv_path();
    assert!(
        path.exists(),
        "tsx_dividend_yield.csv missing at {}",
        path.display()
    );
}

#[test]
fn tsx_yield_in_plausible_range() {
    let csv = std::fs::read_to_string(tsx_csv_path()).expect("read csv");
    let mut lines = csv.lines();
    let header = lines.next().expect("csv has header");
    assert_eq!(
        header, "date,tsx_dividend_yield_annual",
        "unexpected header"
    );

    let mut row_count = 0usize;
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        let parts: Vec<&str> = line.split(',').collect();
        assert_eq!(parts.len(), 2, "row has wrong column count: {line:?}");

        // Date is YYYY-MM.
        let date = parts[0];
        assert_eq!(date.len(), 7, "date not YYYY-MM: {date:?}");
        let bytes = date.as_bytes();
        assert!(bytes[4] == b'-', "date missing dash: {date:?}");

        let yield_f: f64 = parts[1].parse().expect("yield parses as f64");
        assert!(
            (0.0..0.30).contains(&yield_f),
            "TSX yield {yield_f} on {date} outside [0, 30%]"
        );
        // Flat-approximation invariant: every row must equal 0.030
        // exactly. PROVENANCE.toml documents this as a known-constant
        // approximation; any drift would indicate data corruption.
        assert!(
            (yield_f - 0.030).abs() < 1e-9,
            "TSX flat-approximation row {date} = {yield_f} != 0.030 \
             — PROVENANCE expects constant value"
        );

        row_count += 1;
    }

    assert!(
        row_count > 1500,
        "expected >1500 monthly TSX rows, got {row_count}"
    );
}
