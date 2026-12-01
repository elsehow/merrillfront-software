#![cfg(all(feature = "refresh-bin", not(feature = "synthetic-data")))]

use market::calibration::shiller::process_shiller_real_earnings;
use serde::Deserialize;

const FIXTURE_XLS: &[u8] = include_bytes!(concat!(
    env!("MERRILLFRONT_MARKET_DATA_DIR"),
    "/data/fixtures/shiller/ie_data-2024-12-30.xls"
));

const EXPECTED_TOML: &str = include_str!(concat!(
    env!("MERRILLFRONT_MARKET_DATA_DIR"),
    "/data/fixtures/shiller/expected.toml"
));

#[derive(Deserialize)]
struct Expected {
    value_usd: f64,
    window_start: String,
    window_end: String,
    xls_sha256: String,
}

#[test]
fn shiller_parser_matches_expected() {
    let expected: Expected = toml::from_str(EXPECTED_TOML).expect("expected.toml parses");
    let result = process_shiller_real_earnings(FIXTURE_XLS).expect("parse");

    assert!(
        (result.value_usd - expected.value_usd).abs() < 1e-9,
        "value_usd mismatch: parsed={}, expected={}",
        result.value_usd,
        expected.value_usd
    );
    assert_eq!(result.window_start.as_string(), expected.window_start);
    assert_eq!(result.window_end.as_string(), expected.window_end);
    assert_eq!(result.xls_sha256_hex, expected.xls_sha256);
}
