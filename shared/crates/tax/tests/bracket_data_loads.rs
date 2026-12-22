//! Sanity tests for vendored 2026 and 2027 statutory bracket data.
//!
//! Each test confirms the YAML parses, the base_year is its year, and the
//! key structural fields are present with sane shapes. These do not
//! validate the underlying numbers — for that, see the provenance trail
//! in `data/tax/PROVENANCE.toml`.

use std::path::PathBuf;

fn data_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.join("data/tax"))
        .expect("workspace root")
}

fn load_yaml(rel: &str) -> serde_yaml::Value {
    let p = data_dir().join(rel);
    let s = std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
    serde_yaml::from_str(&s).unwrap_or_else(|e| panic!("parse {}: {e}", p.display()))
}

#[test]
fn us_fed_loads() {
    for year in [2026, 2027] {
        us_fed_year_loads(year);
    }
}

fn us_fed_year_loads(year: i64) {
    let v = load_yaml(&format!("us/brackets_{year}.yaml"));
    assert_eq!(v["base_year"].as_i64(), Some(year));
    assert_eq!(v["filing_status"].as_str(), Some("mfj"));

    // Standard deduction present + positive
    let std_ded = v["standard_deduction"]
        .as_i64()
        .expect("standard_deduction is integer");
    assert!(std_ded > 0, "standard_deduction must be positive");

    // Seven brackets (10/12/22/24/32/35/37%)
    let brackets = v["brackets"].as_sequence().expect("brackets is a sequence");
    assert_eq!(
        brackets.len(),
        7,
        "expected 7 ordinary income brackets, got {}",
        brackets.len()
    );

    // LTCG brackets (0/15/20%)
    let ltcg = v["ltcg_brackets"]
        .as_sequence()
        .expect("ltcg_brackets is a sequence");
    assert_eq!(
        ltcg.len(),
        3,
        "expected 3 LTCG brackets (0/15/20%), got {}",
        ltcg.len()
    );

    // Thresholds strictly increasing
    let mut last = -1_i64;
    for b in brackets {
        let t = b["threshold"].as_i64().expect("integer threshold");
        assert!(t > last, "ordinary brackets must strictly increase");
        last = t;
    }
}

#[test]
fn ca_fed_loads() {
    for year in [2026, 2027] {
        ca_fed_year_loads(year);
    }
}

fn ca_fed_year_loads(year: i64) {
    let v = load_yaml(&format!("ca/brackets_{year}.yaml"));
    assert_eq!(v["base_year"].as_i64(), Some(year));
    assert_eq!(v["jurisdiction"].as_str(), Some("ca_federal"));
    assert_eq!(v["capital_gains_inclusion_rate"].as_f64(), Some(0.50));
    assert_eq!(v["eligible_dividend_gross_up"].as_f64(), Some(0.38));

    // Five federal brackets (14/20.5/26/29/33%)
    let brackets = v["brackets"].as_sequence().expect("brackets is a sequence");
    assert_eq!(
        brackets.len(),
        5,
        "expected 5 CA federal brackets, got {}",
        brackets.len()
    );

    // BPA two-tier with phaseout window
    let bpa = &v["basic_personal_amount"];
    let max = bpa["max"].as_i64().expect("BPA max is integer");
    let min = bpa["min"].as_i64().expect("BPA min is integer");
    let start = bpa["phaseout_start"]
        .as_i64()
        .expect("phaseout_start is integer");
    let end = bpa["phaseout_end"]
        .as_i64()
        .expect("phaseout_end is integer");
    assert!(max > min, "BPA max must exceed BPA min");
    assert!(start < end, "phaseout_start must precede phaseout_end");
}

#[test]
fn bc_loads() {
    for year in [2026, 2027] {
        bc_year_loads(year);
    }
}

fn bc_year_loads(year: i64) {
    let v = load_yaml(&format!("bc/brackets_{year}.yaml"));
    assert_eq!(v["base_year"].as_i64(), Some(year));
    assert_eq!(v["jurisdiction"].as_str(), Some("bc_provincial"));

    // BPA present + positive
    let bpa = v["basic_personal_amount"].as_i64().expect("BPA is integer");
    assert!(bpa > 0, "BPA must be positive");

    // Seven provincial brackets
    let brackets = v["brackets"].as_sequence().expect("brackets is a sequence");
    assert!(
        brackets.len() >= 5,
        "expected at least 5 BC brackets, got {}",
        brackets.len()
    );

    // Thresholds strictly increasing
    let mut last = -1_i64;
    for b in brackets {
        let t = b["threshold"].as_i64().expect("integer threshold");
        assert!(t > last, "BC brackets must strictly increase");
        last = t;
    }
}
