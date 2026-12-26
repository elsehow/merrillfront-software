//! Requests the engine refuses, and what it says of each.

use serde_json::{Value, json};
use tax::engine::trial::{Trial, assess};

fn trial(value: Value) -> serde_json::Result<Trial> {
    serde_json::from_value(value)
}

fn refusal(value: Value) -> String {
    assess(&trial(value).unwrap()).unwrap_err().to_string()
}

fn single(wages: &str) -> Value {
    json!({
        "year": 2026, "usd_per_cad": "0.73", "joint": false,
        "people": [{"born": "1980-06-15", "us": [["EmploymentSalary", wages]]}],
    })
}

#[test]
fn unknown_field_is_refused() {
    let mut value = single("1000");
    value["surprise"] = json!(1);
    assert!(trial(value).is_err());
    let mut value = single("1000");
    value["people"][0]["surprise"] = json!(1);
    assert!(trial(value).is_err());
}

#[test]
fn non_positive_rate_is_refused() {
    for rate in ["0", "-0.73"] {
        let mut value = single("1000");
        value["usd_per_cad"] = json!(rate);
        assert_eq!(refusal(value), "a trial's exchange rate must be positive");
    }
}

#[test]
fn joint_needs_two_people() {
    let mut value = single("1000");
    value["joint"] = json!(true);
    assert_eq!(
        refusal(value),
        "a joint return needs the spouse's date of birth"
    );
}

#[test]
fn a_trial_names_one_or_two_people() {
    let mut value = single("1000");
    value["people"] = json!([]);
    assert_eq!(
        refusal(value.clone()),
        "a trial names no person and date of birth; the engine reads each person's age"
    );
    value["people"] = json!([
        {"born": "1980-06-15"}, {"born": "1980-06-15"}, {"born": "1980-06-15"}
    ]);
    assert_eq!(
        refusal(value),
        "a trial has one or two people, the first two married if the return is joint"
    );
}

#[test]
fn negative_losses_and_dividends_are_refused() {
    let message = "a trial's carried losses and dividends cannot be negative";
    for (path, value) in [
        ("us_losses", json!(["-1", "0"])),
        ("us_losses", json!(["0", "-1"])),
    ] {
        let mut request = single("1000");
        request[path] = value;
        assert_eq!(refusal(request), message);
    }
    let mut request = single("1000");
    request["people"][0]["canada_losses"] = json!("-1");
    assert_eq!(refusal(request), message);
    // A qualified amount above the dividends leaves the ordinary part
    // negative: the Python splits it, the program refuses it.
    for facet in ["OrdinaryDividendUS", "QualifiedDividendUS"] {
        for side in ["us", "canada"] {
            let mut request = single("1000");
            request["people"][0][side] = json!([[facet, "-1"]]);
            assert_eq!(refusal(request), message);
        }
    }
}

#[test]
fn a_year_not_enacted_is_refused() {
    for year in [-1, 2024, 2028] {
        let mut request = single("50000");
        request["year"] = json!(year);
        assert_eq!(
            refusal(request),
            format!(
                "{year} cannot be assessed: it has no rate tables (the years with tables are 2025 to 2027)"
            )
        );
    }
}
