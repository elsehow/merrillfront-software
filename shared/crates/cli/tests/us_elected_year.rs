use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn request(input: &Value) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_finplan-tax"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.to_string().as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn assess(input: &Value) -> Value {
    assess_in_scope(input, "us_elected_year_before_foreign_credits")
}

fn assess_in_scope(input: &Value, scope: &str) -> Value {
    let output = request(input);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let response: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(response["scope"], scope);
    response["result"].clone()
}

#[test]
fn classified_credit_adjusts_both_the_gain_and_the_worldwide_denominator() {
    let mut input = json!({
        "operation": "us_regular_credit_limit",
        "year": 2026,
        "filing": "single",
        "worldwide_ordinary_cents": 10_000_000,
        "worldwide_preferred_cents": 1_000_000,
        "groups": [{
            "category": "passive",
            "source": "canada",
            "ordinary_cents": 0,
            "preferred_cents": 1_000_000,
            "paid_cents": 150_000
        }]
    });
    let adjusted = assess_in_scope(&input, "us_regular_credit_limit");
    assert_eq!(adjusted["regular_tax_cents"], 1_821_200);
    assert_eq!(adjusted["adjusted_worldwide_cents"], 10_405_405);
    assert_eq!(adjusted["current_year_credit_cents"], 70_955);

    input["elect_out"] = json!(true);
    let whole = assess_in_scope(&input, "us_regular_credit_limit");
    assert_eq!(whole["adjusted_worldwide_cents"], 11_000_000);
    assert_eq!(whole["current_year_credit_cents"], 150_000);

    input["groups"][0]["preferred_cents"] = json!(1_000_001);
    let rejected = request(&input);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("worldwide taxable amount"));
}

#[test]
fn passive_group_reassignment_moves_the_tax_with_its_income() {
    let mut input = json!({
        "operation": "us_regular_credit_limit",
        "year": 2026,
        "filing": "single",
        "worldwide_ordinary_cents": 10_000_000,
        "worldwide_preferred_cents": 0,
        "groups": [
            {"category": "passive", "source": "canada", "ordinary_cents": 100_000,
             "preferred_cents": 0, "paid_cents": 37_000},
            {"category": "passive", "source": "canada", "ordinary_cents": 100_000,
             "preferred_cents": 0, "paid_cents": 0}
        ]
    });
    let at = assess_in_scope(&input, "us_regular_credit_limit");
    assert_eq!(at["adjusted_worldwide_cents"], 10_000_000);
    assert_eq!(at["current_year_credit_cents"], 33_424);
    input["groups"][0]["paid_cents"] = json!(37_001);
    let above = assess_in_scope(&input, "us_regular_credit_limit");
    assert_eq!(above["current_year_credit_cents"], 16_712);
}

#[test]
fn excluded_wages_fill_lower_bands_and_still_count_for_niit() {
    let mut input = json!({
        "operation": "us_elected_year",
        "year": 2026,
        "filing": "single",
        "aged_filers": 0,
        "wages_cents": 15_900_000,
        "foreign_earnings": {
            "qualifying_wages_cents": 15_000_000,
            "qualifying_days": 365
        }
    });
    let regular = assess(&input);
    assert_eq!(regular["excluded_cents"], 13_290_000);
    assert_eq!(regular["adjusted_gross_income_cents"], 2_610_000);
    assert_eq!(regular["taxable_cents"], 1_000_000);
    assert_eq!(regular["regular_cents"], 240_000);

    input["wages_cents"] = json!(21_700_000);
    input["interest_cents"] = json!(1_000_000);
    let niit = assess(&input);
    assert_eq!(niit["adjusted_gross_income_cents"], 9_410_000);
    assert_eq!(niit["niit_cents"], 38_000);

    input["foreign_earnings"]["qualifying_days"] = json!(366);
    let rejected = request(&input);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("at most 365 days"));
}

#[test]
fn itemized_regular_and_minimum_deductions_replace_standard_treatment() {
    let mut input = json!({
        "operation": "us_elected_year",
        "year": 2026,
        "filing": "single",
        "aged_filers": 0,
        "wages_cents": 12_000_000,
        "qualifying_cash_gifts_cents": 100_000
    });
    assert_eq!(assess(&input)["taxable_cents"], 10_290_000);

    input["itemized"] = json!({"regular_cents": 2_000_000, "minimum_cents": 1_500_000});
    let itemized = assess(&input);
    assert_eq!(itemized["taxable_cents"], 10_000_000);
    assert_eq!(itemized["minimum_tax_excess_cents"], 1_490_000);
}
