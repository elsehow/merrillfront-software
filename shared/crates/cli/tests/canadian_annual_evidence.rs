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
    let output = request(input);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let response: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(response["scope"], input["operation"]);
    response["result"].clone()
}

#[test]
fn estate_tax_reads_only_its_period_and_its_established_regime() {
    let mut input = json!({
        "operation": "canada_estate_year",
        "first": "2026-03-01",
        "last": "2026-12-31",
        "rate": "graduated",
        "retained_ordinary_receipts": [
            {"kind": "interest", "date": "2026-03-01", "cents": 3_000_000},
            {"kind": "disposition", "date": "2026-12-31", "gain_cents": 2_500_000},
            {"kind": "disposition", "date": "2026-05-01", "gain_cents": -500_000},
            {"kind": "interest", "date": "2026-02-28", "cents": 1_000_000},
            {"kind": "disposition", "date": "2027-01-01", "gain_cents": 5_000_000}
        ]
    });
    let estate = assess(&input);
    assert_eq!(estate["filing_date"], "2027-03-31");
    assert_eq!(estate["interest_cents"], 3_000_000);
    assert_eq!(estate["taxable_cents"], 4_000_000);
    assert_eq!(estate["federal_before_credits_cents"], 560_000);

    input["rate"] = json!("highest");
    assert_eq!(assess(&input)["federal_before_credits_cents"], 1_320_000);
}

#[test]
fn cpp_deduction_reaches_net_income_and_its_credit_reaches_both_taxes() {
    let mut input = json!({
        "operation": "canada_self_employed_year",
        "year": 2026,
        "aged": false,
        "net_contributory_earnings_cents": 5_000_000
    });
    let result = assess(&input);
    assert_eq!(result["cpp_contribution_cents"], 553_350);
    assert_eq!(result["cpp_deduction_cents"], 323_175);
    assert_eq!(result["cpp_credit_base_cents"], 230_175);
    assert_eq!(result["tax"]["net_income_cents"], 4_676_825);
    assert_eq!(result["tax"]["taxable_cents"], 4_676_825);
    assert_eq!(result["tax"]["federal_cents"], 392_203);
    assert_eq!(result["tax"]["bc_cents"], 175_002);

    input["net_contributory_earnings_cents"] = json!(350_011);
    let odd_cent = assess(&input);
    assert_eq!(odd_cent["cpp_contribution_cents"], 1);
    assert_eq!(odd_cent["cpp_deduction_cents"], 0);
    assert_eq!(odd_cent["cpp_credit_base_cents"], 1);
}

#[test]
fn foreign_interest_limits_are_applied_before_combining_countries() {
    let mut input = json!({
        "operation": "canada_foreign_interest_year",
        "year": 2026,
        "aged": false,
        "worldwide_interest_cents": 5_000_000,
        "foreign": [
            {"country": "US", "net_qualifying_income_cents": 100_000, "creditable_paid_cents": 15_000},
            {"country": "DE", "net_qualifying_income_cents": 100_000, "creditable_paid_cents": 0}
        ]
    });
    let result = assess(&input);
    assert_eq!(result["country_credits"][0]["federal_cents"], 9393);
    assert_eq!(result["country_credits"][0]["bc_cents"], 4119);
    assert_eq!(result["country_credits"][1]["federal_cents"], 0);
    assert_eq!(result["tax"]["federal_cents"], 460279);
    assert_eq!(result["tax"]["bc_cents"], 201871);

    input["foreign"][1]["country"] = json!("US");
    let rejected = request(&input);
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("one row per non-Canadian country code")
    );
}

#[test]
fn death_claims_include_the_rrsp_and_reduce_two_taxable_bases_once() {
    let mut input = json!({
        "operation": "canada_death_year",
        "death": "2026-08-03",
        "aged": false,
        "interest_cents": 5_000_000,
        "gains_cents": 0,
        "losses_cents": 10_000_000,
        "rrsp": [{
            "plan_id": "invented-rrsp",
            "value_at_death_cents": 10_000_000,
            "qualifying_cents": 5_000_000,
            "remaining_cents": 0,
            "paid_cents": 12_500_000,
            "requested_cents": 5_000_000
        }],
        "loss_claims": {
            "available_cents": 7_000_000,
            "preceding_year": 2025,
            "preceding_taxable_before_claim_cents": 8_500_000,
            "preceding_net_taxable_capital_gain_cents": 1_500_000,
            "preceding_claim_cents": 3_000_000,
            "final_claim_cents": 4_000_000,
            "lifetime_capital_gains_deductions_cents": 2_000_000
        }
    });
    let result = assess(&input);
    assert_eq!(result["rrsp_included_cents"], 6_000_000);
    assert_eq!(result["rrsp_deduction_cents"], 4_000_000);
    assert_eq!(result["preceding_taxable"]["taxable_cents"], 7_000_000);
    assert_eq!(
        result["preceding_taxable"]["deduction"]["capital_cents"],
        1_500_000
    );
    assert_eq!(result["final_loss_deduction"]["other_cents"], 3_500_000);
    assert_eq!(result["final_tax"]["net_income_cents"], 11_000_000);
    assert_eq!(result["final_tax"]["taxable_cents"], 7_500_000);
    assert_eq!(result["final_tax"]["federal_cents"], 926_772);
    assert_eq!(result["final_tax"]["bc_cents"], 397_728);

    input["loss_claims"]["final_claim_cents"] = json!(4_000_001);
    let rejected = request(&input);
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr)
            .contains("exceed their unclaimed allowable loss pool")
    );
}
