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
    assert_eq!(response["scope"], "household_year_with_evidence");
    response["result"].clone()
}

fn rejects(input: &Value, message: &str) {
    let output = request(input);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains(message));
}

#[test]
fn two_independent_returns_apply_their_own_cpp_and_foreign_earnings_election() {
    let mut input = json!({
        "operation": "year",
        "year": 2026,
        "usd_per_cad": "0.75",
        "joint": false,
        "people": [
            {"born": "1980-01-01", "canada": [["SelfEmploymentNet", "50000"]]},
            {"born": "1980-01-01", "us": [["EmploymentSalary", "159000"]]}
        ],
        "evidence": {
            "married": false,
            "members": [
                {"us_citizen": false, "resident_in_bc": true, "canada": "self_employed_cpp"},
                {"us_citizen": true, "resident_in_bc": false}
            ],
            "us": {"elections": {
                "foreign_earnings": {"qualifying_wages_cents": 15_000_000, "qualifying_days": 365}
            }}
        }
    });
    let result = assess(&input);
    assert_eq!(result["canada"][0]["contributions"], "5533.50");
    assert_eq!(result["canada"][1]["tax"], "0");
    assert_eq!(result["us_regular"], "2400.00");
    assert_eq!(result["tax"], "10804.16");

    input["evidence"]["members"][0]["us_citizen"] = json!(true);
    rejects(&input, "requires a BC-only filer");
    input["evidence"]["members"][0]["us_citizen"] = json!(false);
    input["people"][0]["canada"] =
        json!([["SelfEmploymentNet", "50000"], ["EmploymentSalary", "1"]]);
    rejects(&input, "outside this treatment's income scope");
}

#[test]
fn canadian_household_final_return_uses_the_dated_claims_and_member_income() {
    let mut input = json!({
        "operation": "year",
        "year": 2026,
        "usd_per_cad": "1",
        "joint": false,
        "people": [{"born": "1980-01-01", "canada": [
            ["OrdinaryInterest", "50000"], ["RealizedGainCA", "-100000"]
        ]}],
        "evidence": {
            "married": false,
            "members": [{"us_citizen": false, "resident_in_bc": true, "canada": {"final_return": {
                "death": "2026-08-03",
                "rrsp": [{
                    "plan_id": "invented",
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
            }}}]
        }
    });
    let result = assess(&input);
    assert_eq!(result["canada"][0]["taxable_income"], "75000.00");
    assert_eq!(result["tax"], "13245.00");
    assert_eq!(
        result["evidence"]["canada"][0]["final_return"]["preceding_taxable"]["taxable_cents"],
        7_000_000
    );
    input["people"][0]["canada_losses"] = json!("20000");
    rejects(&input, "one loss-pool record at death");
}

#[test]
fn united_states_household_regular_credit_uses_the_annual_tax_base() {
    let mut input = json!({
        "operation": "year",
        "year": 2026,
        "usd_per_cad": "1",
        "joint": false,
        "people": [{"born": "1980-01-01", "us": [
            ["EmploymentSalary", "116100"], ["RealizedLTCGUS", "10000"]
        ]}],
        "evidence": {
            "married": false,
            "members": [{"us_citizen": true, "resident_in_bc": false}],
            "us": {"regular_foreign_credit": {
                "elect_out": false,
                "groups": [{"category": "passive", "source": "canada", "ordinary_cents": 0,
                    "preferred_cents": 1_000_000, "paid_cents": 150_000}]
            }}
        }
    });
    let result = assess(&input);
    assert_eq!(result["us_regular"], "18212.00");
    assert_eq!(result["us_credit"], "709.55");
    assert_eq!(result["tax"], "17502.45");
    input["people"][0]["us"][1][0] = json!("QualifiedDividendUS");
    rejects(&input, "US-payer dividends require treaty resourcing");
    input["people"][0]["us"][1][0] = json!("RealizedLTCGUS");
    input["evidence"]["us"]["regular_foreign_credit"]["groups"] = json!([
        {"category": "general", "source": "canada", "ordinary_cents": 10_000_000,
         "preferred_cents": 1_000_000, "paid_cents": 3_000_000}
    ]);
    rejects(&input, "requires a separate AMT credit limit");
}

#[test]
fn ordinary_cross_border_return_still_uses_the_household_assembler() {
    let ordinary_person = json!({
        "born": "1980-01-01",
        "us": [["EmploymentSalary", "85000"]],
        "canada": [["EmploymentSalary", "110000"]]
    });
    let baseline = request(&json!({
        "operation": "year", "year": 2026, "usd_per_cad": "0.75", "joint": false,
        "people": [ordinary_person.clone()]
    }));
    assert!(
        baseline.status.success(),
        "{}",
        String::from_utf8_lossy(&baseline.stderr)
    );
    let baseline: Value = serde_json::from_slice(&baseline.stdout).unwrap();
    let mixed = assess(&json!({
        "operation": "year", "year": 2026, "usd_per_cad": "0.75", "joint": false,
        "people": [
            {"born": "1980-01-01", "canada": [["SelfEmploymentNet", "50000"]]},
            ordinary_person
        ],
        "evidence": {
            "married": false,
            "members": [
                {"us_citizen": false, "resident_in_bc": true, "canada": "self_employed_cpp"},
                {"us_citizen": true, "resident_in_bc": true}
            ]
        }
    }));
    assert_eq!(mixed["us"], baseline["result"]["us"]);
    assert_eq!(mixed["us_credit"], baseline["result"]["us_credit"]);
    assert_eq!(mixed["canada"][1], baseline["result"]["canada"][0]);
    assert_eq!(mixed["canada"][0]["contributions"], "5533.50");
}

#[test]
fn canadian_household_reads_each_foreign_interest_limit() {
    let input = json!({
        "operation": "year",
        "year": 2026,
        "usd_per_cad": "1",
        "joint": false,
        "people": [{"born": "1980-01-01", "canada": [["OrdinaryInterest", "50000"]]}],
        "evidence": {"married": false, "members": [
            {"us_citizen": false, "resident_in_bc": true, "canada": {"foreign_interest": {
                "foreign": [
                    {"country": "US", "net_qualifying_income_cents": 100_000, "creditable_paid_cents": 15_000},
                    {"country": "DE", "net_qualifying_income_cents": 100_000, "creditable_paid_cents": 0}
                ]
            }}}
        ]}
    });
    let result = assess(&input);
    assert_eq!(result["canada"][0]["before_credits"], "6756.62");
    assert_eq!(result["canada"][0]["tax"], "6621.50");
    assert_eq!(result["tax"], "6621.50");
}
