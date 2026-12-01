//! The One Tool runner must execute every declared market assumption.
use serde_json::{Value, json};
use std::process::Command;

#[test]
fn one_tool_global_reference_and_lower_return_cases_execute_and_receipt_the_pin() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    std::fs::write(
        root.join("plan.yaml"),
        r#"
evaluation_date: 2026-01-01
tax: tax-aware
initial_wealth: 1000000
members:
  - {name: alice, birth_year: 1916, sex: female}
income: []
expenses:
  flexible:
    - {name: rent, amount_per_yr: 12000, end_year: 2027}
goals:
  - id: rent
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [rent]}]
"#,
    )
    .unwrap();
    std::fs::write(root.join("trial.json"), json!({"strategy":"fixed-plan-h","params":{"stock_fraction":0.6,"housing":{}},"seeds":[9000001,9000002],"tail_alpha":0.1}).to_string()).unwrap();
    for pin in [None, Some("0.02"), Some("-1"), Some("NaN"), Some("1e100")] {
        let scores = root.join("scores.csv");
        let mut command = Command::new(env!("CARGO_BIN_EXE_finplan"));
        command
            .args(["score", "--plan"])
            .arg(root.join("plan.yaml"))
            .arg("--trial")
            .arg(root.join("trial.json"))
            .args([
                "--sequencer",
                "tax-aware",
                "--market_deck",
                "global-developed-with-housing",
                "--global_equity",
                "cap-weight",
                "--global_safe_asset",
                "real-tips",
                "--global_block_size",
                "120",
                "--discretionary_spending_ceiling",
                "0",
                "--withdrawal_sourcing",
                "estrada_t1",
                "--descendant_depth",
                "0",
                "--emit_goal_scorecard",
                "--goal_scores_per_path_csv",
            ])
            .arg(&scores)
            .arg("--trace_csv")
            .arg(root.join("trace.csv"));
        if let Some(value) = pin {
            command.arg(format!("--equity_real_drift={value}"));
        }
        let output = command.output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        if matches!(pin, Some("-1" | "NaN" | "1e100")) {
            assert!(!output.status.success(), "invalid drift accepted");
            assert!(error.contains("--equity_real_drift"), "{error}");
            continue;
        }
        assert!(output.status.success(), "pin {pin:?}: {error}");
        let receipt: Value = serde_json::from_slice(
            &std::fs::read(root.join("scores.csv.provenance.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(
            receipt["compatibility"]["worlds"]["equity_real_drift"],
            pin.map(|_| json!(0.02)).unwrap_or(Value::Null)
        );
    }
}
