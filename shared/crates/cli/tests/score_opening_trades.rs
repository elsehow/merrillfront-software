//! End-to-end native scorer / retained evidence / paired reducer contract.
use serde_json::{Value, json};
use std::process::Command;

#[test]
fn exact_noops_share_worlds_scores_and_verified_goal_evidence() {
    let dir = tempfile::tempdir().unwrap();
    let p = dir.path();
    std::fs::write(p.join("lots.csv"),"Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nVTI,1000,1000000,800000,20200102;120000,20200102;120000,STK\n").unwrap();
    std::fs::write(
        p.join("plan.yaml"),
        r#"
evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: 1917, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2028}]
  flexible: [{name: travel, amount_per_yr: 1000, end_year: 2028}]
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#,
    )
    .unwrap();
    // Pairing, tax audit and retained-evidence checks need a year boundary,
    // not decades of lot growth. Keep this integration fixture bounded.
    let loaded = plan_loader::load_plan(p.join("plan.yaml")).unwrap();
    assert!((3..=24).contains(&sim::horizon::horizon_from_log(&loaded.log).len_months));
    std::fs::write(p.join("trial.json"),r#"{"strategy":"fixed-e90","params":{"gamma":4,"additional_spending_tilt":0,"time_preference":0.01},"seeds":[1,2],"tail_alpha":0.1}"#).unwrap();
    let request = json!({"schema_version":2,"account":"broker","as_of":"2026-10-05","source_revision":"a".repeat(64),"cash_usd":0,"cad_per_usd":1.5,
        "lots":[{"symbol":"VTI","quantity":1000,"value_usd":1000000,"basis_usd":800000,"basis_cad":800000.0/0.73,"acquired":"2020-01-02"}],
        "candidates":[{"id":"noop","sales":[],"buys":[],"fees_usd":0},{"id":"renamed","sales":[],"buys":[],"fees_usd":0},{"id":"cash_probe","sales":[],"buys":[],"fees_usd":0,"cash_topup_usd":100}]});
    std::fs::write(p.join("trades.json"), serde_json::to_vec(&request).unwrap()).unwrap();
    std::fs::write(p.join("risk.json"), serde_json::to_vec(&json!({
        "schema_version":1,"method":"empirical-relative-gross-core-bootstrap-v2","calibrated_on":"2026-10-05",
        "block_months":3,"months":(0..24).map(|i|i.to_string()).collect::<Vec<_>>(),
        "securities":{"VT":vec![1.0;24],"SYNTH_STOCKS":vec![1.0;24],"VTI":(0..24).map(|i|if i%2==0 {0.9} else {1.1}).collect::<Vec<_>>()},
        "provenance":{"synthetic":true}
    })).unwrap()).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .args([
            "score",
            "--plan",
            "plan.yaml",
            "--trial",
            "trial.json",
            "--opening_trades",
            "trades.json",
            "--security_risk",
            "risk.json",
            "--emit_goal_scorecard",
            "--emit_per_path",
            "--goal_scores_per_path_csv",
            "scores.csv",
        ])
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "native score exited {}\nstdout: {}\nstderr: {}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let rows: Vec<Value> = String::from_utf8(run.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(rows.len(), 4);
    assert_eq!(
        rows[0]["household_resources"]["framework"],
        "household-resource-ce-v1"
    );
    assert_eq!(
        rows[0]["household_resources"],
        rows[1]["household_resources"]
    );
    assert_eq!(
        rows[1]["household_resources"],
        rows[2]["household_resources"]
    );
    assert!(
        rows[0]["household_resources"]["paths"][0]["observation"]["resources_usd"]
            .as_f64()
            .unwrap()
            > 0.0
    );
    let audited = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .args([
            "score",
            "--plan",
            "plan.yaml",
            "--trial",
            "trial.json",
            "--opening_trades",
            "trades.json",
            "--security_risk",
            "risk.json",
            "--emit_goal_scorecard",
            "--emit_per_path",
            "--goal_scores_per_path_csv",
            "audit-scores.csv",
            "--opening_audit_dir",
            "audit",
        ])
        .output()
        .unwrap();
    assert!(
        audited.status.success(),
        "{}",
        String::from_utf8_lossy(&audited.stderr)
    );
    let audit_rows: Vec<Value> = String::from_utf8(audited.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    for (ordinary, audited) in rows.iter().zip(&audit_rows) {
        assert_eq!(
            ordinary["household_resources"],
            audited["household_resources"]
        );
        assert_eq!(ordinary["policy_score"], audited["policy_score"]);
        assert_eq!(ordinary["goal_scorecard"], audited["goal_scorecard"]);
        assert_eq!(ordinary["per_path"], audited["per_path"]);
    }
    for artifact in ["trace", "dollars"] {
        assert_eq!(
            std::fs::read(p.join(format!("audit/{artifact}.hold.csv"))).unwrap(),
            std::fs::read(p.join(format!("audit/{artifact}.noop.csv"))).unwrap()
        );
    }
    let tax: Value =
        serde_json::from_slice(&std::fs::read(p.join("audit/tax.hold.json")).unwrap()).unwrap();
    assert_eq!(tax[0]["seed"], 1);
    assert_eq!(tax[0]["canadian_finalization"]["mode"], "legacy_matcher");
    assert!(tax[0]["canadian_finalization"]["policy_sha256"].is_null());
    assert!(!tax[0]["years"].as_array().unwrap().is_empty());
    assert_eq!(
        tax,
        serde_json::from_slice::<Value>(&std::fs::read(p.join("audit/tax.noop.json")).unwrap())
            .unwrap()
    );
    let opening: Value =
        serde_json::from_slice(&std::fs::read(p.join("audit/opening.hold.json")).unwrap()).unwrap();
    assert_eq!(opening["realized_income"], json!([]));
    assert_eq!(opening["lots"][0]["value_usd"], 1000000.0);
    for row in &rows[1..3] {
        assert_eq!(row["per_path"], rows[0]["per_path"]);
        assert_eq!(row["goal_scorecard"], rows[0]["goal_scorecard"]);
        assert_eq!(row["policy_score"], rows[0]["policy_score"]);
        assert_eq!(
            row["opening_trade"]["request_sha256"],
            rows[0]["opening_trade"]["request_sha256"]
        );
    }
    let receipt: Value =
        serde_json::from_slice(&std::fs::read(p.join("scores.hold.csv.provenance.json")).unwrap())
            .unwrap();
    assert_eq!(
        receipt["compatibility"]["worlds"]["security_risk_sha256"],
        rows[0]["opening_trade"]["security_risk"]["sha256"]
    );
    assert!(
        receipt["compatibility"]["worlds"]["security_risk_sha256"]
            .as_str()
            .unwrap()
            .len()
            == 64
    );
    let diff = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .args([
            "goal-diff",
            "--plan",
            "plan.yaml",
            "--candidate",
            "hold=scores.hold.csv",
            "--candidate",
            "noop=scores.noop.csv",
            "--compact",
        ])
        .output()
        .unwrap();
    assert!(
        diff.status.success(),
        "{}",
        String::from_utf8_lossy(&diff.stderr)
    );
    let result: Value = serde_json::from_slice(&diff.stdout).unwrap();
    assert_eq!(result["provenance"]["status"], "verified");
    assert_eq!(result["n_common_seeds"], 2);
    assert_eq!(result["goals"][0]["delta"], 0.0);
    assert_eq!(result["goals"][0]["ci95"], 0.0);
    assert_eq!(result["decision"]["reason"], "structural_equality");
    assert_eq!(result["decision"]["goals"][0]["improvement_lower"], 0.0);
    assert_eq!(
        result["decision"]["goals"][0]["structurally_unchanged"],
        true
    );
    let price_args = [
        "goal-price",
        "--plan",
        "plan.yaml",
        "--reference",
        "scores.hold.csv",
        "--candidate",
        "scores.noop.csv",
        "--probe",
    ];
    let price = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .args(price_args)
        .arg("100=scores.cash_probe.csv")
        .output()
        .unwrap();
    assert!(
        price.status.success(),
        "{}",
        String::from_utf8_lossy(&price.stderr)
    );
    let result: Value = serde_json::from_slice(&price.stdout).unwrap();
    assert_eq!(result["provenance"]["status"], "verified");
    assert_eq!(result["status"], "unresolved");
    assert!(result["value_usd"].is_null());
    let wrong = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .args(price_args)
        .arg("200=scores.cash_probe.csv")
        .output()
        .unwrap();
    assert!(!wrong.status.success());
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("differs from receipt"));

    // Holdout/cash-probe subsets change the request, not starting household facts.
    let mut subset = request.clone();
    subset["candidates"] = json!([request["candidates"][0]]);
    std::fs::write(p.join("subset.json"), serde_json::to_vec(&subset).unwrap()).unwrap();
    let subset_run = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .current_dir(p)
        .args([
            "score",
            "--plan",
            "plan.yaml",
            "--trial",
            "trial.json",
            "--opening_trades",
            "subset.json",
            "--security_risk",
            "risk.json",
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            "subset.csv",
        ])
        .output()
        .unwrap();
    assert!(
        subset_run.status.success(),
        "{}",
        String::from_utf8_lossy(&subset_run.stderr)
    );
    let subset_receipt: Value =
        serde_json::from_slice(&std::fs::read(p.join("subset.hold.csv.provenance.json")).unwrap())
            .unwrap();
    assert_eq!(receipt["household"], subset_receipt["household"]);
    assert_ne!(
        receipt["decision"]["opening_trade"]["request_sha256"],
        subset_receipt["decision"]["opening_trade"]["request_sha256"]
    );
}

#[test]
fn proposed_new_holdings_use_native_asset_classes() {
    let output = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args(["classify-securities", "SHY", "VTI"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let classes: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(classes["SHY"], "Bond");
    assert_ne!(classes["VTI"], "Bond");
}
