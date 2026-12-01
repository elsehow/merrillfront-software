//! Real score → trace → receipt → capacity contract on a tiny synthetic life.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    path::Path,
    process::{Command, Output},
};
fn hash(path: &Path) -> String {
    format!("{:x}", Sha256::digest(std::fs::read(path).unwrap()))
}
fn write(path: &Path, value: &Value) {
    std::fs::write(path, serde_json::to_vec(value).unwrap()).unwrap();
}
fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args(args)
        .output()
        .unwrap()
}
fn success(output: Output) -> Value {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}
fn p(path: &Path) -> &str {
    path.to_str().unwrap()
}

#[test]
fn actual_extra_expense_and_unused_validation_are_required_for_a_numeric_output() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let calibration = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/score_goldens/invented_reference_calibration.toml");
    std::fs::copy(calibration, root.join("calibration.toml")).unwrap();
    std::fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../plan-loader/tests/fixtures/lifecycle.synthetic.yaml"),
        root.join("lifecycle.yaml"),
    )
    .unwrap();
    std::fs::write(root.join("child.yaml"),"streams:\n  - {name: care, tier: essential, amount_per_yr: 12000, start_age: 0, end_age: 18, currency: cad}\n").unwrap();
    let mut files = serde_json::Map::new();
    let mut cases = vec![];
    for extra in [0, 1000] {
        let name = format!("plan-{extra}.yaml");
        std::fs::write(root.join(&name),format!(r#"
evaluation_date: 2026-01-01
tax: tax-aware
initial_wealth: 1000000
members:
  - {{name: alice, birth_year: 1916, sex: female}}
income: []
children:
  template: child.yaml
  cohort: [{{birth_year: 2027, sex: male}}]
expenses:
  essential:
    - {{name: rent, amount_per_yr: 12000, end_year: 2027}}
  flexible:
    - {{name: one_tool_extra, amount_per_yr: {}, currency: cad, cadence: monthly, real_growth_rate: 0.0, start_year: 2026, end_year: 2027}}
goals:
  - id: one_tool_extra
    priority: 1
    jnd: 0.05
    unit: {{kind: fraction_of_cost_funded}}
    binds: [{{lines: [one_tool_extra]}}]
"#,extra*12)).unwrap();
        files.insert(name.clone(), json!(hash(&root.join(&name))));
        for phase in ["search", "validation"] {
            let directory = format!("{phase}-{extra}");
            std::fs::create_dir(root.join(&directory)).unwrap();
            let trial = format!("{directory}/trial.json");
            write(
                &root.join(&trial),
                &json!({"strategy":"fixed-plan-h","params":{"stock_fraction":0.9,"housing":{}},"seeds":if phase=="search" {vec![1,2]} else {vec![3,4]},"tail_alpha":0.1}),
            );
            files.insert(trial.clone(), json!(hash(&root.join(&trial))));
            cases.push(json!({"life":"test","assumption":"reference","stock_percent":90,"extra_monthly_cad":extra,"phase":phase,"plan":name,"directory":directory}));
        }
    }
    files.insert(
        "calibration.toml".into(),
        json!(hash(&root.join("calibration.toml"))),
    );
    for file in ["lifecycle.yaml", "child.yaml"] {
        files.insert(file.into(), json!(hash(&root.join(file))));
    }
    let manifest = root.join("manifest.json");
    write(
        &manifest,
        &json!({"schema_version":1,"as_of":"2026-01-01","source_plan":"plan-0.yaml","source_plan_sha256":hash(&root.join("plan-0.yaml")),"source_revision":"synthetic-test","files":files,
        "spending_start_year":2026,"spending_end_year":2027,"spending_description":"synthetic steady allowance","commitment_description":"synthetic rent and extras","preferences_confirmed":true,
        "max_cut_probability":0.9,"cut_dust_usd":0.01,"lives":[{"id":"test","title":"Synthetic life","note":"test only","salary_end_year":2027,"home":"rent","housing_description":"synthetic rent","protected_goals":[]}],
        "assumptions":["reference"],"stock_percentages":[90],"extra_monthly_cad":[0,1000],"search_seeds":[1,2],"validation_seeds":[3,4],"cases":cases}),
    );
    let score = |phase: &str, extra: i32| {
        let directory = root.join(format!("{phase}-{extra}"));
        success(run(&[
            "score",
            "--plan",
            p(&root.join(format!("plan-{extra}.yaml"))),
            "--trial",
            p(&directory.join("trial.json")),
            "--calibration_toml",
            p(&root.join("calibration.toml")),
            "--lifecycle_template",
            p(&root.join("lifecycle.yaml")),
            "--emit_goal_scorecard",
            "--goal_scores_per_path_csv",
            p(&directory.join("scores.csv")),
            "--trace_csv",
            p(&directory.join("trace.csv")),
        ]));
    };
    let reduce = || run(&["capacity", p(&manifest)]);
    let empty = success(reduce());
    assert!(empty["selections"][0]["result"].is_null());
    score("search", 0);
    score("search", 1000);
    let searched = success(reduce());
    assert!(searched["selections"][0]["result"].is_null());
    assert_eq!(
        searched["selections"][0]["search_candidate"]["extra_monthly_cad"],
        1000
    );
    write(
        &root.join("confirmation.json"),
        &json!({"manifest_sha256":hash(&manifest),"pairs":[[90,1000]],"search_receipts":{
        "search-0":hash(&root.join("search-0/scores.csv.provenance.json")),"search-1000":hash(&root.join("search-1000/scores.csv.provenance.json"))}}),
    );
    score("validation", 1000);
    let confirmed = success(reduce());
    assert_eq!(confirmed["selections"][0]["status"], "supported");
    assert_eq!(
        confirmed["selections"][0]["result"]["extra_monthly_cad"],
        1000
    );
    let trace = root.join("validation-1000/trace.csv");
    let bytes = std::fs::read(&trace).unwrap();
    std::fs::write(&trace, &bytes[..bytes.len() / 2]).unwrap();
    assert!(
        !reduce().status.success(),
        "truncated validation must not vanish from coverage"
    );
    std::fs::write(&trace, bytes).unwrap();
    // A newly frozen bundle can legitimately have new referenced costs while
    // its top-level YAML and goal bindings remain identical. Old scores must
    // still fail the expanded-input fingerprint, before confirmation checks.
    let child = root.join("child.yaml");
    let child_text = std::fs::read_to_string(&child).unwrap();
    std::fs::write(&child, child_text.replace("12000", "24000")).unwrap();
    let mut changed: Value = serde_json::from_slice(&std::fs::read(&manifest).unwrap()).unwrap();
    changed["files"]["child.yaml"] = json!(hash(&child));
    write(&manifest, &changed);
    let rejected = reduce();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("expanded household inputs"));
    std::fs::write(root.join("plan-1000.yaml"), "changed").unwrap();
    assert!(
        !reduce().status.success(),
        "changed plan must not retain a recommendation"
    );
}
