//! The shared decision must agree across reducers, without private reports.
use std::process::Command;

#[test]
fn rank_and_diff_recognize_small_improvements_but_not_sampled_equality() {
    let dir = tempfile::tempdir().unwrap();
    let plan = dir.path().join("plan.yaml");
    std::fs::write(
        &plan,
        r#"
evaluation_date: 2026-01-01
tax: proportional
initial_wealth: 1000000
members:
  - {name: alice, birth_year: 1940, sex: female}
income: []
expenses:
  essential: []
  flexible:
    - {name: housing, amount_per_yr: 10000, end_year: 2050}
    - {name: travel, amount_per_yr: 1000, end_year: 2050}
goals:
  - id: housing
    priority: 1
    jnd: 0.03
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [housing]}]
  - id: travel
    priority: 2
    jnd: 0.03
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
"#,
    )
    .unwrap();
    let csv = |name: &str, a: f64, b: f64| {
        let path = dir.path().join(format!("{name}.csv"));
        let mut text = "seed,housing,travel\n".to_owned();
        for seed in 0..10_000 {
            text.push_str(&format!("{seed},{a},{b}\n"));
        }
        std::fs::write(&path, text).unwrap();
        format!("{name}={}", path.display())
    };
    let run = |command: &str, a: &str, b: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
            .args([
                command,
                "--plan",
                plan.to_str().unwrap(),
                "--candidate",
                a,
                "--candidate",
                b,
                "--compact",
                "--allow-unverified",
            ])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let a = csv("reference", 0.8, 0.6);
    let b = csv("improvement", 0.805, 0.605);
    let diff = run("goal-diff", &a, &b);
    assert_eq!(diff["decision"]["reason"], "supported_improvement");
    assert_eq!(diff["decision"]["direction"], 1);
    assert!(
        diff["goals"]
            .as_array()
            .unwrap()
            .iter()
            .all(|g| g["material"] == false)
    );
    let rank = run("goal-rank", &a, &b);
    assert_eq!(rank["decision_framework"], "household-improvement-first-v1");
    assert_eq!(rank["co_optimal"], serde_json::json!(["improvement"]));
    assert!(rank["decides_at"].is_null()); // no fictional single deciding goal

    let a = csv("reference", 1.0, 0.6);
    let b = csv("saturated", 1.0, 0.605);
    let diff = run("goal-diff", &a, &b);
    assert_eq!(diff["decision"]["direction"], 0);
    assert_eq!(
        diff["decision"]["goals"][0]["both_saturated_on_sample"],
        true
    );
    assert!(
        diff["decision"]["goals"][0]["improvement_lower"]
            .as_f64()
            .unwrap()
            < 0.0
    );
    assert_eq!(
        run("goal-rank", &a, &b)["co_optimal"]
            .as_array()
            .unwrap()
            .len(),
        2
    );

    // A sampled essentials rejection must not shrink the predeclared family
    // and manufacture stronger improvement evidence for the remaining pair.
    let a = csv("reference", 0.8, 0.6);
    let b = csv("improvement", 0.8026, 0.6026);
    let rejected = csv("inadmissible", 0.9, 0.9);
    assert_eq!(
        run("goal-rank", &a, &b)["co_optimal"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    for (name, ess) in [
        ("reference", 0.0),
        ("improvement", 0.0),
        ("inadmissible", 1.0),
    ] {
        std::fs::write(
            dir.path().join(format!("{name}.csv.scorecard.json")),
            format!("{{\"ess_es\":{ess}}}"),
        )
        .unwrap();
    }
    let out = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args([
            "goal-rank",
            "--plan",
            plan.to_str().unwrap(),
            "--candidate",
            &a,
            "--candidate",
            &b,
            "--candidate",
            &rejected,
            "--ess-tol",
            "0.01",
            "--allow-unverified",
            "--compact",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let rank: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(rank["comparison_family_pairs"], 3);
    assert_eq!(rank["co_optimal"].as_array().unwrap().len(), 2);
}
