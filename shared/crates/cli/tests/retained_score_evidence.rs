//! Exercise the actual writer/reducer seam on a small synthetic household.
use serde_json::Value;
use std::path::Path;
use std::process::{Command, Output};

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
fn score_receipt_round_trip_and_trace_reconciliation() {
    // This is an artifact-integrity test, not a long-horizon financial study.
    // Keep four paired paths but bound their lifespan to the short fixture.
    let dir = tempfile::tempdir().unwrap();
    let plan = dir.path().join("plan.yaml");
    std::fs::write(
        &plan,
        r#"
evaluation_date: 2026-01-01
tax: proportional
initial_wealth: 1000000
members:
  - {name: alice, birth_year: 1918, sex: female}
income: []
expenses:
  essential:
    - {name: rent, amount_per_yr: 12000, end_year: 2028}
  flexible:
    - {name: travel, amount_per_yr: 1000, end_year: 2028}
goals:
  - id: travel
    priority: 1
    jnd: 0.05
    unit: {kind: fraction_of_cost_funded}
    binds: [{lines: [travel]}]
"#,
    )
    .unwrap();
    let trial = dir.path().join("trial.json");
    std::fs::write(
        &trial,
        r#"{"strategy":"fixed-e90","params":{"gamma":4,"additional_spending_tilt":0,"time_preference":0.01},"seeds":[1,2,3,4],"tail_alpha":0.1}"#,
    )
    .unwrap();
    let csv = dir.path().join("scores.csv");
    let trace = dir.path().join("trace.csv");
    success(run(&[
        "score",
        "--plan",
        p(&plan),
        "--trial",
        p(&trial),
        "--emit_goal_scorecard",
        "--goal_scores_per_path_csv",
        p(&csv),
        "--trace_csv",
        p(&trace),
    ]));
    let a = format!("a={}", p(&csv));
    let b = format!("b={}", p(&csv));
    let diff = success(run(&[
        "goal-diff",
        "--plan",
        p(&plan),
        "--candidate",
        &a,
        "--candidate",
        &b,
        "--compact",
    ]));
    assert_eq!(diff["provenance"]["status"], "verified");
    assert_eq!(diff["verdict"]["kind"], "wash");
    // The essentials gate uses the CSV-bound receipt; no sibling scorecard exists.
    let rank = success(run(&[
        "goal-rank",
        "--plan",
        p(&plan),
        "--candidate",
        &a,
        "--candidate",
        &b,
        "--ess-tol",
        "100000000",
        "--compact",
    ]));
    assert_eq!(rank["co_optimal"].as_array().unwrap().len(), 2);
    let review_candidate = format!("incumbent={}", p(dir.path()));
    let review = success(run(&[
        "spending-review",
        "--plan",
        p(&plan),
        "--candidate",
        &review_candidate,
    ]));
    assert_eq!(review["provenance"]["status"], "verified");
    assert_eq!(review["candidates"][0]["paths"], 4);
    assert_eq!(
        review["candidates"][0]["safety"]["status"],
        "unassessed_no_household_limit"
    );
    assert_eq!(
        review["candidates"][0]["paired"]["terminal_net_worth_usd"]["candidate_minus_incumbent_mean"],
        0.0
    );
    let reduced = dir.path().join("reduced.json");
    let output = run(&[
        "afford",
        "reduce",
        "--dir",
        p(dir.path()),
        "--key",
        "test",
        "--out",
        p(&reduced),
        "--w-year",
        "2026",
        "--w-month",
        "1",
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let doc: Value = serde_json::from_slice(&std::fs::read(&reduced).unwrap()).unwrap();
    assert_eq!(doc["cohort"]["scored"], 4);
    assert_eq!(doc["cohort"]["missing_snapshots"], 0);
    // A complete real trace is accepted; the same trace with its final row
    // removed must fail instead of shrinking the household's remaining costs.
    let text = std::fs::read_to_string(&trace).unwrap();
    // A complete, identically shaped trace with one changed flexible payment
    // must also fail its receipt, even though essential reconciliation matches.
    let mut changed: Vec<String> = text.lines().map(str::to_owned).collect();
    let payment = changed[0]
        .split(',')
        .position(|h| h == "flex_withdrawn")
        .unwrap();
    let mut row: Vec<String> = changed[1].split(',').map(str::to_owned).collect();
    row[payment] = (row[payment].parse::<f64>().unwrap() + 1.0).to_string();
    changed[1] = row.join(",");
    std::fs::write(&trace, changed.join("\n") + "\n").unwrap();
    let rejected = run(&[
        "spending-review",
        "--plan",
        p(&plan),
        "--candidate",
        &review_candidate,
    ]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("trace hash"));
    let lines: Vec<&str> = text.lines().collect();
    std::fs::write(&trace, lines[..lines.len() - 1].join("\n")).unwrap();
    assert!(
        !run(&[
            "spending-review",
            "--plan",
            p(&plan),
            "--candidate",
            &review_candidate
        ])
        .status
        .success()
    );
    assert!(
        !run(&[
            "afford",
            "reduce",
            "--dir",
            p(dir.path()),
            "--key",
            "test",
            "--out",
            p(&reduced),
            "--w-year",
            "2026",
            "--w-month",
            "1"
        ])
        .status
        .success()
    );
}
