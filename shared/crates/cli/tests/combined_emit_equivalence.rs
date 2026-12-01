//! Invented multi-goal fixture: combined output must equal separate emissions.
//! Trace capture must not perturb scores or omit the spending distribution.

use std::path::PathBuf;
use std::process::Command;

fn finplan_bin() -> PathBuf {
    // Cargo supplies the executable built for THIS source tree and profile,
    // including custom target directories; an existing release binary may be stale.
    PathBuf::from(env!("CARGO_BIN_EXE_finplan"))
}

fn workspace_path(rel: &str) -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop();
    p.pop();
    p.push(rel);
    p
}

fn trial_fixture() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("tests/fixtures/invented_emit.trial.json");
    p
}

/// An invented senior/junior goal stack exercises the scorecard extractor.
const PLAN: &str = "crates/cli/tests/fixtures/invented_emit.yaml";

fn tmp(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("combined_emit_{name}"))
}

/// Run `finplan score` with the shared deck/trial and whatever emit flags the
/// caller adds; returns stdout.
fn score(extra: &[&str]) -> String {
    let mut cmd = Command::new(finplan_bin());
    cmd.arg("score")
        .args(["--plan", workspace_path(PLAN).to_str().unwrap()])
        .args(["--sequencer", "tax-aware"])
        .args(["--discretionary_spending_ceiling", "0"])
        .args(["--cash_buffer_target", "0"])
        .args(["--trial", trial_fixture().to_str().unwrap()])
        .args([
            "--lifecycle_template",
            workspace_path("crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml")
                .to_str()
                .unwrap(),
        ])
        .args(extra);
    let out = cmd.output().expect("running finplan binary");
    assert!(
        out.status.success(),
        "finplan score {extra:?} exited non-zero: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("stdout is utf-8")
}

fn scorecard_of(stdout: &str) -> serde_json::Value {
    let v: serde_json::Value = serde_json::from_str(stdout).expect("envelope parses");
    v.get("goal_scorecard")
        .cloned()
        .expect("envelope carries goal_scorecard")
}

#[test]
fn combined_emit_matches_two_separate_passes() {
    let sep_scores = tmp("sep_scores.csv");
    let sep_trace = tmp("sep_trace.csv");
    let comb_scores = tmp("comb_scores.csv");
    let comb_trace = tmp("comb_trace.csv");

    // Pass A and pass B exactly as the pipeline ran them.
    let sep_stdout = score(&[
        "--emit_goal_scorecard",
        "--goal_scores_per_path_csv",
        sep_scores.to_str().unwrap(),
    ]);
    score(&[
        "--emit_monthly_profile",
        "--trace_csv",
        sep_trace.to_str().unwrap(),
    ]);

    // Both artifacts from ONE simulation.
    let comb_stdout = score(&[
        "--emit_goal_scorecard",
        "--goal_scores_per_path_csv",
        comb_scores.to_str().unwrap(),
        "--emit_monthly_profile",
        "--trace_csv",
        comb_trace.to_str().unwrap(),
    ]);

    assert_eq!(
        scorecard_of(&sep_stdout),
        scorecard_of(&comb_stdout),
        "merging the passes moved the goal scorecard — the all-month snapshot \
         list a trace request installs is NOT a passive observation"
    );

    let read = |p: &PathBuf| std::fs::read(p).expect("artifact written");
    assert_eq!(
        read(&sep_scores),
        read(&comb_scores),
        "per-path goal scores CSV differs between the split and merged runs"
    );
    assert_eq!(
        read(&sep_trace),
        read(&comb_trace),
        "trace CSV differs between the split and merged runs"
    );

    // The merged envelope must carry BOTH artifacts — a scorecard-only
    // envelope would still pass the equality checks above while silently
    // dropping the profile the caller asked for (the exact bug the old
    // trace-arm early-return had, in the other direction).
    let comb: serde_json::Value = serde_json::from_str(&comb_stdout).expect("envelope parses");
    assert!(
        comb.get("monthly_profile").is_some(),
        "merged envelope dropped monthly_profile"
    );
}

/// A single-artifact invocation must still reach the original arm untouched —
/// that is what keeps every existing caller (and the score goldens)
/// byte-identical.
#[test]
fn scorecard_alone_still_emits_no_profile() {
    let csv = tmp("alone_scores.csv");
    let stdout = score(&[
        "--emit_goal_scorecard",
        "--goal_scores_per_path_csv",
        csv.to_str().unwrap(),
    ]);
    let v: serde_json::Value = serde_json::from_str(&stdout).expect("envelope parses");
    assert!(v.get("goal_scorecard").is_some(), "scorecard missing");
    assert!(
        v.get("monthly_profile").is_none(),
        "scorecard-only run must not gain a monthly_profile key"
    );
}

/// The goal spending null must survive the combined arm, and match what the
/// standalone arm writes.
///
/// It did not. The combined arm returned before reaching the null's emission
/// block, so `--emit_goal_spending_null` alongside `--emit_goal_scorecard` +
/// `--trace_csv` — precisely what `tools/afford/sweep.sh` passes — was accepted,
/// ran the full simulation, exited 0, and wrote no file. Nothing failed; the
/// artifact was simply absent, which a caller only discovers downstream.
///
/// That is the SAME silent-drop shape this arm's header describes fixing for the
/// scorecard, re-introduced one artifact over. Equality against the standalone
/// arm is the invariant: whatever the combined path folds, it must fold to the
/// same answer as the pass that owns the artifact.
#[test]
fn goal_spending_null_survives_the_combined_arm() {
    let alone = tmp("null_alone.json");
    let combined = tmp("null_combined.json");
    let comb_scores = tmp("null_comb_scores.csv");
    let comb_trace = tmp("null_comb_trace.csv");

    score(&["--emit_goal_spending_null", alone.to_str().unwrap()]);

    // The afford sweep's exact flag set: scorecard + per-path scores + trace,
    // with the null riding along.
    score(&[
        "--emit_goal_scorecard",
        "--goal_scores_per_path_csv",
        comb_scores.to_str().unwrap(),
        "--trace_csv",
        comb_trace.to_str().unwrap(),
        "--emit_goal_spending_null",
        combined.to_str().unwrap(),
    ]);

    assert!(
        combined.exists(),
        "combined arm wrote no spending null — the silent drop is back"
    );
    let a: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&alone).expect("standalone null")).unwrap();
    let c: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&combined).expect("combined null")).unwrap();
    assert_eq!(
        a, c,
        "combined-arm spending null differs from the standalone"
    );

    // And the demand cloud is really a cloud (tk npdnzx), not just its median —
    // `/check` scores against `planned`, so an emitter that silently dropped it
    // back to a scalar would leave the tab with nothing to place observed spend in.
    let y = &c["goals"][0]["years"][0];
    assert_eq!(
        y["planned"].as_array().expect("planned is an array").len(),
        101,
        "planned must be a 101-point distribution"
    );
    assert_eq!(
        y["planned"][50], y["planned_p50"],
        "planned[50] is the median"
    );
}
