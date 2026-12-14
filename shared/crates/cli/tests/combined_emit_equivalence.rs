//! Invented fixture: combined output must equal separate emissions.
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

/// An invented household with essential and flexible spending.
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

/// The score envelope without the profile a combined run adds.
fn envelope_of(stdout: &str) -> serde_json::Value {
    let mut v: serde_json::Value = serde_json::from_str(stdout).expect("envelope parses");
    v.as_object_mut()
        .expect("envelope is an object")
        .remove("monthly_profile");
    v
}

#[test]
fn combined_emit_matches_two_separate_passes() {
    let sep_scores = tmp("sep_scores.csv");
    let sep_trace = tmp("sep_trace.csv");
    let comb_scores = tmp("comb_scores.csv");
    let comb_trace = tmp("comb_trace.csv");

    // Pass A and pass B exactly as the pipeline ran them.
    let sep_stdout = score(&["--per_path_csv", sep_scores.to_str().unwrap()]);
    score(&[
        "--emit_monthly_profile",
        "--trace_csv",
        sep_trace.to_str().unwrap(),
    ]);

    // Both artifacts from ONE simulation.
    let comb_stdout = score(&[
        "--per_path_csv",
        comb_scores.to_str().unwrap(),
        "--emit_monthly_profile",
        "--trace_csv",
        comb_trace.to_str().unwrap(),
    ]);

    assert_eq!(
        envelope_of(&sep_stdout),
        envelope_of(&comb_stdout),
        "merging the passes moved the score — the all-month snapshot \
         list a trace request installs is NOT a passive observation"
    );

    let read = |p: &PathBuf| std::fs::read(p).expect("artifact written");
    assert_eq!(
        read(&sep_scores),
        read(&comb_scores),
        "per-path record CSV differs between the split and merged runs"
    );
    assert_eq!(
        read(&sep_trace),
        read(&comb_trace),
        "trace CSV differs between the split and merged runs"
    );

    // The merged envelope must carry BOTH artifacts — a record-only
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
fn record_alone_still_emits_no_profile() {
    let csv = tmp("alone_scores.csv");
    let stdout = score(&["--per_path_csv", csv.to_str().unwrap()]);
    let v: serde_json::Value = serde_json::from_str(&stdout).expect("envelope parses");
    assert!(v.get("policy_score").is_some(), "score missing");
    assert!(
        v.get("monthly_profile").is_none(),
        "record-only run must not gain a monthly_profile key"
    );
    let header = std::fs::read_to_string(&csv).expect("record written");
    assert!(
        header
            .lines()
            .next()
            .unwrap()
            .ends_with(",flexible_planned,flexible_paid"),
        "{header}"
    );
}
