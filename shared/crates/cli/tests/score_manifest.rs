//! Run-manifest sidecar (tk cx0geb).
//!
//! `finplan score --manifest_out <path>` writes a resolved receipt — the
//! `(household, decision, futures, scoring)` four-tuple that produced the
//! score — to a SEPARATE file, AFTER the `hazards:`/`tax:` YAML→CLI
//! resolution. Two contracts are tested end-to-end:
//!   1. the manifest is well-formed and carries the resolved inputs;
//!   2. emitting it does NOT perturb the scored stdout JSON (the
//!      byte-identical golden contract is untouched — the manifest is an
//!      orthogonal output file, not a change to `score_envelope`).
//!
//! Batch/serve mode is rejected (Phase 1 is single-trial only).

use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

fn finplan_bin() -> PathBuf {
    // Cargo supplies the executable built for THIS source tree and profile,
    // including custom target directories; an existing release binary may be stale.
    PathBuf::from(env!("CARGO_BIN_EXE_finplan"))
}

fn fixture(rel: &str) -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push(rel);
    p
}

fn plan_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop();
    p.push("plan-loader/tests/fixtures/minimal_household.yaml");
    p
}

fn lifecycle_template_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop();
    p.pop();
    p.push("crates/plan-loader/tests/fixtures/lifecycle.synthetic.yaml");
    p
}

fn calibration_path() -> PathBuf {
    if market::SYNTHETIC_DATA {
        fixture("tests/score_goldens/invented_reference_calibration.toml")
    } else {
        PathBuf::from(
            std::env::var_os("MERRILLFRONT_MARKET_DATA_DIR")
                .expect("Historical golden validation requires explicit private market inputs"),
        )
        .join("crates/cli/tests/score_goldens/v7_reference_calibration.toml")
    }
}

fn trial_path() -> PathBuf {
    fixture("tests/score_goldens/tpaw_minimal.trial.json")
}

/// Run the pre-tax scoring path (`--initial_wealth`, no `--sequencer`) with
/// the shared golden fixtures plus `extra`. Returns stdout. Asserts success.
fn run_score(extra: &[&str]) -> String {
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--initial_wealth", "100000.0"])
        .args(["--discretionary_spending_floor", "1000.0"])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args([
            "--lifecycle_template",
            lifecycle_template_path().to_str().unwrap(),
        ])
        .args(extra)
        .output()
        .expect("running finplan binary");
    assert!(
        output.status.success(),
        "finplan exited non-zero: stderr = {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("stdout is UTF-8")
}

fn temp_path(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "finplan_manifest_test_{}_{name}",
        std::process::id()
    ))
}

#[test]
fn manifest_records_the_resolved_four_tuple() {
    let manifest_file = temp_path("basic.manifest.json");
    let _ = std::fs::remove_file(&manifest_file);
    run_score(&["--manifest_out", manifest_file.to_str().unwrap()]);

    let body = std::fs::read_to_string(&manifest_file).expect("manifest file written");
    let m: Value = serde_json::from_str(&body).expect("manifest is valid JSON");

    assert_eq!(m["schema_version"], serde_json::json!(1));

    // household: the EventLog inputs, resolved.
    let household = &m["household"];
    assert!(
        household["plan_path"]
            .as_str()
            .unwrap()
            .ends_with("minimal_household.yaml"),
        "plan_path points at the plan: {household}"
    );
    let sha = household["plan_sha256"]
        .as_str()
        .expect("plan_sha256 string");
    assert_eq!(sha.len(), 64, "sha256 is 64 hex chars: {sha}");
    assert!(
        sha.chars().all(|c| c.is_ascii_hexdigit()),
        "sha256 is hex: {sha}"
    );
    assert!(
        household["horizon_months"].as_u64().unwrap() > 0,
        "horizon derived from the log: {household}"
    );

    // decision: the strategy + params from the trial.
    assert_eq!(m["decision"]["strategy"], serde_json::json!("tpaw"));
    assert!(
        m["decision"]["params"].is_object(),
        "params carried verbatim from the trial"
    );

    // futures: the seed set fingerprinted (tpaw_minimal has 5 seeds).
    assert_eq!(m["futures"]["seed_count"], serde_json::json!(5));
    assert!(
        m["futures"]["seed_digest"]
            .as_str()
            .unwrap()
            .starts_with("sha256:"),
        "seed_digest carries the algo tag"
    );
    // hazards resolved to concrete booleans/strings even though no flag passed.
    assert!(m["futures"]["hazards"]["unemployment"].is_boolean());
    assert!(m["futures"]["hazards"]["disability"].is_boolean());
    assert!(m["futures"]["hazards"]["fx_risk"].is_string());

    // scoring: pre-tax path (we passed --initial_wealth, no --sequencer).
    assert_eq!(m["scoring"]["tax_mode"], serde_json::json!("off"));
    assert_eq!(m["scoring"]["tail_alpha"], serde_json::json!(0.10));

    let _ = std::fs::remove_file(&manifest_file);
}

#[test]
fn manifest_does_not_perturb_scored_stdout() {
    // The byte-identical golden contract: emitting the sidecar must leave the
    // scored stdout JSON unchanged (the manifest is a separate file, not a
    // field in `score_envelope`).
    let manifest_file = temp_path("invariance.manifest.json");
    let _ = std::fs::remove_file(&manifest_file);

    let without = run_score(&[]);
    let with = run_score(&["--manifest_out", manifest_file.to_str().unwrap()]);
    assert_eq!(
        without, with,
        "--manifest_out must not change the scored stdout JSON"
    );

    let _ = std::fs::remove_file(&manifest_file);
}

#[test]
fn manifest_out_rejected_in_batch_mode() {
    // Phase 1 is single-trial only; batch mode must fail loudly rather than
    // silently emit a manifest for only the first trial.
    let trial: Value =
        serde_json::from_str(&std::fs::read_to_string(trial_path()).expect("read trial"))
            .expect("parse trial");
    let batch_file = temp_path("batch.json");
    std::fs::write(
        &batch_file,
        serde_json::to_string(&Value::Array(vec![trial])).unwrap(),
    )
    .expect("write batch");
    let manifest_file = temp_path("batch.manifest.json");

    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial_batch", batch_file.to_str().unwrap()])
        .args(["--initial_wealth", "100000.0"])
        .args(["--discretionary_spending_floor", "1000.0"])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args([
            "--lifecycle_template",
            lifecycle_template_path().to_str().unwrap(),
        ])
        .args(["--manifest_out", manifest_file.to_str().unwrap()])
        .output()
        .expect("running finplan binary");

    assert!(
        !output.status.success(),
        "--manifest_out with --trial_batch must be rejected"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("single-trial"),
        "error explains the single-trial limitation: {stderr}"
    );
    assert!(
        !manifest_file.exists(),
        "no manifest written on the rejected path"
    );

    let _ = std::fs::remove_file(&batch_file);
}
