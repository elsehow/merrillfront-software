//! End-to-end integration test for `finplan score --sequencer`
//! (merrillfront-9zk.56).
//!
//! Drives the real `finplan` binary against the synthetic dual-filer
//! shape-fixture (`data/fixtures/dual_filer_household.yaml`, ADR 0078) with
//! `--sequencer {proportional|tax-aware}` and asserts the JSON gains a
//! `tax_summary` block with the expected line items and sign invariants. The
//! fixture (not the real config) keeps this CLI-wiring test from churning when
//! the household's assumptions change.
//!
//! ## Why the binary, not an in-process harness
//!
//! `cli` is a binary-only crate (no lib target), so the tax-aware wiring
//! in `score.rs` (`run_with_strategy_tax_aware` + `path_tax_totals`) is
//! only reachable through the binary. We therefore exercise the full
//! plan-loader → MC-runner → rewriter-chain → settlement path end-to-end.
//!
//! ## Fixture note (dominance)
//!
//! The fixture's plan-loader emits `Contributed` cash but no
//! lots into the Taxable accounts, so taxable withdrawals realize $0
//! capital gains here (the `tax-optimize` dominance proptest injects
//! zero-basis lots to exercise that — but that requires direct log
//! construction, which the binary can't do). The income streams DO
//! realize ordinary income, so US tax is strictly positive. We therefore
//! assert PRESENCE + SIGN invariants (`tax_owed_us > 0`, `ftc_claimed >=
//! 0`, `tax_owed_ca >= 0`) rather than after-tax-wealth dominance; the
//! `dominance_after_tax_wealth.rs` proptest in `tax-optimize` owns the
//! dominance assertion against a lot-bearing fixture.

use serde_json::Value;
use std::path::PathBuf;
use std::process::Command;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn finplan_bin() -> PathBuf {
    // Cargo supplies the executable built for THIS source tree and profile,
    // including custom target directories; an existing release binary may be stale.
    PathBuf::from(env!("CARGO_BIN_EXE_finplan"))
}

fn plan_path() -> PathBuf {
    // Synthetic dual-filer shape-fixture, NOT the real config (ADR 0078): this
    // is CLI-wiring + sign-invariant coverage, so it must not churn when the
    // real household's assumptions change. The fixture sets `tax: tax-aware`
    // and carries SE + T4 income, so US tax stays strictly positive.
    // This seam checks mode selection and tax-summary signs, not a lifetime
    // strategy. Keep the invented income/accounts but bound the lifespan.
    // The full demographic fixture remains available to other tests unchanged.
    static PLAN: std::sync::OnceLock<tempfile::TempDir> = std::sync::OnceLock::new();
    PLAN.get_or_init(|| {
        let directory = tempfile::tempdir().unwrap();
        let source = std::fs::read_to_string(
            workspace_root().join("data/fixtures/dual_filer_household.yaml"),
        )
        .unwrap();
        assert!(source.contains("birth_year: 1985") && source.contains("birth_year: 1987"));
        let short = source
            .replace("birth_year: 1985", "birth_year: 1918")
            .replace("birth_year: 1987", "birth_year: 1919");
        std::fs::write(directory.path().join("plan.yaml"), short).unwrap();
        directory
    })
    .path()
    .join("plan.yaml")
}

fn trial_path() -> PathBuf {
    workspace_root().join("crates/cli/tests/score_goldens/tpaw_minimal.trial.json")
}

fn calibration_path() -> PathBuf {
    if market::SYNTHETIC_DATA {
        workspace_root().join("crates/cli/tests/score_goldens/invented_reference_calibration.toml")
    } else {
        PathBuf::from(
            std::env::var_os("MERRILLFRONT_MARKET_DATA_DIR")
                .expect("Historical validation requires explicit private market inputs"),
        )
        .join("crates/cli/tests/score_goldens/v7_reference_calibration.toml")
    }
}

/// Run `finplan score --sequencer <kind>` and parse the combined JSON.
///
/// No `--initial_wealth`: the tax-on paths project the real multi-account
/// household from the plan log and run() now *rejects* the scalar flag
/// (merrillfront-46x0). The `--sequencer off` pre-tax case below still passes
/// it, since that path requires it.
fn run_sequencer(kind: &str) -> Value {
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args(["--sequencer", kind])
        .output()
        .expect("running finplan binary");
    assert!(
        output.status.success(),
        "finplan exited non-zero for --sequencer {kind}: stderr = {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|e| panic!("parsing finplan stdout as JSON for {kind}: {e}"))
}

fn tax_summary(kind: &str) -> Value {
    let combined = run_sequencer(kind);
    // Combined object: policy_score + tax_summary, no per_path (not requested).
    assert!(
        combined.get("policy_score").is_some(),
        "combined JSON must carry policy_score"
    );
    assert!(
        combined.get("per_path").is_none(),
        "per_path must be absent without --emit_per_path"
    );
    combined
        .get("tax_summary")
        .cloned()
        .expect("tax_summary present when --sequencer is set")
}

#[test]
fn proportional_sequencer_emits_signed_tax_summary() {
    let ts = tax_summary("proportional");
    assert_eq!(ts["sequencer"], "proportional");
    let us = ts["tax_owed_us"].as_f64().expect("tax_owed_us number");
    let ca = ts["tax_owed_ca"].as_f64().expect("tax_owed_ca number");
    let ftc = ts["ftc_claimed"].as_f64().expect("ftc_claimed number");
    // The fixture carries T4 + SE income → strictly positive US tax.
    // Values are NET of the treaty FTC: tax_owed_us == us_paid (savings
    // clause; not reduced), tax_owed_ca == (ca_tax - ftc).max(0).
    assert!(us > 0.0, "tax_owed_us should be > 0; got {us}");
    assert!(ca >= 0.0, "tax_owed_ca should be >= 0; got {ca}");
    assert!(ftc >= 0.0, "ftc_claimed should be >= 0; got {ftc}");
    // Settlement identity. FTC == min(us_tax, ca_tax) per Treaty XXIV.
    // ADR 0045: with the CAD/USD FX seam in place, the CA arm is converted
    // to USD (×pinned_cad_usd() ≈ 0.73) before the treaty settlement. On this
    // fixture that haircut makes the converted CA tax SMALLER than the US
    // tax, so the credit is now CA-bounded (the anticipated flip the prior
    // comment foresaw). The strong equality ftc == us no longer holds; the
    // surviving general invariant is the upper bound ftc <= min(us, ca) <= us.
    assert!(
        ftc <= us + 1.0,
        "FTC is bounded by the smaller (now CA, post-FX) arm, so ftc <= us: \
         ftc_claimed={ftc}, tax_owed_us={us}"
    );
}

#[test]
fn tax_aware_sequencer_emits_signed_tax_summary() {
    let ts = tax_summary("tax-aware");
    assert_eq!(ts["sequencer"], "tax-aware");
    let us = ts["tax_owed_us"].as_f64().expect("tax_owed_us number");
    let ca = ts["tax_owed_ca"].as_f64().expect("tax_owed_ca number");
    let ftc = ts["ftc_claimed"].as_f64().expect("ftc_claimed number");
    assert!(us > 0.0, "tax_owed_us should be > 0; got {us}");
    assert!(ca >= 0.0, "tax_owed_ca should be >= 0; got {ca}");
    assert!(ftc >= 0.0, "ftc_claimed should be >= 0; got {ftc}");
}

#[test]
fn sequencer_off_flag_suppresses_tax() {
    // `--sequencer off` overrides the fixture's `tax: tax-aware`
    // YAML default back to the pre-tax path, which emits a bare policy_score
    // object (the golden shape) with no tax_summary / policy_score wrapper.
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--initial_wealth", "1000000.0"])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args(["--sequencer", "off"])
        .output()
        .expect("running finplan binary");
    assert!(output.status.success(), "finplan exited non-zero");
    let v: Value = serde_json::from_slice(&output.stdout).expect("parse JSON");
    assert!(
        v.get("tax_summary").is_none(),
        "--sequencer off output must not carry tax_summary"
    );
    assert!(
        v.get("policy_score").is_none(),
        "--sequencer off output must be a bare PolicyScore (no policy_score wrapper)"
    );
    // Bare PolicyScore has these fields at the top level.
    assert!(v.get("ess_es").is_some(), "bare PolicyScore has ess_es");
    assert!(v.get("n_paths").is_some(), "bare PolicyScore has n_paths");
}

#[test]
fn yaml_tax_default_applies_without_flag() {
    // The fixture sets `tax: tax-aware`. With no `--sequencer`
    // flag (and no `--initial_wealth`, which the resolved tax-on mode rejects),
    // that YAML default must take effect: the output gains a tax_summary
    // tagged with the treaty-aware sequencer (YAML-default-then-flag-override,
    // the same contract as the hazard switches).
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .output()
        .expect("running finplan binary");
    assert!(
        output.status.success(),
        "finplan exited non-zero: stderr = {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let v: Value = serde_json::from_slice(&output.stdout).expect("parse JSON");
    let ts = v
        .get("tax_summary")
        .expect("the fixture's `tax: tax-aware` must emit a tax_summary with no flag");
    assert_eq!(
        ts["sequencer"], "tax-aware",
        "the YAML default sequencer must be tax-aware"
    );
}

/// merrillfront-46x0: `--initial_wealth` is a no-op on the tax-on paths (they
/// project the real multi-account household from the plan log). Passing it
/// there used to be silently ignored — which produced byte-identical
/// funding-ratio arms and wasted a 3.4 hr box run on 79uu. run() now rejects
/// it. Keyed on the RESOLVED tax mode, so BOTH the YAML `tax:` default and an
/// explicit `--sequencer` are covered.
#[test]
fn initial_wealth_rejected_under_yaml_tax_default() {
    // No `--sequencer`; the fixture plan resolves to `tax: tax-aware`.
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--initial_wealth", "1000000.0"])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .output()
        .expect("running finplan binary");
    assert!(
        !output.status.success(),
        "finplan must reject --initial_wealth when the resolved tax mode is on"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("initial_wealth") && stderr.contains("scale_household.py"),
        "error must name the flag and point to the scale_household.py lever; got: {stderr}"
    );
}

#[test]
fn initial_wealth_rejected_under_explicit_tax_aware() {
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--initial_wealth", "1000000.0"])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args(["--sequencer", "tax-aware"])
        .output()
        .expect("running finplan binary");
    assert!(
        !output.status.success(),
        "finplan must reject --initial_wealth under --sequencer tax-aware"
    );
}

/// The pre-tax path *requires* `--initial_wealth` (it seeds the monolithic
/// `PortfolioState`); omitting it under `--sequencer off` is an error, not a
/// silent default.
#[test]
fn pre_tax_path_requires_initial_wealth() {
    let output = Command::new(finplan_bin())
        .arg("score")
        .args(["--plan", plan_path().to_str().unwrap()])
        .args(["--trial", trial_path().to_str().unwrap()])
        .args(["--calibration_toml", calibration_path().to_str().unwrap()])
        .args(["--sequencer", "off"])
        .output()
        .expect("running finplan binary");
    assert!(
        !output.status.success(),
        "pre-tax path must require --initial_wealth"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("initial_wealth") && stderr.contains("required"),
        "error must say --initial_wealth is required; got: {stderr}"
    );
}
