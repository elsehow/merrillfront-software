//! Integration test for `finplan describe-plan`.

use std::path::PathBuf;
use std::process::Command;

fn finplan_bin() -> PathBuf {
    // Cargo provides CARGO_BIN_EXE_<name> for integration tests in the
    // same crate as the binary; it always points at the binary built
    // for THIS test run (debug under `cargo test`, never stale).
    // Closes the candidate-order bug from merrillfront-e2s.
    PathBuf::from(env!("CARGO_BIN_EXE_finplan"))
}

#[test]
fn describe_plan_emits_horizon_and_aggregates() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let workspace = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf();
    // Synthetic dual-filer shape-fixture, NOT the real config (ADR 0078): this
    // pins describe-plan's output shape + per-currency aggregation, which are
    // properties of the command, not the real household. The fixture
    // deliberately puts CAD in essentials and USD in flex so both currency
    // buckets are exercised.
    let plan_path = workspace.join("data/fixtures/dual_filer_household.yaml");
    assert!(
        plan_path.exists(),
        "fixture {} not found",
        plan_path.display()
    );

    let output = Command::new(finplan_bin())
        .args(["describe-plan", "--plan", plan_path.to_str().unwrap()])
        .output()
        .expect("failed to run finplan");

    assert!(
        output.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let body = String::from_utf8(output.stdout).unwrap();
    let parsed: serde_json::Value = serde_json::from_str(&body).expect("valid JSON");

    let horizon = parsed["horizon_months"].as_u64().expect("horizon_months");
    // Per-currency subtotals (native face value, no FX): essentials are CAD-heavy
    // (CA living/childcare), flex carries the USD US-college premium.
    let ess_usd = parsed["total_essentials_real"]["usd"]
        .as_f64()
        .expect("essentials.usd");
    let ess_cad = parsed["total_essentials_real"]["cad"]
        .as_f64()
        .expect("essentials.cad");
    let flex_usd = parsed["total_flex_target_real"]["usd"]
        .as_f64()
        .expect("flex.usd");
    let flex_cad = parsed["total_flex_target_real"]["cad"]
        .as_f64()
        .expect("flex.cad");

    // Invariants of the command, not magic numbers of a specific household
    // (ADR 0078): a positive horizon and well-formed, non-negative per-currency
    // subtotals. The fixture's two members give a multi-decade horizon.
    assert!(horizon > 0, "horizon must be positive; got {horizon}");
    for (label, v) in [
        ("ess_usd", ess_usd),
        ("ess_cad", ess_cad),
        ("flex_usd", flex_usd),
        ("flex_cad", flex_cad),
    ] {
        assert!(
            v.is_finite() && v >= 0.0,
            "{label} must be finite & >= 0; got {v}"
        );
    }
    // Per-currency aggregation actually splits the buckets: the fixture puts a
    // CAD essential (living) and a USD flex (travel), so each of those buckets
    // is strictly positive while its opposite-currency twin is empty.
    assert!(ess_cad > 0.0, "CAD essential (fixture 'living') present");
    assert!(flex_usd > 0.0, "USD flex (fixture 'travel') present");
}
