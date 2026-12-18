//! A synthetic-data build serves data-independent rebalance commands outside
//! demo mode, and still refuses commands that use embedded market history.
use std::process::Command;

fn finplan(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args(args)
        .env_remove("MERRILLFRONT_MODE")
        .output()
        .unwrap()
}

#[test]
fn classification_runs_without_demo_mode() {
    let output = finplan(&["classify-securities", "VT", "BSV"]);
    assert!(output.status.success(), "{:?}", output.stderr);
}

#[test]
fn market_history_commands_still_require_demo_mode_in_synthetic_builds() {
    let output = finplan(&["plan-view", "--plan", "missing-plan.yaml"]);
    if market::SYNTHETIC_DATA || home_cost::SYNTHETIC_DATA {
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("requires MERRILLFRONT_MODE=demo")
        );
    } else {
        assert!(
            !String::from_utf8_lossy(&output.stderr).contains("requires MERRILLFRONT_MODE=demo")
        );
    }
}
