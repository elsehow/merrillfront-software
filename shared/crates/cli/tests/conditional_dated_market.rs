//! Real export/worker/cache/comparator transport using synthetic fund history.
use std::process::Command;

#[test]
fn dated_sources_follow_plan_check_and_joint_trade_evaluation() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let result = Command::new("python3")
        .current_dir(root)
        .env("RAYON_NUM_THREADS", "2")
        .args([
            "-m",
            "tools.trades.dated_market_fixture",
            env!("CARGO_BIN_EXE_finplan"),
        ])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
