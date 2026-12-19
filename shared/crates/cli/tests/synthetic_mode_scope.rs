//! A synthetic-data build serves its commands outside demo mode.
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
