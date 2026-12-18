//! Native asset classification of proposed holdings.
use serde_json::Value;
use std::process::Command;

#[test]
fn proposed_new_holdings_use_native_asset_classes() {
    let output = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .args(["classify-securities", "SHY", "VTI"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let classes: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(classes["SHY"], "Bond");
    assert_ne!(classes["VTI"], "Bond");
}
