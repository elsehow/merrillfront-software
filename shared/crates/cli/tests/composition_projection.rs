//! Provider import -> frozen facts -> native typed projection, invented only.
use rust_decimal::Decimal;
use serde_json::Value;
use std::process::Command;

#[test]
fn frozen_composition_reaches_native_projection_without_live_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let result = Command::new(root.join(".venv/bin/python"))
        .current_dir(&root)
        .env("MERRILLFRONT_MODE", "demo")
        .args(["-m", "tools.demo.composition", "--destination"])
        .arg(temp.path().join("demo"))
        .arg("--binary")
        .arg(env!("CARGO_BIN_EXE_finplan"))
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let p: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(
        p["companies"]["cusip-issuer:123456"]["drift_usd"]
            .as_str()
            .unwrap()
            .parse::<Decimal>()
            .unwrap(),
        Decimal::from(-40)
    );
    assert_eq!(
        p["companies"]["cusip-issuer:654321"]["drift_usd"]
            .as_str()
            .unwrap()
            .parse::<Decimal>()
            .unwrap(),
        Decimal::from(40)
    );
    assert_eq!(p["complete_coverage"], true);
    let receipt: Value =
        serde_json::from_slice(&std::fs::read(temp.path().join("demo/projection.json")).unwrap())
            .unwrap();
    assert_eq!(receipt["recommendation_eligible"], false);
    assert_eq!(p["target_basis"], "published_stock_only_v1");
    assert_eq!(p["complete_published_stock_coverage"], true);
    let exercise: Value =
        serde_json::from_slice(&std::fs::read(temp.path().join("demo/paper.json")).unwrap())
            .unwrap();
    assert_eq!(exercise["recommendation_eligible"], false);
    assert_eq!(exercise["result"]["status"], "proposed");
    assert_eq!(
        exercise["result"]["transfer"]["from_symbol"],
        "INVENTED_FUND"
    );
    assert_eq!(exercise["result"]["transfer"]["to_symbol"], "INVENTED_A");
    assert_eq!(
        exercise["result"]["transfer"]["value_usd"]
            .as_str()
            .unwrap()
            .parse::<Decimal>()
            .unwrap(),
        Decimal::from(50)
    );
    assert_eq!(
        exercise["result"]["objective_after"]
            .as_str()
            .unwrap()
            .parse::<Decimal>()
            .unwrap(),
        Decimal::ZERO
    );
    let report = std::fs::read_to_string(temp.path().join("demo/paper.md")).unwrap();
    assert!(report.contains("No execution capability"));
    assert!(report.contains("Invented zero taxes/costs only"));
    assert_eq!(
        receipt["inputs"]["request"]["composition_id"],
        p["composition_id"]
    );
}
