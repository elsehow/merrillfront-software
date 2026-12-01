//! A prepared study freezes the same calibration that its engine uses.
use std::process::Command;

#[test]
fn exports_compiled_calibration_without_checkout_inputs() {
    let scratch = tempfile::tempdir().unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_finplan"))
        .arg("export-calibration")
        .env("MERRILLFRONT_MODE", "demo")
        .current_dir(scratch.path())
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output.stderr);
    assert_eq!(output.stdout, market::calibration::EMBEDDED_TOML.as_bytes());
    market::calibration::Calibration::set_override_from_toml(
        std::str::from_utf8(&output.stdout).unwrap(),
    )
    .unwrap();
    assert_eq!(
        market::calibration::Calibration::active().expected_annual_stocks,
        market::calibration::Calibration::snapshot_pinned().expected_annual_stocks
    );
}
