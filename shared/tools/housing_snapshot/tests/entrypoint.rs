#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::process::Command;

const CAPTURE: &str = env!("CARGO_BIN_EXE_mf-capture-housing");

#[test]
fn live_requires_destination_before_starting_any_transport() {
    let scratch = tempfile::tempdir().unwrap();
    let output = Command::new(CAPTURE)
        .env_clear()
        .env("PATH", scratch.path())
        .env("HOUSKI_API_KEY", "invented")
        .args(["--live", "--output", "relative"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("absolute --output directory"));
}

#[test]
fn quote_sends_the_key_by_stdin_and_redacts_a_provider_error() {
    let scratch = tempfile::tempdir().unwrap();
    let curl = scratch.path().join("curl");
    fs::write(
        &curl,
        r#"#!/bin/sh
set -eu
test -z "${HOUSKI_API_KEY-}"
case "$*" in *invented-key*) exit 12 ;; esac
/bin/cat > "$CAPTURE_REQUEST"
printf '{"error":"invented-key was denied"}\n402'
"#,
    )
    .unwrap();
    fs::set_permissions(&curl, fs::Permissions::from_mode(0o700)).unwrap();
    let request = scratch.path().join("request");
    let output = Command::new(CAPTURE)
        .env_clear()
        .env("PATH", scratch.path())
        .env("HOUSKI_API_KEY", "invented-key")
        .env("CAPTURE_REQUEST", &request)
        .output()
        .unwrap();
    assert!(!output.status.success());
    let request = fs::read_to_string(request).unwrap();
    assert!(request.contains("price_quote=true"));
    assert!(request.contains("api_key=invented-key"));
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("[redacted] was denied"));
    assert!(!error.contains("invented-key"));
}
