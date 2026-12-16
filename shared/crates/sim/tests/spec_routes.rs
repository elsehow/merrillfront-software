//! Review new direct dependencies on the two translated Rust crates.
//! This is an ownership boundary, not a call graph or a proof of the callers.
use serde_json::Value;
use std::process::Command;

#[test]
fn shared_workspace_clients_of_the_translated_crates() {
    // Ask Cargo so renamed dependencies, target-specific clients and a move
    // from a comparison test into production are visible.
    let metadata = Command::new(env!("CARGO"))
        .args([
            "metadata",
            "--locked",
            "--offline",
            "--format-version=1",
            "--no-deps",
        ])
        .output()
        .unwrap();
    assert!(
        metadata.status.success(),
        "{}",
        String::from_utf8_lossy(&metadata.stderr)
    );
    let graph: Value = serde_json::from_slice(&metadata.stdout).unwrap();
    let mut clients = Vec::new();
    for package in graph["packages"].as_array().unwrap() {
        for dep in package["dependencies"].as_array().unwrap() {
            let name = dep["name"].as_str().unwrap();
            if matches!(name, "books" | "taxes") {
                let kind = dep["kind"].as_str().unwrap_or("normal");
                clients.push((name, package["name"].as_str().unwrap(), kind));
            }
        }
    }
    clients.sort_unstable();
    assert_eq!(
        clients,
        [
            ("books", "cli", "dev"),          // independent opening-trade comparison
            ("books", "portfolio", "normal"), // represented holdings
            ("books", "rebalance", "normal"), // verification of proposed trades
            ("books", "sim", "normal"),       // portfolio_state, not the scheduled Book
            ("books", "tax", "normal"),       // currency and proportional basis
            ("books", "tax-optimize", "dev"), // independent lot comparison
            ("taxes", "tax", "normal"),       // annual engine and evidence adapters
        ],
        "Review the new client and its proof boundary in shared/spec/README.md"
    );
}
