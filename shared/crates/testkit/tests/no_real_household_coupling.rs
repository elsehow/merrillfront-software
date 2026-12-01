//! Development tests and runtime code cannot discover private checkout inputs.
//! Explicit private validation lives outside the development gate.

use std::path::{Path, PathBuf};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent() // crates/
        .and_then(|p| p.parent()) // workspace root
        .expect("workspace root")
        .to_path_buf()
}

const NEEDLES: &[&str] = &["config/household.yaml", "config/descendant_default.yaml"];

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if name == "target" {
                continue;
            }
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

/// True if the file loads the real config in CODE (ignoring comments) — a line
/// that contains a private checkout path and is not a line comment.
fn loads_real_config(path: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(path) else {
        return false;
    };
    text.lines().any(|line| {
        let trimmed = line.trim_start();
        !trimmed.starts_with("//") && NEEDLES.iter().any(|needle| line.contains(needle))
    })
}

#[test]
fn no_rust_runtime_or_test_discovers_private_checkout_files() {
    let root = workspace_root();
    let mut files = Vec::new();
    collect_rs_files(&root.join("crates"), &mut files);

    let mut offenders = Vec::new();
    for file in &files {
        let rel = file
            .strip_prefix(&root)
            .unwrap_or(file)
            .to_string_lossy()
            .replace('\\', "/");

        // The guardrail itself names the needle in code; never flag it.
        if rel.ends_with("no_real_household_coupling.rs") {
            continue;
        }
        if loads_real_config(file) {
            offenders.push(rel);
        }
    }
    offenders.sort();

    assert!(
        offenders.is_empty(),
        "Private checkout lookup in development code. Use an explicit input or invented fixture:\n  {}",
        offenders.join("\n  ")
    );
}
