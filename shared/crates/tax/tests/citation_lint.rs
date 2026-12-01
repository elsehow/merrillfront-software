//! Statutory citation lint — every `pub fn` in tax/us/, tax/ca/,
//! tax/treaty/ must cite its statutory authority in its doc-comment.
//! Self-documenting + drift-resistant.

use std::fs;
use std::path::{Path, PathBuf};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn rust_sources(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return out;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            out.extend(rust_sources(&p));
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            out.push(p);
        }
    }
    out
}

/// For each `pub fn` in the given subtree, verify the preceding
/// doc-comment block contains at least one of the cite patterns.
fn check_citations(subtree: &Path, citations: &[&str]) -> Vec<String> {
    let mut violations = Vec::new();
    for path in rust_sources(subtree) {
        let Ok(src) = fs::read_to_string(&path) else {
            continue;
        };
        let mut doc = String::new();
        for line in src.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with("///") || trimmed.starts_with("//!") {
                doc.push_str(line);
                doc.push('\n');
            } else if trimmed.starts_with("#[") || trimmed.starts_with("#!") {
                // Attributes between doc and fn — preserve doc.
            } else if trimmed.starts_with("pub fn") && !trimmed.contains("test") {
                let has_cite = citations.iter().any(|c| doc.contains(c));
                if !has_cite {
                    violations.push(format!(
                        "{}: pub fn missing citation ({}) in doc-comment:\n    {}",
                        path.strip_prefix(workspace_root())
                            .unwrap_or(&path)
                            .display(),
                        citations.join(" or "),
                        trimmed.trim_end(),
                    ));
                }
                doc.clear();
            } else if !trimmed.is_empty() {
                doc.clear();
            }
        }
    }
    violations
}

#[test]
fn us_functions_cite_irc() {
    let dir = workspace_root().join("crates/tax/src/us");
    let v = check_citations(&dir, &["IRC §", "IRC \u{00a7}"]);
    assert!(v.is_empty(), "US citation violations:\n{}", v.join("\n"));
}

#[test]
fn ca_functions_cite_ita() {
    let dir = workspace_root().join("crates/tax/src/ca");
    let v = check_citations(&dir, &["ITA §", "ITA \u{00a7}"]);
    assert!(v.is_empty(), "CA citation violations:\n{}", v.join("\n"));
}

#[test]
fn treaty_functions_cite_article() {
    let dir = workspace_root().join("crates/tax/src/treaty");
    let v = check_citations(
        &dir,
        &[
            "Article XVIII",
            "Article XXIV",
            "Article XXIX",
            "Article XXVII",
        ],
    );
    assert!(
        v.is_empty(),
        "Treaty citation violations:\n{}",
        v.join("\n")
    );
}
