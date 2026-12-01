//! Plan fingerprint (ADR 0108 §4) — the identity a plan-viewer run is stamped
//! with, and the live value the drift check compares against.
//!
//! The hash is over the plan's **meaning**, not its bytes: the YAML is parsed
//! and re-serialized canonically, so a comment- or whitespace-only edit does
//! not move the fingerprint, while any semantic change (an amount, a priority,
//! a new stream, an `uncertainty:` alternative) does. The plan's referenced
//! input files — the parametric-children template, every account's
//! `lots_file:`, and the sibling descendant template when present — feed the
//! hash as raw bytes: they carry semantics of their own and have no comment
//! layer worth normalizing.
//!
//! Engine/data changes (embedded home-cost tables, code) deliberately do NOT
//! enter the fingerprint — `run.json` carries `git_rev`/binary provenance for
//! that axis (ADR 0108 §2). The fingerprint answers exactly one question: *is
//! the plan the user has on disk the plan this run was generated from?*

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};
use thiserror::Error;

use crate::schema::Plan;

/// Exact expanded scoring inputs and external lot bytes. This retains the
/// scorer's established debug-format identity (versioned by engine hash),
/// separate from the authored plan's presentation-independent fingerprint.
pub fn scoring_inputs_sha256(plan: &Plan, base: &Path) -> Result<String, FingerprintError> {
    let mut lots = std::collections::BTreeMap::new();
    for account in plan.accounts.iter().flatten() {
        if let Some(path) = &account.lots_file {
            lots.insert(
                path,
                format!("{:x}", Sha256::digest(read_bytes(&base.join(path))?)),
            );
        }
    }
    Ok(format!(
        "{:x}",
        Sha256::digest(format!("{plan:?}|{lots:?}").as_bytes())
    ))
}

/// The loader-hardcoded descendant template applied by the synthesized
/// household `descendants:` (see `descendants.rs`); hashed when it exists next
/// to the plan.
const DESCENDANT_TEMPLATE: &str = "descendant_default.yaml";

#[derive(Debug, Error)]
pub enum FingerprintError {
    #[error("reading {path}: {source}")]
    Io {
        path: String,
        source: std::io::Error,
    },
    #[error("yaml parse: {0}")]
    Yaml(#[from] serde_yaml::Error),
    #[error("broker evidence: {0}")]
    BrokerEvidence(String),
}

/// Fingerprint the plan at `path`: `sha256:<hex>` over the canonicalized plan
/// plus its referenced input files (resolved against the plan's directory).
pub fn plan_fingerprint(path: impl AsRef<Path>) -> Result<String, FingerprintError> {
    let path = path.as_ref();
    let text = read(path)?;
    let base = path.parent().unwrap_or(Path::new("."));

    // Canonical form: parse → re-serialize. Comments and formatting drop out;
    // every semantic key (including `uncertainty:`) stays in document order.
    let value: serde_yaml::Value = serde_yaml::from_str(&text)?;
    let canonical = serde_yaml::to_string(&value)?;

    let mut hasher = Sha256::new();
    hasher.update(b"plan\0");
    hasher.update(canonical.as_bytes());

    // Referenced inputs, in a deterministic order. A missing referenced file is
    // an IO error (loud) — a plan that doesn't load must not fingerprint; the
    // optional descendant template is skipped only when absent.
    let plan: Plan = serde_yaml::from_str(&text)?;
    let refs = referenced_files(&plan, base)?;
    for r in &refs {
        let bytes = read_bytes(&base.join(r))?;
        hasher.update(b"\0file:");
        hasher.update(r.as_bytes());
        hasher.update(b"\0");
        hasher.update(&bytes);
    }
    let desc = base.join(DESCENDANT_TEMPLATE);
    if desc.exists() {
        let bytes = read_bytes(&desc)?;
        hasher.update(b"\0file:");
        hasher.update(DESCENDANT_TEMPLATE.as_bytes());
        hasher.update(b"\0");
        hasher.update(&bytes);
    }

    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        write!(hex, "{b:02x}").expect("writing to a String cannot fail");
    }
    Ok(format!("sha256:{hex}"))
}

// Both semantic fingerprints and source provenance use this exact dependency
// discovery. Keeping two lists would allow a referenced report to evade cache
// invalidation even though it affects native admission.
fn referenced_files(plan: &Plan, base: &Path) -> Result<Vec<String>, FingerprintError> {
    let mut refs: Vec<String> = Vec::new();
    if let Some(children) = &plan.children {
        refs.push(children.template.clone());
    }
    for acct in plan.accounts.iter().flatten() {
        if let Some(basis) = &acct.opening_basis_file {
            refs.push(basis.clone());
        }
        if let Some(lots) = &acct.lots_file {
            refs.push(lots.clone());
            // Preserve the public missing-input IO error before inspecting any
            // optional broker evidence attached to that input.
            read_bytes(&base.join(lots))?;
            for input in crate::broker_evidence::inputs(&base.join(lots))
                .map_err(FingerprintError::BrokerEvidence)?
            {
                let canonical_base = base
                    .canonicalize()
                    .map_err(|e| FingerprintError::BrokerEvidence(e.to_string()))?;
                let canonical_input = input
                    .canonicalize()
                    .map_err(|e| FingerprintError::BrokerEvidence(e.to_string()))?;
                let relative = canonical_input.strip_prefix(&canonical_base).map_err(|_| {
                    FingerprintError::BrokerEvidence("Report input escaped plan directory".into())
                })?;
                refs.push(relative.to_string_lossy().to_string());
            }
        }
    }
    refs.sort();
    refs.dedup();
    Ok(refs)
}

/// Raw file closure for dated derived evidence. Missing optional inputs are
/// retained so adding one also invalidates the evidence. This is deliberately
/// stricter than the comment-insensitive semantic plan fingerprint.
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub struct SourceFiles {
    pub files: BTreeMap<PathBuf, String>,
    pub missing: BTreeSet<PathBuf>,
}
impl SourceFiles {
    pub fn include(&mut self, path: &Path) -> Result<(), FingerprintError> {
        let absolute = if path.is_absolute() {
            path.to_path_buf()
        } else {
            std::env::current_dir()
                .map_err(|source| FingerprintError::Io {
                    path: ".".into(),
                    source,
                })?
                .join(path)
        };
        match std::fs::read(&absolute) {
            Ok(bytes) => {
                self.files
                    .insert(absolute, format!("{:x}", Sha256::digest(bytes)));
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                self.missing.insert(absolute);
            }
            Err(source) => {
                return Err(FingerprintError::Io {
                    path: absolute.display().to_string(),
                    source,
                });
            }
        }
        Ok(())
    }
}

pub fn plan_source_files(path: &Path) -> Result<SourceFiles, FingerprintError> {
    let absolute = path.canonicalize().map_err(|source| FingerprintError::Io {
        path: path.display().to_string(),
        source,
    })?;
    let base = absolute.parent().unwrap();
    let plan: Plan = serde_yaml::from_str(&read(&absolute)?)?;
    let mut result = SourceFiles::default();
    result.include(&absolute)?;
    for reference in referenced_files(&plan, base)? {
        let input = base.join(reference);
        read_bytes(&input)?; // Required dependencies must not become optional.
        result.include(&input)?;
    }
    result.include(&base.join(DESCENDANT_TEMPLATE))?;
    Ok(result)
}

fn read(path: &Path) -> Result<String, FingerprintError> {
    std::fs::read_to_string(path).map_err(|source| FingerprintError::Io {
        path: path.display().to_string(),
        source,
    })
}

fn read_bytes(path: &Path) -> Result<Vec<u8>, FingerprintError> {
    std::fs::read(path).map_err(|source| FingerprintError::Io {
        path: path.display().to_string(),
        source,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    // Synthetic plans only (ADR 0078): a minimal schema-valid YAML exercises
    // canonicalization + file-ref hashing without the real household config.
    const MINIMAL: &str = "\
evaluation_date: 2026-01-01
members:
  - { name: a, birth_year: 1990, sex: male }
expenses:
  essential: []
  flexible: []
";

    fn write_tmp(dir: &Path, name: &str, contents: &str) -> std::path::PathBuf {
        let p = dir.join(name);
        std::fs::write(&p, contents).unwrap();
        p
    }

    #[test]
    fn comment_and_whitespace_edits_do_not_move_the_fingerprint() {
        let dir = tempfile::tempdir().unwrap();
        let a = write_tmp(dir.path(), "a.yaml", MINIMAL);
        let commented = format!("# a comment\n{MINIMAL}\n\n# trailing\n");
        let b = write_tmp(dir.path(), "b.yaml", &commented);
        assert_eq!(
            plan_fingerprint(&a).unwrap(),
            plan_fingerprint(&b).unwrap(),
            "comments/whitespace must not read as drift (ADR 0108 §4)"
        );
    }

    #[test]
    fn semantic_edits_move_the_fingerprint() {
        let dir = tempfile::tempdir().unwrap();
        let a = write_tmp(dir.path(), "a.yaml", MINIMAL);
        let edited = MINIMAL.replace("1990", "1991");
        let b = write_tmp(dir.path(), "b.yaml", &edited);
        assert_ne!(plan_fingerprint(&a).unwrap(), plan_fingerprint(&b).unwrap());
    }

    #[test]
    fn retirement_confirmations_invalidate_frozen_plan_identity() {
        let dir = tempfile::tempdir().unwrap();
        let with_facts = format!(
            "{MINIMAL}accounts:\n  - name: Roth\n    owner: a\n    type: roth_ira\n    balance: 100\n    retirement_facts:\n      confirmed_on: 2026-09-08\n      provenance: household_attestation\n      canadian_roth_election_filed: true\n"
        );
        let a = write_tmp(dir.path(), "a.yaml", &with_facts);
        let b = write_tmp(
            dir.path(),
            "b.yaml",
            &with_facts.replace("filed: true", "filed: false"),
        );
        assert_ne!(plan_fingerprint(a).unwrap(), plan_fingerprint(b).unwrap());
    }

    #[test]
    fn referenced_lots_file_bytes_enter_the_hash() {
        let dir = tempfile::tempdir().unwrap();
        let with_lots = format!(
            "{MINIMAL}accounts:\n  - {{ name: T, owner: a, type: taxable, lots_file: lots.csv }}\n"
        );
        write_tmp(dir.path(), "lots.csv", "symbol,qty\nVTI,1\n");
        let p = write_tmp(dir.path(), "p.yaml", &with_lots);
        let h1 = plan_fingerprint(&p).unwrap();
        write_tmp(dir.path(), "lots.csv", "symbol,qty\nVTI,2\n");
        let h2 = plan_fingerprint(&p).unwrap();
        assert_ne!(h1, h2, "a lots edit is a semantic plan change");
    }

    #[test]
    fn missing_referenced_file_is_loud() {
        let dir = tempfile::tempdir().unwrap();
        let with_lots = format!(
            "{MINIMAL}accounts:\n  - {{ name: T, owner: a, type: taxable, lots_file: nope.csv }}\n"
        );
        let p = write_tmp(dir.path(), "p.yaml", &with_lots);
        assert!(matches!(
            plan_fingerprint(&p),
            Err(FingerprintError::Io { .. })
        ));
    }

    #[test]
    fn source_closure_captures_referenced_bytes_and_absent_optional_template() {
        let dir = tempfile::tempdir().unwrap();
        let p = write_tmp(
            dir.path(),
            "p.yaml",
            &format!(
                "{MINIMAL}accounts:\n  - {{name: T, owner: a, type: taxable, lots_file: lots.csv}}\n"
            ),
        );
        let lots = write_tmp(dir.path(), "lots.csv", "symbol,qty\nVTI,1\n");
        let initial = plan_source_files(&p).unwrap();
        assert_eq!(initial.files.len(), 2);
        assert_eq!(
            initial.files[&lots.canonicalize().unwrap()],
            format!("{:x}", Sha256::digest(std::fs::read(&lots).unwrap()))
        );
        let optional = dir.path().canonicalize().unwrap().join(DESCENDANT_TEMPLATE);
        assert!(initial.missing.contains(&optional));
        std::fs::write(&optional, "phases: []\n").unwrap();
        let added = plan_source_files(&p).unwrap();
        assert!(!added.missing.contains(&optional));
        assert!(added.files.contains_key(&optional));
        std::fs::write(&lots, "symbol,qty\nVTI,2\n").unwrap();
        assert_ne!(plan_source_files(&p).unwrap(), added);
        std::fs::remove_file(&lots).unwrap();
        assert!(plan_source_files(&p).is_err());
    }

    #[test]
    fn descendant_template_next_to_the_plan_enters_the_hash() {
        let dir = tempfile::tempdir().unwrap();
        let p = write_tmp(dir.path(), "p.yaml", MINIMAL);
        let h1 = plan_fingerprint(&p).unwrap();
        write_tmp(dir.path(), DESCENDANT_TEMPLATE, "phases: []\n");
        let h2 = plan_fingerprint(&p).unwrap();
        assert_ne!(h1, h2);
    }
}
