//! Retained-score receipts: matching seeds are necessary, but not sufficient,
//! for paired evidence. Reuse the score run manifest and bind it to CSV bytes.

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::io::Read;
use std::path::{Path, PathBuf};

pub fn hash_file(path: &Path) -> Result<String> {
    let mut file = std::fs::File::open(path)
        .with_context(|| format!("reading {} for provenance", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = [0_u8; 65536];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("{:x}", hasher.finalize()))
}

/// Same expanded household and external lot bytes on both sides of the
/// writer/reducer seam. A raw YAML hash alone misses referenced cost changes.
pub fn inputs_sha256(plan: &plan_loader::schema::Plan, base: &Path) -> Result<String> {
    Ok(plan_loader::scoring_inputs_sha256(plan, base)?)
}

pub fn sidecar(csv: &Path) -> PathBuf {
    let mut name = csv.as_os_str().to_owned();
    name.push(".provenance.json");
    PathBuf::from(name)
}

pub fn write(csv: &Path, manifest: &Value, ess_es: f64) -> Result<()> {
    ensure!(
        ess_es.is_finite() && ess_es >= 0.0,
        "invalid essentials score in receipt"
    );
    let mut receipt = manifest.clone();
    receipt["retained_scores"] = json!({"sha256": hash_file(csv)?, "ess_es": ess_es});
    std::fs::write(sidecar(csv), serde_json::to_vec_pretty(&receipt)?)?;
    Ok(())
}

/// Bind a retained trace to the same completed run as its score CSV.
pub fn write_with_trace(
    csv: &Path,
    manifest: &Value,
    ess_es: f64,
    trace: Option<&Path>,
) -> Result<()> {
    let mut manifest = manifest.clone();
    if let Some(trace) = trace {
        manifest["retained_trace"] = json!({"sha256": hash_file(trace)?});
    }
    write(csv, &manifest, ess_es)
}

pub fn check_trace(csv: &Path, trace: &Path) -> Result<()> {
    let receipt: Value = serde_json::from_slice(
        &std::fs::read(sidecar(csv))
            .context("score/trace receipt missing; regenerate both in one completed run")?,
    )?;
    ensure!(
        receipt["schema_version"] == 1,
        "unsupported score/trace receipt"
    );
    ensure!(
        receipt["retained_scores"]["sha256"] == hash_file(csv)?,
        "score CSV does not match receipt"
    );
    ensure!(
        receipt["retained_trace"]["sha256"] == hash_file(trace)?,
        "trace hash missing or mismatched; regenerate scores and trace together"
    );
    Ok(())
}

#[derive(Debug)]
pub struct Evidence {
    pub summary: Value,
}

/// Every compared CSV needs its receipt: without one, nothing establishes that
/// equal seeds name the same scenario, so candidates cannot be compared.
pub fn check(paths: &[&Path]) -> Result<Evidence> {
    let mut verified: Vec<Value> = Vec::new();
    for csv in paths {
        let receipt_path = sidecar(csv);
        let bytes = std::fs::read(&receipt_path).with_context(|| {
            format!(
                "missing/unreadable score receipt {}: re-score; without a receipt the scenarios cannot be verified and no comparison is made",
                receipt_path.display()
            )
        })?;
        let receipt: Value = serde_json::from_slice(&bytes)
            .with_context(|| format!("parsing {}", receipt_path.display()))?;
        ensure!(
            receipt["schema_version"] == 1,
            "unsupported receipt version: {}",
            receipt_path.display()
        );
        for pointer in [
            "/engine/executable_sha256",
            "/household/inputs_sha256",
            "/compatibility/worlds",
            "/compatibility/scoring",
            "/retained_scores/sha256",
            "/retained_scores/ess_es",
        ] {
            ensure!(
                receipt.pointer(pointer).is_some_and(|v| !v.is_null()),
                "receipt {} missing {pointer}; re-score",
                receipt_path.display()
            );
        }
        ensure!(
            receipt["retained_scores"]["sha256"] == hash_file(csv)?,
            "CSV hash mismatch for {}; receipt does not describe these scores",
            csv.display()
        );
        let ess = receipt["retained_scores"]["ess_es"]
            .as_f64()
            .context("receipt essentials score is not a number")?;
        ensure!(
            ess.is_finite() && ess >= 0.0,
            "invalid receipt essentials score"
        );
        if let Some(first) = verified.first() {
            for pointer in [
                "/engine/executable_sha256",
                "/compatibility/worlds",
                "/compatibility/scoring",
            ] {
                ensure!(
                    receipt.pointer(pointer) == first.pointer(pointer),
                    "incompatible score provenance at {pointer} for {}; equal seeds do not establish comparable worlds/scores",
                    csv.display()
                );
            }
            ensure!(
                receipt["household"]["inputs_sha256"] == first["household"]["inputs_sha256"],
                "plan inputs differ for {}; candidates must be scored on the same plan",
                csv.display()
            );
        }
        verified.push(receipt);
    }
    let summary = json!({ "status": "verified" });
    Ok(Evidence { summary })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn receipt() -> Value {
        json!({"schema_version":1, "engine":{"executable_sha256":"engine"},
            "household":{"inputs_sha256":"plan"}, "decision":{"strategy":"a"},
            "compatibility":{"worlds":{"deck":"v7","seeds":[1,2]}, "scoring":{"tax":"on"}}})
    }

    #[test]
    fn equal_seeds_do_not_override_world_or_contract_mismatches() {
        let dir = tempfile::tempdir().unwrap();
        let a = dir.path().join("a.csv");
        let b = dir.path().join("b.csv");
        for p in [&a, &b] {
            std::fs::write(p, "seed\n1\n2\n").unwrap();
        }
        let mut changed = receipt();
        write(&a, &receipt(), 0.0).unwrap();
        changed["decision"]["strategy"] = json!("b");
        write(&b, &changed, 1.0).unwrap();
        let paths = [a.as_path(), b.as_path()];
        assert_eq!(check(&paths).unwrap().summary["status"], "verified");
        changed["compatibility"]["worlds"]["deck"] = json!("global");
        write(&b, &changed, 1.0).unwrap();
        assert!(
            check(&paths)
                .unwrap_err()
                .to_string()
                .contains("/compatibility/worlds")
        );
        changed = receipt();
        changed["household"]["inputs_sha256"] = json!("alternative");
        write(&b, &changed, 1.0).unwrap();
        assert!(check(&paths).is_err());
        write(&b, &receipt(), 1.0).unwrap();
        assert!(check(&paths).is_ok());
        std::fs::write(&b, "seed\n1\n3\n").unwrap();
        assert!(check(&paths).is_err());
        std::fs::remove_file(sidecar(&b)).unwrap();
        assert!(check(&paths).is_err());
    }

    #[test]
    fn scores_without_a_receipt_are_never_compared() {
        let dir = tempfile::tempdir().unwrap();
        let a = dir.path().join("a.csv");
        let b = dir.path().join("b.csv");
        for p in [&a, &b] {
            std::fs::write(p, "seed\n1\n2\n").unwrap();
        }
        let mut stated = receipt();
        stated["compatibility"]["scoring"]["tail_alpha"] = json!(0.25);
        write(&a, &stated, 0.0).unwrap();
        write(&b, &stated, 0.0).unwrap();
        let paths = [a.as_path(), b.as_path()];
        let evidence = check(&paths).unwrap();
        assert_eq!(evidence.summary["status"], "verified");
        std::fs::remove_file(sidecar(&b)).unwrap();
        let error = check(&paths).unwrap_err().to_string();
        assert!(error.contains("no comparison is made"), "{error}");
    }
}
