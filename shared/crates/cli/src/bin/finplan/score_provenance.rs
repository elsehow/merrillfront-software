//! Retained-score receipts: matching seeds are necessary, but not sufficient,
//! for paired evidence. Reuse the score run manifest and bind it to CSV bytes.

use anyhow::{Context, Result, ensure};
use plan_loader::schema::GoalSpec;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::{Path, PathBuf};

#[derive(clap::Args, Default)]
pub struct ComparisonOptions {
    /// Allow older CSVs without receipts; label the comparison exploratory.
    /// Existing receipts must still pass all integrity/compatibility checks.
    #[arg(long)]
    pub allow_unverified: bool,
    /// Compare declared plan alternatives on compatible worlds and goal units.
    /// Strategy/parameter changes alone never require this flag.
    #[arg(long)]
    pub allow_plan_differences: bool,
}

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

/// Debug representations are deliberately versioned by the executable hash.
/// Priority/JND and display text can be changed in an offline re-ranking;
/// unit parameters, bindings, and the ownership overlay cannot.
pub fn goal_contracts(goals: &[GoalSpec]) -> BTreeMap<String, String> {
    goals
        .iter()
        .map(|g| {
            (
                g.id.clone(),
                format!("{:?}|{:?}|{:?}", g.unit, g.binds, g.grade_own),
            )
        })
        .collect()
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
    /// Gate scores belong to the exact CSV, unlike an unbound sibling JSON.
    pub ess_es: Vec<Option<f64>>,
}

pub fn check(paths: &[&Path], goals: &[GoalSpec], options: &ComparisonOptions) -> Result<Evidence> {
    let expected_goals = serde_json::to_value(goal_contracts(goals))?;
    let mut verified: Vec<Value> = Vec::new();
    let mut ess_es = Vec::new();
    let mut missing = Vec::new();
    for csv in paths {
        let receipt_path = sidecar(csv);
        let bytes = match std::fs::read(&receipt_path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && options.allow_unverified => {
                missing.push(csv.display().to_string());
                ess_es.push(None);
                continue;
            }
            Err(e) => return Err(e).with_context(|| format!(
                "missing/unreadable score receipt {}: re-score, or use --allow-unverified for an explicitly exploratory comparison", receipt_path.display())),
        };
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
            "/compatibility/goals",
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
        ensure!(
            receipt["compatibility"]["goals"] == expected_goals,
            "goal units/bindings differ from --plan for {}; retained grades cannot be reinterpreted",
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
                "/compatibility/goals",
            ] {
                ensure!(
                    receipt.pointer(pointer) == first.pointer(pointer),
                    "incompatible score provenance at {pointer} for {}; equal seeds do not establish comparable worlds/scores",
                    csv.display()
                );
            }
            if !options.allow_plan_differences {
                ensure!(
                    receipt["household"]["inputs_sha256"] == first["household"]["inputs_sha256"],
                    "plan inputs differ for {}; declare intentional alternatives with --allow-plan-differences",
                    csv.display()
                );
            }
        }
        ess_es.push(Some(ess));
        verified.push(receipt);
    }
    let summary = json!({
        "status": if missing.is_empty() {"verified"} else {"exploratory_unverified"},
        "unverified_inputs": missing,
        "plan_alternatives_declared": options.allow_plan_differences,
    });
    if !missing.is_empty() {
        eprintln!(
            "WARNING: exploratory comparison — missing score provenance; common random worlds are unverified"
        );
    }
    Ok(Evidence { summary, ess_es })
}

/// Called only after `check` verifies the retained files and compatible worlds.
/// Exact action equality plus the same starting facts and continuation is a
/// structural identity. Sampled equality or fully funded scores are insufficient.
pub fn identical_opening_interventions(a: &Path, b: &Path) -> Result<bool> {
    let read =
        |p: &Path| -> Result<Value> { Ok(serde_json::from_slice(&std::fs::read(sidecar(p))?)?) };
    let (mut a, mut b) = (read(a)?, read(b)?);
    let hashes = [
        a.pointer("/decision/opening_trade/intervention_sha256"),
        b.pointer("/decision/opening_trade/intervention_sha256"),
    ];
    if hashes[0]
        .and_then(Value::as_str)
        .is_none_or(|s| s.len() != 64)
        || hashes[0] != hashes[1]
    {
        return Ok(false);
    }
    for v in [&mut a, &mut b] {
        v["decision"]
            .as_object_mut()
            .context("missing decision manifest")?
            .remove("opening_trade");
    }
    Ok(a["engine"] == b["engine"]
        && a["household"] == b["household"]
        && a["compatibility"] == b["compatibility"]
        && a["decision"] == b["decision"])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn receipt() -> Value {
        json!({"schema_version":1, "engine":{"executable_sha256":"engine"},
            "household":{"inputs_sha256":"plan"}, "decision":{"strategy":"a"},
            "compatibility":{"worlds":{"deck":"v7","seeds":[1,2]}, "scoring":{"tax":"on"}, "goals":{}}})
    }

    #[test]
    fn identity_requires_same_actions_facts_and_continuation() {
        let dir = tempfile::tempdir().unwrap();
        let a = dir.path().join("a.csv");
        let b = dir.path().join("b.csv");
        for p in [&a, &b] {
            std::fs::write(p, "seed\n1\n2\n").unwrap();
        }
        let mut original = receipt();
        original["decision"]["opening_trade"] =
            json!({"intervention_sha256":"a".repeat(64),"candidate":"a"});
        write(&a, &original, 0.0).unwrap();
        let mut renamed = original.clone();
        renamed["decision"]["opening_trade"]["candidate"] = json!("b");
        write(&b, &renamed, 0.0).unwrap();
        assert!(identical_opening_interventions(&a, &b).unwrap());
        for (pointer, value) in [
            (
                "/decision/opening_trade/intervention_sha256",
                json!("b".repeat(64)),
            ),
            ("/household/inputs_sha256", json!("different")),
            ("/decision/strategy", json!("different")),
            ("/compatibility/worlds/deck", json!("different")),
        ] {
            let mut changed = renamed.clone();
            *changed.pointer_mut(pointer).unwrap() = value;
            write(&b, &changed, 0.0).unwrap();
            assert!(!identical_opening_interventions(&a, &b).unwrap());
        }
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
        assert_eq!(
            check(&paths, &[], &ComparisonOptions::default())
                .unwrap()
                .summary["status"],
            "verified"
        );
        changed["compatibility"]["worlds"]["deck"] = json!("global");
        write(&b, &changed, 1.0).unwrap();
        assert!(
            check(&paths, &[], &ComparisonOptions::default())
                .unwrap_err()
                .to_string()
                .contains("/compatibility/worlds")
        );
        changed = receipt();
        changed["compatibility"]["goals"] = json!({"college":"new bindings"});
        write(&b, &changed, 1.0).unwrap();
        assert!(check(&paths, &[], &ComparisonOptions::default()).is_err());
        changed = receipt();
        changed["household"]["inputs_sha256"] = json!("alternative");
        write(&b, &changed, 1.0).unwrap();
        assert!(check(&paths, &[], &ComparisonOptions::default()).is_err());
        let opts = ComparisonOptions {
            allow_plan_differences: true,
            ..Default::default()
        };
        assert!(check(&paths, &[], &opts).is_ok());
        std::fs::write(&b, "seed\n1\n3\n").unwrap();
        assert!(check(&paths, &[], &opts).is_err());
        std::fs::remove_file(sidecar(&b)).unwrap();
        assert!(check(&paths, &[], &opts).is_err());
        let opts = ComparisonOptions {
            allow_unverified: true,
            ..opts
        };
        assert_eq!(
            check(&paths, &[], &opts).unwrap().summary["status"],
            "exploratory_unverified"
        );
    }
}
