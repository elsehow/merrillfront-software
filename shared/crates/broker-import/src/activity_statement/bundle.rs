use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use crate::sha256;

use super::normalize;

const ROLES: &[&str] = &["statement", "holding_dates", "positions", "realized"];

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).with_context(|| format!("reading {}", path.display()))
}

fn relative_path(path: &Path, directory: &Path) -> PathBuf {
    let common = path
        .components()
        .zip(directory.components())
        .take_while(|(left, right)| left == right)
        .count();
    let mut relative = PathBuf::new();
    for _ in directory.components().skip(common) {
        relative.push("..");
    }
    relative.extend(path.components().skip(common));
    relative
}

/// Write schema 1 evidence beside the requested derivatives and publish its manifest last.
pub fn write_bundle(source: &Path, previous: &Path, output: &Path) -> Result<PathBuf> {
    let source = source.canonicalize()?;
    let previous = previous.canonicalize()?;
    let statement = read(&source)?;
    let holding_dates = read(&previous)?;
    let mut report = normalize(&statement, &holding_dates)?;
    let day = report.audit["report_date"]
        .as_str()
        .context("missing report date")?
        .to_owned();

    fs::create_dir_all(output)?;
    let directory = output.canonicalize()?;
    let positions = format!("{day}.positions.csv");
    let realized = format!("{day}.realized_ytd.csv");
    let manifest = format!("{day}.activity.json");
    for name in [&positions, &realized, &manifest] {
        let target = directory.join(name);
        ensure!(
            target != source && target != previous,
            "Activity bundle would overwrite source evidence"
        );
    }
    report.audit["files"] = json!({
        "statement": {"path": relative_path(&source, &directory), "sha256": sha256(&statement)},
        "holding_dates": {"path": relative_path(&previous, &directory), "sha256": sha256(&holding_dates)},
        "positions": {"path": positions, "sha256": sha256(&report.positions)},
        "realized": {"path": realized, "sha256": sha256(&report.realized)},
    });

    let pending = directory.join(format!(".{day}.activity.pending"));
    fs::create_dir(&pending)
        .with_context(|| format!("staging activity evidence in {}", pending.display()))?;
    let result = (|| -> Result<()> {
        fs::write(pending.join(&positions), report.positions)?;
        fs::write(pending.join(&realized), report.realized)?;
        fs::write(
            pending.join(&manifest),
            serde_json::to_string_pretty(&report.audit)? + "\n",
        )?;
        for name in [&positions, &realized, &manifest] {
            fs::rename(pending.join(name), directory.join(name))?;
        }
        Ok(())
    })();
    for name in [&positions, &realized, &manifest] {
        let _ = fs::remove_file(pending.join(name));
    }
    let _ = fs::remove_dir(&pending);
    result?;
    Ok(output.join(manifest))
}

/// Verify all referenced bytes, then compare both derivatives and the audit to replay.
pub fn verify_bundle(path: &Path) -> Result<Value> {
    let audit: Value = serde_json::from_slice(&read(path)?)?;
    ensure!(audit["schema_version"] == 1, "Unsupported activity schema");
    let files = audit["files"]
        .as_object()
        .context("missing activity evidence files")?;
    ensure!(
        files.len() == ROLES.len(),
        "Unsupported activity evidence files"
    );
    let directory = path.parent().context("activity bundle has no directory")?;
    let mut bytes = BTreeMap::new();
    for &role in ROLES {
        let entry = files
            .get(role)
            .with_context(|| format!("missing activity source {role}"))?;
        let source = entry["path"]
            .as_str()
            .context("invalid activity evidence path")?;
        let input = read(&directory.join(source))?;
        ensure!(
            entry["sha256"] == sha256(&input),
            "Activity evidence hash mismatch: {role}"
        );
        bytes.insert(role, input);
    }
    let report = normalize(&bytes["statement"], &bytes["holding_dates"])?;
    ensure!(
        report.positions == bytes["positions"] && report.realized == bytes["realized"],
        "Derived CSV differs from statement normalization"
    );
    let mut expected = report.audit;
    expected["files"] = audit["files"].clone();
    ensure!(
        expected == audit,
        "Activity audit differs from source evidence"
    );
    Ok(audit)
}
