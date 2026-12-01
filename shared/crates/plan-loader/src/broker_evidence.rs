//! Integrity of private read models from the single Python Flex importer.
//! No XML parsing or broker reconciliation is duplicated here (ADR 0136).
use std::path::{Path, PathBuf};

use serde::Deserialize;
use sha2::{Digest, Sha256};

#[derive(Deserialize)]
struct FileEvidence {
    path: String,
    sha256: String,
}

#[derive(Deserialize)]
struct Manifest {
    schema_version: u32,
    source_format: String,
    report_date: String,
    base_currency: String,
    files: std::collections::BTreeMap<String, FileEvidence>,
}

/// Return the fingerprint inputs after checking the imported bundle's hashes.
/// Legacy standalone CSVs remain readable for historical plans and fixtures.
pub(crate) fn inputs(positions: &Path) -> Result<Vec<PathBuf>, String> {
    let raw = std::fs::read_to_string(positions).map_err(|e| e.to_string())?;
    let mut reader = csv::ReaderBuilder::new()
        .has_headers(false)
        .flexible(true)
        .from_reader(raw.as_bytes());
    let mut schema_index = None;
    let mut derived = false;
    for record in reader.records() {
        let record = record.map_err(|e| e.to_string())?;
        if record.get(0) == Some("Symbol") {
            schema_index = record.iter().position(|v| v == "ActivitySchemaVersion");
        } else if let Some(index) = schema_index {
            derived = record.get(index) == Some("2");
            break;
        }
    }
    let private_bundle = positions
        .components()
        .any(|c| c.as_os_str() == "broker_reports");
    if !derived && !private_bundle {
        return Ok(vec![]);
    }
    let name = positions
        .file_name()
        .and_then(|v| v.to_str())
        .ok_or("Invalid positions filename")?;
    let date = name
        .strip_suffix(".positions.csv")
        .ok_or("Expected dated positions derivative")?;
    let manifest_path = positions.with_file_name(format!("{date}.activity.json"));
    let manifest: Manifest = serde_json::from_slice(
        &std::fs::read(&manifest_path).map_err(|e| format!("Broker evidence missing: {e}"))?,
    )
    .map_err(|e| format!("Invalid broker evidence: {e}"))?;
    if manifest.schema_version != 2
        || manifest.source_format != "ibkr-flex-xml"
        || manifest.base_currency != "USD"
        || manifest.report_date != date
        || manifest
            .files
            .keys()
            .map(String::as_str)
            .collect::<Vec<_>>()
            != ["positions", "realized", "statement"]
    {
        return Err("Unsupported/misdated broker evidence".into());
    }
    let base = positions
        .parent()
        .ok_or("Missing report directory")?
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let mut paths = vec![manifest_path];
    for (kind, entry) in manifest.files {
        let path = base
            .join(&entry.path)
            .canonicalize()
            .map_err(|e| e.to_string())?;
        if path.parent() != Some(base.as_path()) {
            return Err("Broker source escaped its private bundle".into());
        }
        if (kind == "positions" && path.file_name() != positions.file_name())
            || (kind == "realized" && entry.path != format!("{date}.realized_ytd.csv"))
        {
            return Err("Broker evidence points to different derivatives".into());
        }
        let hash = format!(
            "{:x}",
            Sha256::digest(std::fs::read(&path).map_err(|e| e.to_string())?)
        );
        if hash != entry.sha256 {
            return Err(format!(
                "Broker {kind} changed; reimport the XML in Merrillfront"
            ));
        }
        paths.push(path);
    }
    Ok(paths)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_derivatives_require_evidence_even_if_marker_is_removed() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path().join("broker_reports");
        std::fs::create_dir(&dir).unwrap();
        let p = dir.join("2026-10-02.positions.csv");
        std::fs::write(&p, "Symbol,Quantity\nVTI,1\n").unwrap();
        assert!(inputs(&p).unwrap_err().contains("evidence missing"));
    }

    #[test]
    fn changed_xml_invalidates_the_selected_positions() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path();
        let p = dir.join("2026-10-02.positions.csv");
        let names = [
            ("positions", "2026-10-02.positions.csv"),
            ("realized", "2026-10-02.realized_ytd.csv"),
            ("statement", "source.xml"),
        ];
        let mut files = serde_json::Map::new();
        for (kind, name) in names {
            let data = if kind == "positions" {
                "Symbol,ActivitySchemaVersion\nVTI,2\n"
            } else {
                "synthetic"
            };
            std::fs::write(dir.join(name), data).unwrap();
            files.insert(
                kind.into(),
                serde_json::json!({"path": name,
                "sha256": format!("{:x}", Sha256::digest(data.as_bytes()))}),
            );
        }
        let manifest = serde_json::json!({"schema_version": 2, "source_format": "ibkr-flex-xml",
            "report_date": "2026-10-02", "base_currency": "USD", "files": files});
        std::fs::write(dir.join("2026-10-02.activity.json"), manifest.to_string()).unwrap();
        assert_eq!(inputs(&p).unwrap().len(), 4);
        std::fs::write(dir.join("source.xml"), "changed").unwrap();
        assert!(inputs(&p).unwrap_err().contains("statement changed"));
    }
}
