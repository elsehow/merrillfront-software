//! Transport validation for a completed reference. Adoption belongs to scoring.

use std::fs;
use std::io::ErrorKind;
use std::path::Path;

use anyhow::{Context, Result, bail, ensure};
use clap::ValueEnum;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::{hash, text};

#[derive(Clone, Copy, ValueEnum)]
pub enum Operation {
    Retain,
    Embed,
    Validate,
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn identity(completed: &Value) -> Result<&str> {
    let identity = completed["input_sha256"].as_str().filter(|s| {
        s.len() == 64
            && s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    });
    identity.context("Invalid retained reference identity")
}

fn validate(artifact: &Value, completed: &Value) -> Result<()> {
    let binding = identity(completed)?;
    let raw = artifact["observations_json"].as_str();
    let months = completed["months"].as_u64();
    ensure!(
        artifact.as_object().is_some_and(|fields| fields.len() == 4)
            && artifact["schema_version"] == 1
            && artifact["kind"] == "conditional_accounted_reference"
            && artifact["receipt"] == *completed
            && completed["reference_worlds_generated"] == 1
            && completed["scoring_futures_used"] == false
            && raw.is_some()
            && months.is_some(),
        "Retained reference differs from the completed native receipt"
    );
    let raw = raw.unwrap();
    ensure!(
        completed["observation_sha256"] == sha(raw.as_bytes()),
        "Retained native reference observation hash differs"
    );
    let observations: Value =
        serde_json::from_str(raw).context("Invalid retained native reference observation JSON")?;
    ensure!(
        observations["binding"] == binding
            && observations["months"]
                .as_array()
                .is_some_and(|rows| !rows.is_empty() && Some(rows.len() as u64) == months),
        "Retained native reference binding or horizon differs"
    );
    Ok(())
}

fn retained(directory: &Path, completed: &Value, required: bool) -> Result<Value> {
    if completed.is_null() {
        ensure!(
            !required,
            "The recommendation requires its captured native reference"
        );
        return Ok(Value::Null);
    }
    let identity = identity(completed)?;
    let root = directory.canonicalize()?;
    let audit = root.join("audit/accounted-references");
    let candidate = audit.join(format!("{identity}.json"));
    let path = match candidate.canonicalize() {
        Ok(path) => path,
        Err(error) if error.kind() == ErrorKind::NotFound => {
            for ancestor in [audit.as_path(), &root.join("audit")] {
                if let Ok(resolved) = ancestor.canonicalize() {
                    ensure!(
                        resolved.starts_with(&root),
                        "Retained native reference is outside its audit directory"
                    );
                }
            }
            ensure!(
                !required,
                "Captured native reference observations are missing"
            );
            return Ok(Value::Null);
        }
        Err(error) => return Err(error).context("locating retained native reference"),
    };
    ensure!(
        path.starts_with(&root),
        "Retained native reference is outside its audit directory"
    );
    let raw = fs::read(&path)?;
    let artifact =
        serde_json::from_slice(&raw).context("Invalid retained native reference artifact")?;
    validate(&artifact, completed)?;
    let sha256 = sha(&raw);
    ensure!(
        hash(&path)? == sha256 && candidate.canonicalize()? == path,
        "Retained native reference changed while reading"
    );
    Ok(json!({"path":path,"sha256":sha256,"input_sha256":identity,
        "observation_sha256":completed["observation_sha256"],"months":completed["months"]}))
}

fn embedded(descriptor: &Value) -> Result<Value> {
    let raw = fs::read(text(descriptor, "path")?)?;
    ensure!(
        descriptor["sha256"] == sha(&raw),
        "Retained native reference artifact changed"
    );
    let artifact: Value =
        serde_json::from_slice(&raw).context("Invalid retained native reference artifact")?;
    let completed = &artifact["receipt"];
    validate(&artifact, completed)?;
    ensure!(
        ["input_sha256", "observation_sha256", "months"]
            .into_iter()
            .all(|key| descriptor[key] == completed[key]),
        "Retained native reference differs from its descriptor"
    );
    Ok(artifact)
}

pub fn execute(operation: Operation, input: Value) -> Result<Value> {
    match operation {
        Operation::Retain => {
            let Some(required) = input["required"].as_bool() else {
                bail!("Missing retained reference requirement")
            };
            retained(
                Path::new(text(&input, "directory")?),
                &input["completed"],
                required,
            )
        }
        Operation::Embed => embedded(&input),
        Operation::Validate => {
            validate(&input["artifact"], &input["completed"])?;
            Ok(Value::Null)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(directory: &Path) -> (std::path::PathBuf, Value, Value) {
        let binding = "a".repeat(64);
        let raw = format!(r#"{{"binding":"{binding}","months":[{{"source":0,"data":{{}}}}]}}"#);
        let completed = json!({"input_sha256":binding,"months":1,"reference_worlds_generated":1,
            "scoring_futures_used":false,"observation_sha256":sha(raw.as_bytes())});
        let artifact = json!({"schema_version":1,"kind":"conditional_accounted_reference",
            "receipt":completed,"observations_json":raw});
        let path = directory
            .join("audit/accounted-references")
            .join(format!("{binding}.json"));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, serde_json::to_vec(&artifact).unwrap()).unwrap();
        (path, completed, artifact)
    }

    #[test]
    fn verifies_and_embeds_exact_observation_text() {
        let temp = tempfile::tempdir().unwrap();
        let (path, completed, artifact) = fixture(temp.path());
        let descriptor = retained(temp.path(), &completed, true).unwrap();
        assert_eq!(descriptor["path"], json!(path.canonicalize().unwrap()));
        assert_eq!(
            descriptor["observation_sha256"],
            completed["observation_sha256"]
        );
        assert_eq!(descriptor.as_object().unwrap().len(), 5);
        let mut wrong = descriptor.clone();
        wrong["months"] = json!(2);
        assert!(
            embedded(&wrong)
                .unwrap_err()
                .to_string()
                .contains("descriptor")
        );
        let copied = embedded(&descriptor).unwrap();
        assert_eq!(copied, artifact);
        fs::write(&path, format!("{artifact} ")).unwrap();
        assert!(
            embedded(&descriptor)
                .unwrap_err()
                .to_string()
                .contains("artifact changed")
        );
        fs::remove_file(path).unwrap();
        validate(&copied, &completed).unwrap();
        assert!(retained(temp.path(), &completed, false).unwrap().is_null());
        assert!(
            retained(temp.path(), &completed, true)
                .unwrap_err()
                .to_string()
                .contains("missing")
        );
        assert!(
            retained(temp.path(), &Value::Null, true)
                .unwrap_err()
                .to_string()
                .contains("requires its captured")
        );
    }

    #[test]
    fn refuses_changed_receipts_raw_bytes_horizons_and_bindings() {
        let temp = tempfile::tempdir().unwrap();
        let (_, receipt, artifact) = fixture(temp.path());
        for mutation in ["observation", "receipt", "extra", "horizon", "binding"] {
            let mut completed = receipt.clone();
            let mut packet = artifact.clone();
            match mutation {
                "observation" => {
                    packet["observations_json"] = json!(format!(
                        "{} ",
                        packet["observations_json"].as_str().unwrap()
                    ))
                }
                "receipt" => packet["receipt"]["reference_worlds_generated"] = json!(0),
                "extra" => packet["adopted"] = json!(true),
                _ => {
                    let mut raw: Value =
                        serde_json::from_str(packet["observations_json"].as_str().unwrap())
                            .unwrap();
                    if mutation == "horizon" {
                        raw["months"] = json!([]);
                    } else {
                        raw["binding"] = json!("c".repeat(64));
                    }
                    let raw = raw.to_string();
                    completed["observation_sha256"] = json!(sha(raw.as_bytes()));
                    packet["observations_json"] = json!(raw);
                    packet["receipt"] = completed.clone();
                }
            }
            assert!(
                validate(&packet, &completed)
                    .unwrap_err()
                    .to_string()
                    .contains("reference"),
                "{mutation}"
            );
        }
    }
}
