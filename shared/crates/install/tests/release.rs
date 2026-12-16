//! Integrity and explicit selection on independently invented installations.

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const COMPONENTS: [&str; 2] = ["shared", "broker"];
const EXECUTABLES: [&str; 5] = [
    "bin/finplan",
    "bin/finplan-tax",
    "bin/finplan-tpaw-preview",
    "shared/.venv/bin/python",
    "broker/.venv/bin/python",
];
const PLAN: &str = "invented: true\n";

fn digest(path: &Path) -> String {
    format!("{:x}", Sha256::digest(fs::read(path).unwrap()))
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn write_json(path: &Path, value: &Value) {
    fs::write(path, serde_json::to_vec(value).unwrap()).unwrap();
}

fn chmod(path: &Path, mode: u32) {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
}

struct Scratch {
    _temp: tempfile::TempDir,
    base: PathBuf,
}

impl Scratch {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        let base = temp.path().canonicalize().unwrap();
        Self { _temp: temp, base }
    }

    fn installation(&self, name: &str) -> PathBuf {
        let root = self.base.join(name);
        for component in COMPONENTS {
            let dir = root.join(component);
            fs::create_dir_all(&dir).unwrap();
            let source = dir.join("app.py");
            fs::write(&source, "example = 1\n").unwrap();
            write_json(
                &dir.join("export-receipt.json"),
                &json!({
                    "kind": "reviewed_software_export",
                    "git_history_included": false,
                    "review_sha256": "a".repeat(64),
                    "files": {"app.py": {"sha256": digest(&source)}},
                }),
            );
        }
        for name in EXECUTABLES {
            let executable = root.join(name);
            fs::create_dir_all(executable.parent().unwrap()).unwrap();
            let script = if name == "bin/finplan" {
                "#!/bin/sh\n[ \"$#\" = 1 ] && [ \"$1\" = runtime-info ] || exit 64\n\
                 printf '%s\\n' '{\"synthetic_data\":true,\"synthetic_housing_data\":true}'\n"
            } else {
                "#!/bin/sh\nexit 64\n"
            };
            fs::write(&executable, script).unwrap();
            chmod(&executable, 0o755);
        }
        root
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        fn restore(path: &Path) {
            // Sealing makes directories read-only. Restore only real
            // directories so TempDir can remove them without following links.
            if fs::symlink_metadata(path).is_ok_and(|m| m.is_dir()) {
                let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o700));
                if let Ok(children) = fs::read_dir(path) {
                    for child in children.flatten() {
                        restore(&child.path());
                    }
                }
            }
        }
        restore(&self.base);
    }
}

struct Validation {
    config: PathBuf,
    record: PathBuf,
    plan: PathBuf,
}

impl Validation {
    fn new(source: &Path, sha: &str, base: &Path) -> Self {
        let inputs = base.join("inputs");
        fs::create_dir_all(&inputs).unwrap();
        let plan = inputs.join("plan.yaml");
        fs::write(&plan, PLAN).unwrap();
        let config = base.join("runtime.json");
        write_json(
            &config,
            &json!({
                "schema_version": 1,
                "environment": {
                    "MERRILLFRONT_APP_ROOT": source.join("shared"),
                    "IBKR_TRANSITION_APP_ROOT": source.join("broker"),
                    "MERRILLFRONT_BIN_DIR": source.join("bin"),
                    "MERRILLFRONT_PYTHON": source.join("shared/.venv/bin/python"),
                    "IBKR_TRANSITION_PYTHON": source.join("broker/.venv/bin/python"),
                    "MERRILLFRONT_MODE": "demo",
                    "MERRILLFRONT_PLAN": plan,
                    "MERRILLFRONT_STATE_DIR": base.join("state"),
                },
            }),
        );
        let record = base.join("validation.json");
        write_json(
            &record,
            &json!({
                "schema_version": 1,
                "installation_sha256": sha,
                "runtime_sha256": digest(&config),
                "inputs": { (plan.to_str().unwrap()): digest(&plan) },
                "checks": {
                    "facts": true,
                    "input_closure": true,
                    "shared_consumers": true,
                    "native_preflight": true,
                },
            }),
        );
        Self {
            config,
            record,
            plan,
        }
    }

    fn state(&self, path: &Path) {
        let mut config = read_json(&self.config);
        config["environment"]["MERRILLFRONT_STATE_DIR"] = json!(path);
        write_json(&self.config, &config);
        let mut record = read_json(&self.record);
        record["runtime_sha256"] = json!(digest(&self.config));
        write_json(&self.record, &record);
    }

    fn select(&self, root: &Path, sha: &str, registry: &Path, prior: Option<&str>) -> Output {
        cli("select", root)
            .args(["--sha256", sha])
            .arg("--runtime-config")
            .arg(&self.config)
            .arg("--validation")
            .arg(&self.record)
            .arg("--registry")
            .arg(registry)
            .args(["--expected-current", prior.unwrap_or("none")])
            .output()
            .unwrap()
    }
}

fn cli(action: &str, root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_mf-install"));
    command.env_clear().arg(action).arg("--root").arg(root);
    command
}

fn seal(root: &Path, profile: &str) -> Output {
    cli("seal", root)
        .args(["--profile", profile])
        .output()
        .unwrap()
}

fn verify(root: &Path, sha: &str) -> Output {
    cli("verify", root)
        .args(["--sha256", sha])
        .output()
        .unwrap()
}

#[track_caller]
fn success(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[track_caller]
fn refuses(output: Output, diagnostic: &str) {
    assert!(
        !output.status.success(),
        "command accepted invalid inputs: {output:?}"
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(diagnostic),
        "expected {diagnostic:?}: {stderr}"
    );
}

#[test]
fn sealed_files_and_permissions_cannot_drift() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let sha = success(seal(&root, "demo"));
    success(verify(&root, &sha));

    let source = root.join("shared/app.py");
    chmod(&source, 0o644);
    refuses(verify(&root, &sha), "contents changed");
    fs::write(&source, "changed = 2\n").unwrap();
    chmod(&source, 0o444);
    refuses(verify(&root, &sha), "contents changed");
}

#[test]
fn refuse_external_python_and_unreviewed_source() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let python = root.join("shared/.venv/bin/python");
    fs::remove_file(&python).unwrap();
    let other = scratch.base.join("external");
    fs::write(&other, "external runtime").unwrap();
    chmod(&other, 0o755);
    symlink(other, &python).unwrap();
    refuses(seal(&root, "demo"), "external dependency");

    fs::remove_file(&python).unwrap();
    fs::write(&python, "internal runtime").unwrap();
    chmod(&python, 0o755);
    fs::write(root.join("shared/app.py"), "unreviewed edit").unwrap();
    refuses(seal(&root, "demo"), "reviewed export");
}

#[test]
fn native_profile_must_match_and_manifest_cannot_be_substituted() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    refuses(seal(&root, "private"), "data profile");
    let sha = success(seal(&root, "demo"));
    assert_eq!(sha, digest(&root.join("installation.json")));
    assert_eq!(sha.len(), 64);
    refuses(verify(&root, &"0".repeat(64)), "selected digest");
    refuses(seal(&root, "demo"), "reseal");
}

#[test]
fn selection_and_rollback_require_exact_validation() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let sha = success(seal(&root, "demo"));
    let validation = Validation::new(&root, &sha, &scratch.base);
    let registry = scratch.base.join("selection");
    let current = registry.join("current.json");

    let first = success(validation.select(&root, &sha, &registry, None));
    assert_eq!(read_json(&current)["started"], false);
    assert_eq!(read_json(&current)["previous"], Value::Null);
    refuses(
        validation.select(&root, &sha, &registry, None),
        "Selection changed",
    );
    fs::write(&validation.plan, "changed input\n").unwrap();
    refuses(
        validation.select(&root, &sha, &registry, Some(&first)),
        "private input changed",
    );
    assert_eq!(digest(&current), first);
    fs::write(&validation.plan, PLAN).unwrap();

    let second = success(validation.select(&root, &sha, &registry, Some(&first)));
    assert_eq!(read_json(&current)["previous"], first);
    assert_eq!(
        digest(&registry.join("history").join(format!("{first}.json"))),
        first
    );
    assert_ne!(second, first);
}

#[test]
fn missing_private_check_does_not_change_selection() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let sha = success(seal(&root, "demo"));
    let validation = Validation::new(&root, &sha, &scratch.base);
    let mut record = read_json(&validation.record);
    record["checks"]["input_closure"] = json!(false);
    write_json(&validation.record, &record);
    let registry = scratch.base.join("selection");
    refuses(
        validation.select(&root, &sha, &registry, None),
        "private validation",
    );
    assert!(!registry.join("current.json").exists());
}

#[test]
fn moved_installation_requires_a_new_native_build_manifest() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let sha = success(seal(&root, "demo"));
    let moved = scratch.base.join("moved");
    fs::rename(&root, &moved).unwrap();
    refuses(verify(&moved, &sha), "path or native platform");
}

#[test]
fn upgrade_and_rollback_preserve_both_installations_and_state() {
    let scratch = Scratch::new();
    let first_root = scratch.installation("install");
    let next_root = scratch.installation("next-install");
    let first_sha = success(seal(&first_root, "demo"));
    let next_sha = success(seal(&next_root, "demo"));
    let first_slot = scratch.base.join("first-slot");
    let next_slot = scratch.base.join("next-slot");
    let first = Validation::new(&first_root, &first_sha, &first_slot);
    let next = Validation::new(&next_root, &next_sha, &next_slot);
    for slot in [&first_slot, &next_slot] {
        fs::create_dir(slot.join("state")).unwrap();
        fs::write(
            slot.join("state/retained-study.json"),
            "immutable study example\n",
        )
        .unwrap();
    }

    let registry = scratch.base.join("selection");
    let a = success(first.select(&first_root, &first_sha, &registry, None));
    let b = success(next.select(&next_root, &next_sha, &registry, Some(&a)));
    let rollback = success(first.select(&first_root, &first_sha, &registry, Some(&b)));
    assert_ne!(rollback, a);
    let current = registry.join("current.json");
    assert_eq!(digest(&current), rollback);
    assert_eq!(read_json(&current)["installation_sha256"], first_sha);
    assert_eq!(fs::read_dir(registry.join("history")).unwrap().count(), 2);
    success(verify(&first_root, &first_sha));
    success(verify(&next_root, &next_sha));
    for slot in [&first_slot, &next_slot] {
        assert_eq!(
            fs::read_to_string(slot.join("state/retained-study.json")).unwrap(),
            "immutable study example\n"
        );
    }
}

#[test]
fn missing_invalid_and_linked_review_receipts_are_rejected() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let receipt = root.join("shared/export-receipt.json");
    let original = read_json(&receipt);
    fs::remove_file(&receipt).unwrap();
    refuses(seal(&root, "demo"), "reviewed source export");

    for (field, invalid) in [
        ("kind", json!("unreviewed_export")),
        ("git_history_included", json!(true)),
        ("review_sha256", json!("")),
    ] {
        let mut record = original.clone();
        record[field] = invalid;
        write_json(&receipt, &record);
        refuses(seal(&root, "demo"), "reviewed source export");
    }

    let copy = root.join("shared/receipt-copy.json");
    fs::rename(&receipt, &copy).unwrap();
    write_json(&copy, &original);
    symlink(&copy, &receipt).unwrap();
    refuses(seal(&root, "demo"), "reviewed source export");
    assert!(!root.join("installation.json").exists());
}

#[test]
fn linked_state_paths_are_rejected_without_recording_a_selection() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let sha = success(seal(&root, "demo"));
    let validation = Validation::new(&root, &sha, &scratch.base);
    let registry = scratch.base.join("selection");
    let link = scratch.base.join("linked-state");
    let missing = scratch.base.join("absent-state");

    for target in [&root, &missing] {
        symlink(target, &link).unwrap();
        for state in [&link, &link.join("missing-leaf")] {
            validation.state(state);
            let output = validation.select(&root, &sha, &registry, None);
            assert!(
                !output.status.success(),
                "accepted state path {state:?}: {output:?}"
            );
            assert!(!registry.join("current.json").exists());
        }
        fs::remove_file(&link).unwrap();
    }
    assert!(!missing.exists());
}

#[test]
fn linked_registry_paths_and_entries_are_rejected() {
    let scratch = Scratch::new();
    let root = scratch.installation("install");
    let sha = success(seal(&root, "demo"));
    let validation = Validation::new(&root, &sha, &scratch.base);
    let registry = scratch.base.join("selection");
    let link = scratch.base.join("linked-selection");
    let target = scratch.base.join("outside-selection");
    fs::create_dir(&target).unwrap();
    symlink(&target, &link).unwrap();

    for path in [&link, &link.join("missing-leaf")] {
        refuses(
            validation.select(&root, &sha, path, None),
            "canonical absolute directory",
        );
    }
    assert_eq!(fs::read_dir(&target).unwrap().count(), 0);

    let first = success(validation.select(&root, &sha, &registry, None));
    let current = registry.join("current.json");
    let saved = registry.join("history").join(format!("{first}.json"));
    let outside = target.join("entry.json");
    fs::write(&outside, "independent file\n").unwrap();
    symlink(&outside, &saved).unwrap();
    refuses(
        validation.select(&root, &sha, &registry, Some(&first)),
        "invalid history link",
    );
    assert_eq!(digest(&current), first);
    fs::remove_file(&current).unwrap();
    symlink(&outside, &current).unwrap();
    refuses(
        validation.select(&root, &sha, &registry, None),
        "invalid selection link",
    );
    assert_eq!(fs::read_to_string(outside).unwrap(), "independent file\n");
}
