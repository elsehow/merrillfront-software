use super::*;
use std::collections::{BTreeMap, BTreeSet};

const MANIFEST: &str = "installation.json";
type Rows = BTreeMap<String, Value>;

/// The manifest itself is checked against an external digest. Never follow
/// symlinks when enumerating or changing the modes of the tree.
pub fn inventory(root: &Path) -> Result<Rows> {
    fn walk(root: &Path, dir: &Path, rows: &mut Rows) -> Result<()> {
        for entry in fs::read_dir(dir)? {
            let path = entry?.path();
            let name = path
                .strip_prefix(root)?
                .to_str()
                .context("file name must be UTF-8")?;
            let component = path.file_name().unwrap().to_str().unwrap();
            ensure!(
                !matches!(
                    component,
                    ".git" | ".env" | ".aws" | ".ssh" | ".codex" | ".agents" | ".tk" | ".beads"
                ) && !component.starts_with(".env."),
                "Installation contains forbidden private/history paths"
            );
            let stat = path.symlink_metadata()?;
            let mode = stat.permissions().mode() & 0o777;
            let info = if stat.is_symlink() {
                ensure!(
                    path.canonicalize()?.starts_with(root),
                    "Installation has an external dependency: {name}"
                );
                json!({"kind":"symlink","target":fs::read_link(&path)?})
            } else if stat.is_file() {
                json!({"kind":"file","sha256":sha(&path)?,"mode":mode})
            } else {
                ensure!(
                    stat.is_dir(),
                    "Installation contains a non-file resource: {name}"
                );
                walk(root, &path, rows)?;
                json!({"kind":"directory","mode":mode})
            };
            rows.insert(name.to_owned(), info);
        }
        Ok(())
    }
    let mut rows = Rows::new();
    walk(root, root, &mut rows)?;
    Ok(rows)
}

pub fn reviewed(root: &Path, exact: bool) -> Result<String> {
    let receipt = root.join("export-receipt.json");
    ensure!(
        receipt.is_file() && !receipt.is_symlink(),
        "A reviewed source export is required"
    );
    let r = read(&receipt)?;
    let files = r["files"].as_object().context("missing reviewed files")?;
    ensure!(
        r["kind"] == "reviewed_software_export"
            && r["git_history_included"] == false
            && r["review_sha256"].as_str().is_some_and(|s| !s.is_empty())
            && !files.is_empty(),
        "A reviewed source export is required"
    );
    let mut expected = BTreeSet::from(["export-receipt.json".to_string()]);
    for (name, row) in files {
        let path = root.join(name);
        ensure!(
            name != "export-receipt.json"
                && !name.is_empty()
                && !Path::new(name).is_absolute()
                && !name.split('/').any(|p| matches!(p, "" | ".." | "."))
                && path.is_file()
                && path.canonicalize()? == path
                && sha(&path)? == row["sha256"],
            "Installed source differs from its reviewed export bytes: {name}"
        );
        for entry in Path::new(name)
            .ancestors()
            .filter(|p| !p.as_os_str().is_empty())
        {
            expected.insert(entry.to_str().unwrap().to_owned());
        }
    }
    if exact {
        let rows = inventory(root)?;
        ensure!(
            rows.values().all(|v| v["kind"] != "symlink"),
            "Source exports cannot contain symlinks"
        );
        ensure!(
            rows.keys().eq(expected.iter()),
            "Source export contains missing or unreviewed files or directories"
        );
    }
    sha(&receipt)
}

fn sources(root: &Path) -> Result<Value> {
    let mut receipts = json!({});
    for name in COMPONENTS {
        let component = root.join(name);
        directory(&component)?;
        receipts[name] = json!(reviewed(&component, false)?);
    }
    Ok(receipts)
}

fn platform() -> Result<(String, String)> {
    fn uname(flag: &str) -> Result<String> {
        let result = Command::new("/usr/bin/uname")
            .arg(flag)
            .env_clear()
            .output()?;
        ensure!(result.status.success(), "unable to identify platform");
        Ok(String::from_utf8(result.stdout)?.trim().to_owned())
    }
    Ok((uname("-s")?, uname("-m")?))
}

fn encoded(data: &Value) -> Result<Vec<u8>> {
    let mut raw = serde_json::to_vec(data)?;
    raw.push(b'\n');
    Ok(raw)
}

pub fn seal(root: &Path, profile: Profile) -> Result<String> {
    directory(root)?;
    let manifest = root.join(MANIFEST);
    ensure!(
        !manifest.try_exists()? && !manifest.is_symlink(),
        "Never reseal an installation in place"
    );
    let mut files = inventory(root)?;
    let receipts = sources(root)?;
    let mut required = package::binaries(&root.join("shared"));
    if root.join("shared/solvers/Cargo.toml").is_file() {
        required.extend(["finplan-rebalance", "mf-milp"]);
    }
    for path in required
        .into_iter()
        .map(|n| root.join("bin").join(n))
        .chain(COMPONENTS.map(|n| root.join(n).join(".venv/bin/python")))
    {
        ensure!(
            executable(&path),
            "Missing installed executable: {}",
            path.display()
        );
    }
    let native = probe(
        Command::new(root.join("bin/finplan"))
            .arg("runtime-info")
            .env_clear()
            .env("PATH", "/bin:/usr/bin"),
        None,
    )?;
    let demo = profile == Profile::Demo;
    ensure!(
        native["synthetic_data"] == demo && native["synthetic_housing_data"] == demo,
        "Native binary does not match the declared data profile"
    );
    ensure!(
        inventory(root)? == files,
        "Installation changed during native preflight"
    );
    let (platform, machine) = platform()?;
    for (name, info) in files.iter_mut().rev() {
        if let Some(mode) = info["mode"].as_u64() {
            let sealed = if info["kind"] == "directory" || mode & 0o111 != 0 {
                0o555
            } else {
                0o444
            };
            fs::set_permissions(root.join(name), fs::Permissions::from_mode(sealed))?;
            info["mode"] = json!(sealed);
        }
    }
    ensure!(
        inventory(root)? == files,
        "Installation changed during sealing"
    );
    let bytes = encoded(
        &json!({"schema_version":1,"kind":"sealed_native_installation",
        "root":root,"platform":platform,"machine":machine,"profile":profile.name(),
        "native_profile":native,"distribution": if demo {"reviewed-development"} else {"private-only"},
        "sources":receipts,"files":files}),
    )?;
    File::create_new(&manifest)?.write_all(&bytes)?;
    fs::set_permissions(&manifest, fs::Permissions::from_mode(0o444))?;
    fs::set_permissions(root, fs::Permissions::from_mode(0o555))?;
    Ok(digest(&bytes))
}

pub fn verify(root: &Path, expected: &str) -> Result<Value> {
    directory(root)?;
    let path = root.join(MANIFEST);
    ensure!(
        path.is_file() && !path.is_symlink(),
        "Expected a regular installation manifest"
    );
    let bytes = fs::read(&path)?;
    ensure!(
        digest(&bytes) == expected,
        "Installation manifest differs from the selected digest"
    );
    let info: Value = serde_json::from_slice(&bytes)?;
    let (os, machine) = platform()?;
    ensure!(
        info["schema_version"] == 1
            && info["kind"] == "sealed_native_installation"
            && info["root"] == json!(root)
            && info["platform"] == os
            && info["machine"] == machine,
        "Installation path or native platform differs"
    );
    for p in [root, &path] {
        ensure!(
            p.metadata()?.permissions().mode() & 0o222 == 0,
            "Installation must be read-only"
        );
    }
    let mut rows = inventory(root)?;
    rows.remove(MANIFEST);
    ensure!(
        info["files"] == json!(rows) && info["sources"] == sources(root)?,
        "Installation contents changed"
    );
    Ok(info)
}

#[derive(clap::Args)]
pub struct Selection {
    #[arg(long)]
    root: PathBuf,
    #[arg(long)]
    sha256: String,
    #[arg(long)]
    runtime_config: PathBuf,
    #[arg(long)]
    validation: PathBuf,
    #[arg(long)]
    registry: PathBuf,
    /// Digest of the prior registry entry, or 'none' for initial selection.
    #[arg(long)]
    expected_current: String,
}

fn external(path: &Path, root: &Path) -> Result<PathBuf> {
    let resolved = path.canonicalize()?;
    ensure!(
        !resolved.starts_with(root),
        "Configuration, validation and selection stay outside installation"
    );
    Ok(resolved)
}

fn new_directory(path: &Path) -> Result<()> {
    ensure!(path.is_absolute(), "use an absolute directory");
    if !path.exists() {
        let parent = path.parent().context("missing parent")?;
        new_directory(parent)?;
        ensure!(
            !path.is_symlink() && path.file_name().is_some(),
            "invalid directory"
        );
        match mkdir(path) {
            Ok(()) => (),
            Err(e) if path.is_dir() => drop(e),
            Err(e) => return Err(e),
        }
    }
    directory(path)
}

impl Selection {
    pub fn record(&self) -> Result<String> {
        let root = &self.root;
        let info = verify(root, &self.sha256)?;
        let config = external(&self.runtime_config, root)?;
        let attestation = external(&self.validation, root)?;
        let raw = fs::read(&attestation)?;
        let record: Value = serde_json::from_slice(&raw)?;
        let bytes = fs::read(&config)?;
        let runtime: Value = serde_json::from_slice(&bytes)?;
        let inputs = record["inputs"]
            .as_object()
            .context("missing input closure")?;
        let checks = &record["checks"];
        ensure!(
            record["schema_version"] == 1
                && record["installation_sha256"] == self.sha256
                && record["runtime_sha256"] == digest(&bytes)
                && !inputs.is_empty()
                && checks.as_object().is_some_and(|c| c.len() == 4)
                && [
                    "facts",
                    "input_closure",
                    "shared_consumers",
                    "native_preflight"
                ]
                .iter()
                .all(|k| checks[k] == true),
            "Exact private validation is required before selection or rollback"
        );
        let env = &runtime["environment"];
        ensure!(
            runtime["schema_version"] == 1 && env["MERRILLFRONT_MODE"] == info["profile"],
            "Runtime configuration does not select this installation"
        );
        for (key, suffix) in [
            ("MERRILLFRONT_APP_ROOT", "shared"),
            ("IBKR_TRANSITION_APP_ROOT", "broker"),
            ("MERRILLFRONT_BIN_DIR", "bin"),
            ("MERRILLFRONT_PYTHON", "shared/.venv/bin/python"),
            ("IBKR_TRANSITION_PYTHON", "broker/.venv/bin/python"),
        ] {
            ensure!(
                env[key] == json!(root.join(suffix)),
                "Incorrect binding for {key}"
            );
        }
        let plan = env["MERRILLFRONT_PLAN"].as_str().context("missing plan")?;
        let state = Path::new(
            env["MERRILLFRONT_STATE_DIR"]
                .as_str()
                .context("missing state directory")?,
        );
        let source = external(Path::new(plan), root)?;
        ensure!(
            inputs.contains_key(plan)
                && state.is_absolute()
                && !state.starts_with(root)
                && !source.starts_with(state)
                && !state.starts_with(source.parent().context("plan parent")?),
            "Select a validated plan and separate external writable state"
        );
        // Validate existing ancestors without creating a runtime state directory.
        let existing = state
            .ancestors()
            .find(|p| p.exists() || p.is_symlink())
            .context("missing state parent")?;
        directory(existing)?;
        ensure!(
            !state
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir)),
            "noncanonical state"
        );
        let registry = std::path::absolute(&self.registry)?;
        ensure!(!registry.starts_with(root), "selection must stay external");
        new_directory(&registry)?;
        let lock = registry.join("selection.lock");
        ensure!(!lock.is_symlink(), "invalid selection lock");
        let lock = File::options()
            .create(true)
            .append(true)
            .mode(0o600)
            .open(lock)?;
        lock.lock()?;
        let current = registry.join("current.json");
        ensure!(!current.is_symlink(), "invalid selection link");
        let previous = if current.try_exists()? {
            Some(fs::read(&current)?)
        } else {
            None
        };
        let prior = previous.as_deref().map(digest);
        ensure!(
            prior.as_deref().unwrap_or("none") == self.expected_current,
            "Selection changed, review the current installation first"
        );
        ensure!(
            fs::read(&attestation)? == raw && fs::read(&config)? == bytes,
            "Validation changed"
        );
        for (name, expected) in inputs {
            let path = Path::new(name);
            ensure!(
                path.is_absolute() && sha(path)? == *expected,
                "Validated private input changed"
            );
        }
        let selection = encoded(&json!({"schema_version":1,"installation":root,
            "installation_sha256":self.sha256,"runtime":config,"runtime_sha256":digest(&bytes),
            "validation_sha256":digest(&raw),"previous":prior,"started":false}))?;
        let history = registry.join("history");
        new_directory(&history)?;
        if let (Some(data), Some(hash)) = (previous, prior) {
            let saved = history.join(format!("{hash}.json"));
            ensure!(!saved.is_symlink(), "invalid history link");
            if saved.try_exists()? {
                ensure!(
                    fs::read(&saved)? == data,
                    "Selection history integrity failure"
                );
            } else {
                let mut out = File::options()
                    .create_new(true)
                    .write(true)
                    .mode(0o600)
                    .open(saved)?;
                out.write_all(&data)?;
                out.sync_all()?;
            }
        }
        let mut pending = tempfile::NamedTempFile::new_in(&registry)?;
        pending.write_all(&selection)?;
        pending.as_file().sync_all()?;
        pending.persist(&current)?;
        File::open(registry)?.sync_all()?;
        Ok(digest(&selection))
    }
}
