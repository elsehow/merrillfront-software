use anyhow::Result;
use serde_json::{Value, json};
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::net::UnixListener;
use std::path::Path;
use std::process::{Command, Output};

fn git(path: &Path, args: &[&str]) -> Result<()> {
    let output = Command::new("git")
        .arg("-C")
        .arg(path)
        .args(args)
        .output()?;
    assert!(output.status.success(), "{output:?}");
    Ok(())
}

fn archive(args: &[&Path]) -> Result<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_mf-install"))
        .arg("archive")
        .args(args)
        .output()?)
}

fn success(args: &[&Path]) -> Result<Value> {
    let output = archive(args)?;
    assert!(output.status.success(), "{output:?}");
    Ok(serde_json::from_slice(&output.stdout)?)
}

#[test]
fn capture_retains_ignored_files_and_detects_tampering() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("source with spaces");
    fs::create_dir(&source)?;
    git(&source, &["init"])?;
    fs::write(source.join(".gitignore"), "private/\n")?;
    git(&source, &["add", ".gitignore"])?;
    git(
        &source,
        &[
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "-m",
            "Invented fixture",
        ],
    )?;
    fs::create_dir(source.join("private"))?;
    let payload = source.join("private/evidence.xml");
    fs::write(&payload, "invented evidence")?;
    fs::set_permissions(&payload, fs::Permissions::from_mode(0o640))?;
    fs::write(source.join("copy"), "invented evidence")?;
    fs::create_dir(source.join("target"))?;
    fs::write(source.join("target/rebuildable"), "omit fixture")?;
    symlink("private/evidence.xml", source.join("reference"))?;
    symlink("private", source.join("directory-link"))?;
    let _socket = UnixListener::bind(source.join("runtime.sock"))?;
    let destination = temp.path().join("archive");
    let capture = [Path::new("capture"), &source, &destination];
    let result = success(&capture)?;
    assert_eq!(result["export_authorized"], false);
    assert_eq!(
        fs::metadata(&destination)?.permissions().mode() & 0o777,
        0o700
    );
    let receipt: Value = serde_json::from_slice(&fs::read(destination.join("manifest.json"))?)?;
    assert_eq!(receipt["schema_version"], 1);
    assert_eq!(receipt["kind"], "private_migration_archive");
    assert_eq!(receipt["off_device_backup"], false);
    assert_eq!(
        receipt["files"][".git/HEAD"]["category"],
        "private_git_history"
    );
    let evidence = &receipt["files"]["private/evidence.xml"];
    assert_eq!(evidence["category"], "private_or_review_required");
    assert_eq!(evidence["sha256"], receipt["files"]["copy"]["sha256"]);
    assert!(receipt["files"].get("target/rebuildable").is_none());
    assert!(
        receipt["files"]
            .get("directory-link/evidence.xml")
            .is_none()
    );
    assert_eq!(
        receipt["files"]["runtime.sock"]["kind"],
        "runtime_socket_not_archived"
    );
    assert!(!archive(&capture)?.status.success());

    let verify = [Path::new("verify"), &destination];
    assert_eq!(
        success(&verify)?["verified_files"],
        result["captured_files"]
    );
    fs::write(&payload, "new evidence")?;
    let restored = temp.path().join("restore");
    let restore = [Path::new("restore"), &destination, &restored];
    assert_eq!(
        success(&restore)?["restored_files"],
        result["captured_files"].as_u64().unwrap() - 1
    );
    let restored_payload = restored.join("private/evidence.xml");
    assert_eq!(fs::read_to_string(&restored_payload)?, "invented evidence");
    assert_eq!(
        fs::metadata(&restored_payload)?.permissions().mode() & 0o777,
        0o640
    );
    assert_eq!(
        fs::read_link(restored.join("reference"))?,
        Path::new("private/evidence.xml")
    );
    assert!(!restored.join("runtime.sock").exists());
    assert!(!archive(&restore)?.status.success());

    let hash = evidence["sha256"].as_str().unwrap();
    fs::write(destination.join("objects").join(hash), "altered evidence!")?;
    let failure = archive(&verify)?;
    assert!(!failure.status.success());
    assert!(String::from_utf8_lossy(&failure.stderr).contains("manifest"));
    let failed_restore = temp.path().join("failed restore");
    assert!(
        !archive(&[Path::new("restore"), &destination, &failed_restore])?
            .status
            .success()
    );
    assert!(!failed_restore.exists());
    Ok(())
}

#[test]
fn rejects_nested_archive_and_does_not_publish_failed_capture() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("source");
    fs::create_dir(&source)?;
    let alias = temp.path().join("source alias");
    symlink(&source, &alias)?;
    for parent in [&source, &alias] {
        let output = archive(&[Path::new("capture"), &source, &parent.join("new/archive")])?;
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("outside"));
    }
    assert!(!source.join("new").exists());

    let output = temp.path().join("archive");
    assert!(
        !archive(&[Path::new("capture"), &source, &output])?
            .status
            .success()
    );
    assert!(!output.exists());
    Ok(())
}

#[test]
fn reads_invented_historical_manifest_and_rejects_unsafe_records() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let destination = temp.path().join("historical archive");
    fs::create_dir_all(destination.join("objects"))?;
    let hash = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    let object = destination.join("objects").join(hash);
    fs::write(&object, "abc")?;
    let manifest = destination.join("manifest.json");
    let receipt = json!({
        "schema_version": 1,
        "kind": "private_migration_archive",
        "source": "/invented/checkout",
        "head": "1111111111111111111111111111111111111111",
        "branch": "fixture",
        "status": "",
        "omitted_rebuildable_names": [".DS_Store", ".mypy_cache", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__", "node_modules", "target"],
        "files": {
            "dir/file": {"kind": "file", "bytes": 3, "mode": 416, "sha256": hash, "category": "software_candidate_requires_review"},
            "link": {"kind": "symlink", "target": "../outside", "category": "software_candidate_requires_review"},
            "runtime.sock": {"kind": "runtime_socket_not_archived", "category": "software_candidate_requires_review"}
        },
        "export_authorized": false,
        "off_device_backup": false
    });
    fs::write(&manifest, receipt.to_string())?;
    let verify = [Path::new("verify"), &destination];
    assert_eq!(success(&verify)?["verified_files"], 3);

    let selected = temp.path().join("selected");
    let selection = [
        Path::new("restore"),
        &destination,
        &selected,
        Path::new("--member"),
    ];
    assert!(
        !archive(&[selection.as_slice(), &[Path::new("unknown")]].concat())?
            .status
            .success()
    );
    assert!(!selected.exists());
    assert_eq!(
        success(&[selection.as_slice(), &[Path::new("dir/file")]].concat())?["restored_files"],
        1
    );
    assert_eq!(fs::read(selected.join("dir/file"))?, b"abc");
    assert!(!selected.join("link").is_symlink());

    let output = temp.path().join("unsafe restore");
    let restore = [Path::new("restore"), &destination, &output];
    for unsafe_name in ["../escape", "/absolute", "link/through-symlink"] {
        let mut bad = receipt.clone();
        bad["files"][unsafe_name] = receipt["files"]["dir/file"].clone();
        fs::write(&manifest, bad.to_string())?;
        assert!(!archive(&restore)?.status.success());
        assert!(!output.exists());
    }

    let mut bad = receipt.clone();
    bad["files"]["dir/file"]["sha256"] = json!("../../outside");
    fs::write(&manifest, bad.to_string())?;
    assert!(!archive(&verify)?.status.success());
    fs::write(&manifest, receipt.to_string())?;
    let replacement = temp.path().join("replacement");
    fs::rename(&object, &replacement)?;
    symlink(replacement, &object)?;
    assert!(!archive(&verify)?.status.success());
    Ok(())
}
