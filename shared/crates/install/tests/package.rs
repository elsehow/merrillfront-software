//! Exercise the real CLI and file inventory with invented build tools.
//! These tests neither contact registries nor invoke the actual solver.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;

fn executable(path: &Path, script: &str) {
    fs::write(path, format!("#!/bin/sh\nset -eu\n{script}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}
fn export(path: &Path, names: &[&str]) {
    let mut files = json!({});
    for name in names {
        let p = path.join(name);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        let data = if *name == ".python-version" {
            "3.12.12"
        } else {
            "invented"
        };
        fs::write(p, data).unwrap();
        files[name] = json!({"sha256":format!("{:x}",Sha256::digest(data))});
    }
    fs::write(path.join("export-receipt.json"),json!({"files":files,
        "review_sha256":"a".repeat(64),"kind":"reviewed_software_export","git_history_included":false}).to_string()).unwrap();
}

struct Fixture(tempfile::TempDir);
impl Fixture {
    fn new(solver: bool, import: bool) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let mut files = vec![".python-version", "app.py"];
        if solver {
            files.extend([
                "solvers/Cargo.toml",
                "solvers/Cargo.lock",
                "solvers/src/main.rs",
                "solvers/src/solver.rs",
            ]);
        }
        if import {
            files.push("crates/broker-import/Cargo.toml");
        }
        export(&root.join("shared"), &files);
        export(&root.join("broker"), &[".python-version", "app.py"]);
        fs::create_dir_all(root.join("python/bin")).unwrap();
        executable(
            &root.join("python/bin/python3"),
            r#"printf '["3.12.12","%s"]' "${0%/bin/python3}""#,
        );
        fs::create_dir(root.join("tools")).unwrap();
        executable(
            &root.join("tools/uv"),
            r#"
test -z "${PRIVATE_TOKEN:-}${SSH_AUTH_SOCK:-}${MERRILLFRONT_PLAN:-}"
test "$CARGO_BUILD_JOBS" = 2
test "$*" = "sync --locked --no-dev --no-editable --offline --python $7"
/bin/mkdir -p .venv/bin
/bin/ln -s "$7" .venv/bin/python"#,
        );
        executable(
            &root.join("tools/cargo"),
            r#"
test "$1 $2 $3" = "build --locked --offline"
target="$CARGO_TARGET_DIR/debug"
/bin/mkdir -p "$target"
while [ "$#" -gt 0 ]; do
  if [ "$1" = --bin ]; then
    shift
    printf '%s\n' '#!/bin/sh' 'echo "{\"synthetic_data\":true,\"synthetic_housing_data\":true}"' >"$target/$1"
    /bin/chmod +x "$target/$1"
  fi
  shift
done"#,
        );
        if solver {
            executable(
                &root.join("solver"),
                r#"
if [ "${1:-}" = --build-inputs ];then
echo '{"Cargo.toml":"invented","Cargo.lock":"invented","src/main.rs":"invented","src/solver.rs":"invented"}'
else
/bin/cat >/dev/null
echo '{"highs":{"status":"optimal","objective":3.0,"values":[1.0],"bound":3.0}}'
fi"#,
            );
            fs::write(root.join("libhighs.so"), "invented").unwrap();
        }
        Self(dir)
    }
    fn build(&self) -> Command {
        let root = self.0.path().canonicalize().unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_mf-install"));
        cmd.env("PRIVATE_TOKEN", "invented")
            .env("SSH_AUTH_SOCK", "invented")
            .env("MERRILLFRONT_PLAN", "invented");
        cmd.args(["build", "--offline", "--profile", "demo"]);
        for (flag, path) in [
            ("tool-path", "tools"),
            ("shared", "shared"),
            ("broker", "broker"),
            ("python-runtime", "python"),
            ("destination", "out"),
            ("work", "work"),
            ("rustup-home", ""),
            ("cargo-home", ""),
        ] {
            cmd.arg(format!("--{flag}")).arg(if path.is_empty() {
                root.clone()
            } else {
                root.join(path)
            });
        }
        if root.join("solver").exists() {
            cmd.arg("--solver-bin")
                .arg(root.join("solver"))
                .arg("--solver-library")
                .arg(root.join("libhighs.so"));
        }
        cmd
    }
    fn reject(&self) {
        let result = self.build().output().unwrap();
        assert!(!result.status.success());
        assert!(!self.0.path().join("out").exists());
        assert!(!self.0.path().join("work").exists());
    }
}

fn unlock(dir: &Path) {
    fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).unwrap();
    for child in fs::read_dir(dir).unwrap().flatten() {
        if child.file_type().unwrap().is_dir() {
            unlock(&child.path());
        }
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        unlock(self.0.path());
    }
}

#[test]
fn build_locked_demo_and_verify_all_component_combinations() {
    for solver in [false, true] {
        for import in [false, true] {
            let fixture = Fixture::new(solver, import);
            let result = fixture.build().output().unwrap();
            assert!(
                result.status.success(),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
            let out = fixture.0.path().canonicalize().unwrap().join("out");
            let info: Value = serde_json::from_slice(&result.stdout).unwrap();
            assert_eq!(info["selected"], false);
            assert_eq!(info["started"], false);
            let ok = Command::new(env!("CARGO_BIN_EXE_mf-install"))
                .arg("verify")
                .arg("--root")
                .arg(&out)
                .arg("--sha256")
                .arg(info["installation_sha256"].as_str().unwrap())
                .status()
                .unwrap();
            assert!(ok.success());
            let record: Value =
                serde_json::from_slice(&fs::read(out.join("build.json")).unwrap()).unwrap();
            assert_eq!(
                record["commands"].as_array().unwrap().len(),
                3 + usize::from(solver)
            );
            assert_eq!(out.join("bin/mf-broker-import").is_file(), import);
            for name in ["finplan-rebalance", "mf-milp", "libhighs.so"] {
                assert_eq!(out.join("bin").join(name).is_file(), solver);
            }
            assert!(
                record["commands"][2]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v == "market/synthetic-data,home-cost/synthetic-data")
            );
            assert!(!fixture.build().status().unwrap().success());
        }
    }
}

#[test]
fn reject_unreviewed_inputs_before_writing() {
    for path in [
        "shared/extra",
        "shared/app.py",
        "broker/credentials",
        "credentials.toml",
        "config",
    ] {
        let f = Fixture::new(false, false);
        fs::write(f.0.path().join(path), "changed").unwrap();
        f.reject();
    }
    for path in ["shared/.git", "broker/empty"] {
        let f = Fixture::new(false, false);
        fs::create_dir(f.0.path().join(path)).unwrap();
        f.reject();
    }
    for path in ["shared/link", "python/external"] {
        let f = Fixture::new(false, false);
        symlink("/bin/sh", f.0.path().join(path)).unwrap();
        f.reject();
    }
}

#[test]
fn private_data_and_validation_libraries_do_not_enter_demo() {
    let f = Fixture::new(true, false);
    let home = f.0.path();
    let data = home.join("data.json");
    fs::write(
        &data,
        json!({"MERRILLFRONT_MARKET_DATA_DIR":home}).to_string(),
    )
    .unwrap();
    assert!(
        !f.build()
            .arg("--private-data")
            .arg(&data)
            .status()
            .unwrap()
            .success()
    );
    let library = home.join("libscip.so.10.0");
    fs::write(&library, "invented").unwrap();
    assert!(
        !f.build()
            .arg("--solver-library")
            .arg(library)
            .status()
            .unwrap()
            .success()
    );
    assert!(!home.join("out").exists());
}
