#![cfg(unix)]

use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const CARGO: &str = r#"#!/bin/sh
if [ "$1" = --version ]; then
    echo "cargo 1.95.0"
else
    printf '%s|%s|%s|%s\n' "$PWD" "$*" "${MERRILLFRONT_SOLVER_BIN-}" "${LD_LIBRARY_PATH-}" >> "$HOME/cargo.log"
fi
"#;

struct Checkout {
    home: PathBuf,
    root: PathBuf,
}

impl Checkout {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let epoch = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        let parent = std::env::temp_dir().canonicalize().unwrap();
        let home = parent.join(format!(
            "mf-gate-test-{}-{}-{}",
            std::process::id(),
            epoch.as_nanos(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&home).unwrap();
        let checkout = Self {
            root: home.join("checkout"),
            home,
        };
        checkout.write(
            "shared/rust-toolchain.toml",
            "[toolchain]\nchannel = \"1.95\"\n",
        );
        checkout.write("shared/spec/lean-toolchain", "leanprover/lean4:v4.36.0\n");
        checkout.executable("bin/cargo", CARGO);
        checkout.executable("bin/lake", "#!/bin/sh\necho 'Lake (Lean version 4.36.0)'\n");
        for relative in [
            "shared/.venv/bin/python",
            "broker/.venv/bin/python",
            "bin/bootstrap-python",
        ] {
            checkout.executable(relative, "#!/bin/sh\nexit 0\n");
        }
        checkout
    }

    fn write(&self, relative: &str, contents: &str) -> PathBuf {
        let path = self.root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, contents).unwrap();
        path
    }

    fn executable(&self, relative: &str, contents: &str) -> PathBuf {
        let path = self.write(relative, contents);
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        path
    }

    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_mf-workspace-check"));
        command
            .arg("--root")
            .arg(&self.root)
            .arg("--python")
            .arg(self.root.join("bin/bootstrap-python"))
            .env_clear()
            .env("HOME", &self.home)
            .env("TMPDIR", &self.home)
            .env("PATH", self.root.join("bin"));
        command
    }

    fn cargo_log(&self) -> String {
        fs::read_to_string(self.home.join("cargo.log")).unwrap()
    }

    fn solver_commands(&self) -> Vec<String> {
        let prefix = format!("{}|", self.root.join("shared/solvers").display());
        self.cargo_log()
            .lines()
            .filter_map(|line| line.strip_prefix(&prefix).map(str::to_owned))
            .collect()
    }
}

impl Drop for Checkout {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.home);
    }
}

fn lines(bytes: &[u8]) -> impl Iterator<Item = &str> {
    std::str::from_utf8(bytes).unwrap().lines()
}

fn run(command: &mut Command, expected: i32) -> Output {
    let output = command.output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

#[test]
fn all_stages_run_and_every_failure_is_reported() {
    let checkout = Checkout::new();
    checkout.executable("bin/bootstrap-python", "#!/bin/sh\nexit 3\n");
    checkout.executable(
        "bin/cargo",
        &format!("{CARGO}\nif [ \"$1\" = fmt ]; then exit 6; fi\n"),
    );
    checkout.executable(
        "bin/lake",
        r#"#!/bin/sh
if [ "$1" = --version ]; then
    echo "Lake (Lean version 4.36.0)"
else
    printf '%s|%s\n' "$PWD" "$*" > "$HOME/lake.log"
    exit 4
fi
"#,
    );
    checkout.executable(
        "shared/.venv/bin/python",
        "#!/bin/sh\nprintf '%s|%s\n' \"$PWD\" \"$*\" >> \"$HOME/shared.log\"\n",
    );
    checkout.executable("broker/.venv/bin/python", "#!/bin/sh\nexit 5\n");

    let output = run(&mut checkout.command(), 1);
    let diagnostics: Vec<_> = lines(&output.stderr).collect();
    assert_eq!(diagnostics.len(), 4);
    for (diagnostic, (command, code)) in diagnostics.iter().zip([
        ("tools/publish_boundary.py", 3),
        ("lake --wfail build", 4),
        ("cargo fmt --all --check", 6),
        ("broker/tools/development_gate.py", 5),
    ]) {
        assert!(diagnostic.starts_with("FAILED: "), "{diagnostic}");
        assert!(diagnostic.contains(command), "{diagnostic}");
        assert!(
            diagnostic.ends_with(&format!("(exit status: {code})")),
            "{diagnostic}"
        );
    }
    assert_eq!(
        fs::read_to_string(checkout.home.join("lake.log"))
            .unwrap()
            .trim_end(),
        format!(
            "{}|--wfail build",
            checkout.root.join("shared/spec").display()
        )
    );
    assert!(checkout.home.join("shared.log").is_file());
    assert!(checkout.cargo_log().contains("|test --locked --workspace "));
}

fn contains_python_test(directory: &Path) -> bool {
    fs::read_dir(directory).unwrap().any(|entry| {
        let entry = entry.unwrap();
        let kind = entry.file_type().unwrap();
        if kind.is_dir() {
            contains_python_test(&entry.path())
        } else {
            kind.is_file() && python_test_file(&entry.file_name())
        }
    })
}

fn python_test_file(name: &OsStr) -> bool {
    name.to_str()
        .is_some_and(|name| name.starts_with("test_") && name.ends_with(".py"))
}

#[test]
fn each_shared_python_test_directory_runs_in_its_own_process() {
    let tools = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../shared/tools");
    let expected: BTreeSet<_> = fs::read_dir(tools)
        .unwrap()
        .filter_map(|entry| {
            let entry = entry.unwrap();
            let kind = entry.file_type().unwrap();
            if kind.is_file() && python_test_file(&entry.file_name()) {
                Some("tools".into())
            } else {
                (kind.is_dir() && contains_python_test(&entry.path()))
                    .then(|| format!("tools/{}", entry.file_name().to_str().unwrap()))
            }
        })
        .collect();
    assert!(!expected.is_empty());

    let checkout = Checkout::new();
    checkout.executable(
        "shared/.venv/bin/python",
        "#!/bin/sh\nprintf '%s|%s\n' \"$PWD\" \"$*\" >> \"$HOME/python.log\"\n",
    );
    let output = run(&mut checkout.command(), 0);
    assert!(output.stderr.is_empty());
    let log = fs::read_to_string(checkout.home.join("python.log")).unwrap();
    let prefix = format!(
        "{}|-m pytest --import-mode=importlib -q ",
        checkout.root.join("shared").display()
    );
    let shared: Vec<_> = log
        .lines()
        .filter_map(|line| line.strip_prefix(&prefix))
        .collect();
    assert_eq!(shared.len(), expected.len());
    assert_eq!(log.lines().count(), expected.len() + 1);
    assert_eq!(
        log.lines().next().unwrap(),
        format!(
            "{0}|-m pytest --import-mode=importlib -q {0}/tools",
            checkout.root.display()
        )
    );
    assert_eq!(
        shared
            .into_iter()
            .map(str::to_owned)
            .collect::<BTreeSet<_>>(),
        expected
    );
    assert!(checkout.cargo_log().contains(&format!(
        "|test --locked --offline --manifest-path {0}/tools/workspace-check/Cargo.toml --target-dir {0}/shared/target/workspace-check|",
        checkout.root.display()
    )));
}

#[test]
fn shared_stages_use_invented_state_and_an_allowlisted_environment() {
    let checkout = Checkout::new();
    checkout.executable(
        "shared/.venv/bin/python",
        r#"#!/bin/sh
set -eu
test "$CARGO_NET_OFFLINE" = true
test -z "${MERRILLFRONT_PLAN-}${IBKR_FLEX_TOKEN-}${LM_API_KEY-}${AWS_SECRET_ACCESS_KEY-}${PYTHONPATH-}"
if [ "$PWD" = "$HOME/checkout/shared" ]; then
    test "$MERRILLFRONT_MODE" = demo
    test "$MERRILLFRONT_APP_ROOT" = "$PWD"
    test "$MERRILLFRONT_BIN_DIR" = "$PWD/target/debug"
    test "$PATH" = "$PWD/.venv/bin:$HOME/checkout/bin"
    printf '%s\n' "$MERRILLFRONT_STATE_DIR" > "$HOME/state-path"
fi
"#,
    );
    let previous = checkout.home.join("state");
    let output = run(
        checkout.command().envs([
            ("MERRILLFRONT_PLAN", "/invented/plan.yaml"),
            ("MERRILLFRONT_MODE", "private"),
            ("MERRILLFRONT_APP_ROOT", "/invented/app"),
            ("MERRILLFRONT_BIN_DIR", "/invented/bin"),
            ("MERRILLFRONT_STATE_DIR", previous.to_str().unwrap()),
            ("IBKR_FLEX_TOKEN", "invented-token"),
            ("LM_API_KEY", "invented-key"),
            ("AWS_SECRET_ACCESS_KEY", "invented-aws-key"),
            ("PYTHONPATH", "/invented/modules"),
        ]),
        0,
    );
    assert!(output.stderr.is_empty());
    let path = fs::read_to_string(checkout.home.join("state-path")).unwrap();
    let state = Path::new(path.trim_end());
    let scratch = state.parent().unwrap();
    assert_eq!(state.file_name().unwrap(), "state");
    assert_eq!(scratch.parent().unwrap(), checkout.home);
    assert!(
        !scratch.exists(),
        "scratch directory remained after the run"
    );

    let log = checkout.cargo_log();
    let denied = run(checkout.command().env("IBKR_PRIVATE_VALIDATION", "1"), 2);
    assert!(denied.stdout.is_empty());
    assert!(lines(&denied.stderr).any(|line| line.contains("private validation")));
    assert_eq!(checkout.cargo_log(), log);

    checkout.write("shared/config/household.yaml", "# invented tripwire\n");
    let denied = run(&mut checkout.command(), 2);
    assert!(denied.stdout.is_empty());
    assert!(lines(&denied.stderr).any(|line| line.contains("without private config/")));
    assert_eq!(checkout.cargo_log(), log);
}

#[test]
fn missing_prerequisites_are_reported_before_running_any_check() {
    let checkout = Checkout::new();
    for component in ["shared", "broker"] {
        fs::remove_file(checkout.root.join(component).join(".venv/bin/python")).unwrap();
    }
    checkout.executable("bin/cargo", "#!/bin/sh\necho 'cargo 1.85.0'\n");
    let output = run(&mut checkout.command(), 2);
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    for fix in [
        "uv sync --locked --project shared",
        "uv sync --locked --project broker",
        "rustup toolchain install 1.95 --component rustfmt,clippy",
    ] {
        assert!(stderr.contains(&format!("fix: {fix}")), "{stderr}");
    }
    assert!(!checkout.home.join("cargo.log").exists());
}

#[test]
fn solver_override_replaces_the_default_build_and_test() {
    let checkout = Checkout::new();
    checkout.write("shared/solvers/Cargo.toml", "");
    let binary = checkout.executable("bin/mf-milp", "#!/bin/sh\nexit 0\n");
    run(
        checkout.command().env("MERRILLFRONT_SOLVER_BIN", &binary),
        0,
    );
    assert_eq!(
        checkout.solver_commands(),
        [format!("fmt --check|{}|", binary.display())]
    );
    assert!(checkout.cargo_log().contains(
        "|test --locked -p rebalance -p market --features market/synthetic-data --lib native_ -- --ignored|"
    ));
}

#[test]
fn solver_build_uses_the_lock_and_scip_only_affects_its_validation_stage() {
    let checkout = Checkout::new();
    checkout.write("shared/solvers/Cargo.toml", "");
    let target = checkout.root.join("shared/solvers/target");
    let binary = target.join("release/mf-milp");
    let binary = binary.display();
    let scip = checkout.home.join("scip");
    run(
        checkout
            .command()
            .env("SCIPOPTDIR", &scip)
            .env("LD_LIBRARY_PATH", "/invented/lib"),
        0,
    );
    let locked = format!("--locked --release --target-dir {}", target.display());
    let libraries = format!("{}:/invented/lib", scip.join("lib").display());
    assert_eq!(
        checkout.solver_commands(),
        [
            format!("fmt --check|{binary}|/invented/lib"),
            format!("test {locked}|{binary}|/invented/lib"),
            format!("build {locked}|{binary}|/invented/lib"),
            format!("test {locked} --features scip-validation|{binary}|{libraries}"),
        ]
    );
}
