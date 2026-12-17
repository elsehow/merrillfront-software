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

const DEMO_CREATION: &str = r#"#!/bin/sh
if [ "${1##*/}" = create.py ]; then
    set -eu
    test "$2" = --destination
    test "$3" = "$PWD/demo"
    test "$4" = --app-root
    test "$5" = "$HOME/checkout/shared"
    test "$6" = --binaries
    test "$7" = "$HOME/checkout/shared/target/debug"
    test "$8" = --python
    test "$9" = "$HOME/checkout/shared/.venv/bin/python"
    shift 9
    test "$1" = --broker-root
    test "$2" = "$HOME/checkout/broker"
    test "$3" = --broker-python
    test "$4" = "$HOME/checkout/broker/.venv/bin/python"
    test -z "${MERRILLFRONT_PLAN-}${IBKR_FLEX_TOKEN-}${AWS_SECRET_ACCESS_KEY-}${PYTHONPATH-}"
    test "$PYTHONDONTWRITEBYTECODE" = 1
    test "$RAYON_NUM_THREADS" = 2
    test "$OPENBLAS_NUM_THREADS" = 2
    test "$OMP_NUM_THREADS" = 2
    /bin/mkdir "$PWD/demo"
    printf '%s\n' "$PWD" > "$HOME/broker-scratch"
    printf '{"schema_version":1,"environment":{"MERRILLFRONT_MODE":"demo","MERRILLFRONT_PLAN":"%s/demo/plan.yaml"}}\n' "$PWD" > "$PWD/demo/runtime.json"
    exit 0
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
        checkout.executable("bin/git", "#!/bin/sh\nexit 0\n");
        checkout.executable("bin/lake", "#!/bin/sh\necho 'Lake (Lean version 4.36.0)'\n");
        fs::create_dir_all(checkout.root.join("shared/target/debug")).unwrap();
        checkout.shared_python("#!/bin/sh\nexit 0\n");
        checkout.executable("broker/.venv/bin/python", "#!/bin/sh\nexit 0\n");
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

    fn shared_python(&self, script: &str) {
        let body = script.strip_prefix("#!/bin/sh\n").unwrap();
        self.executable("shared/.venv/bin/python", &format!("{DEMO_CREATION}{body}"));
    }

    fn command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_mf-workspace-check"));
        command
            .arg("--root")
            .arg(&self.root)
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
    checkout.executable(
        "bin/git",
        "#!/bin/sh\necho 'invented git error' >&2\nexit 3\n",
    );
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
    checkout.shared_python("#!/bin/sh\nprintf '%s|%s\n' \"$PWD\" \"$*\" >> \"$HOME/shared.log\"\n");
    checkout.executable("broker/.venv/bin/python", "#!/bin/sh\nexit 5\n");

    let output = run(&mut checkout.command(), 1);
    let diagnostics: Vec<_> = lines(&output.stderr).collect();
    assert_eq!(diagnostics.len(), 4);
    assert_eq!(
        diagnostics[0],
        "FAILED: publish boundary (git ls-files -z: invented git error)"
    );
    for (diagnostic, (command, code)) in diagnostics[1..].iter().zip([
        ("lake --wfail build", 4),
        ("cargo fmt --all --check", 6),
        ("broker/.venv/bin/python -m pytest --no-cov -q", 5),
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
    checkout.shared_python("#!/bin/sh\nprintf '%s|%s\n' \"$PWD\" \"$*\" >> \"$HOME/python.log\"\n");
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
    assert!(checkout.cargo_log().contains(&format!(
        "|test --locked --offline --manifest-path tools/compute/Cargo.toml --target-dir {}/shared/target/synthetic-benchmark|",
        checkout.root.display()
    )));
    assert!(checkout.cargo_log().contains(&format!(
        "|test --locked --offline --manifest-path tools/housing_snapshot/Cargo.toml --target-dir {}/shared/target/workspace-check|",
        checkout.root.display()
    )));
}

#[test]
fn shared_stages_use_invented_state_and_an_allowlisted_environment() {
    let checkout = Checkout::new();
    checkout.shared_python(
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

#[test]
fn recorded_tool_paths_take_precedence_and_missing_tools_point_to_the_record() {
    let checkout = Checkout::new();
    checkout.executable("bin/cargo", "#!/bin/sh\necho 'cargo 1.85.0'\n");
    checkout.executable("pinned/cargo", CARGO);
    let record = checkout.home.join(".local/merrillfront-tools/path.txt");
    fs::create_dir_all(record.parent().unwrap()).unwrap();
    fs::write(
        &record,
        format!("{}\n", checkout.root.join("pinned").display()),
    )
    .unwrap();
    run(&mut checkout.command(), 0);

    let empty = checkout.root.join("empty");
    fs::create_dir(&empty).unwrap();
    fs::remove_file(&record).unwrap();
    let result = run(checkout.command().env("PATH", &empty), 2);
    let diagnostics = String::from_utf8(result.stderr).unwrap();
    assert!(diagnostics.contains("missing: cargo"), "{diagnostics}");
    assert!(
        diagnostics.contains("missing: Lake for leanprover/lean4:v4.36.0"),
        "{diagnostics}"
    );
    assert_eq!(diagnostics.matches(record.to_str().unwrap()).count(), 2);
}

#[test]
fn shell_entry_bootstraps_the_locked_native_runner() {
    let checkout = Checkout::new();
    checkout.executable("tools/check", include_str!("../../check"));
    let target = checkout.root.join("shared/target/workspace-check");
    fs::create_dir_all(target.join("debug")).unwrap();
    let home = &checkout.home;
    let runner = target.join("debug/mf-workspace-check");
    checkout.executable(
        "bin/cargo",
        &format!(
            r#"#!/bin/sh
if [ "$1" = --version ]; then echo "cargo 1.95.0"; exit 0; fi
printf '%s\n' "$PWD" "$@" > "{0}/build"
test -z "$IBKR_FLEX_TOKEN" || exit 1
cat > "{1}" <<'RUNNER'
#!/bin/sh
printf '%s\n' "$@" > "{0}/invocation"
exit 1
RUNNER
chmod +x "{1}"
"#,
            home.display(),
            runner.display()
        ),
    );
    let path = std::env::join_paths([
        checkout.root.join("bin"),
        PathBuf::from("/usr/bin"),
        PathBuf::from("/bin"),
    ])
    .unwrap();
    let mut command = Command::new("sh");
    command.arg(checkout.root.join("tools/check"));
    command
        .env_clear()
        .env("PATH", path)
        .env("HOME", home)
        .env("IBKR_FLEX_TOKEN", "invented-token");
    run(&mut command, 1);
    assert_eq!(
        fs::read_to_string(home.join("build")).unwrap(),
        format!(
            "{0}/shared\nbuild\n--locked\n--offline\n--quiet\n--manifest-path\n{0}/tools/workspace-check/Cargo.toml\n--target-dir\n{1}\n",
            checkout.root.display(),
            target.display()
        )
    );
    assert_eq!(
        fs::read_to_string(home.join("invocation")).unwrap(),
        format!("--root\n{}\n", checkout.root.display())
    );
    let blocked = run(command.env("IBKR_PRIVATE_VALIDATION", "1"), 2);
    assert!(
        String::from_utf8(blocked.stderr)
            .unwrap()
            .contains("private validation")
    );
}

#[test]
fn shell_entry_lists_other_missing_tools_if_cargo_cannot_start() {
    let checkout = Checkout::new();
    checkout.executable("tools/check", include_str!("../../check"));
    checkout.executable("bin/cargo", "#!/bin/sh\nexit 127\n");
    checkout.executable("bin/lake", "#!/bin/sh\nexit 127\n");
    for component in ["shared", "broker"] {
        fs::remove_file(checkout.root.join(component).join(".venv/bin/python")).unwrap();
    }
    let path = std::env::join_paths([
        checkout.root.join("bin"),
        PathBuf::from("/usr/bin"),
        PathBuf::from("/bin"),
    ])
    .unwrap();
    let result = run(
        Command::new("sh")
            .arg(checkout.root.join("tools/check"))
            .env_clear()
            .env("PATH", path)
            .env("HOME", &checkout.home),
        2,
    );
    let error = String::from_utf8_lossy(&result.stderr);
    for fix in [
        "rustup toolchain install 1.95 --component rustfmt,clippy",
        "uv sync --locked --project shared",
        "uv sync --locked --project broker",
        "elan toolchain install leanprover/lean4:v4.36.0",
    ] {
        assert!(error.contains(fix), "{error}");
    }
    assert!(result.stdout.is_empty());
    assert!(!checkout.home.join("cargo.log").exists());
}

#[test]
fn broker_tests_use_only_the_fresh_demo_configuration_and_cleanup_on_failure() {
    let checkout = Checkout::new();
    checkout.executable(
        "broker/.venv/bin/python",
        r#"#!/bin/sh
set -eu
test "$PWD" = "$HOME/checkout/broker"
test "$*" = '-m pytest --no-cov -q'
read -r demo_scratch < "$HOME/broker-scratch"
test "$MERRILLFRONT_MODE" = demo
test "$MERRILLFRONT_PLAN" = "$demo_scratch/demo/plan.yaml"
test -z "${IBKR_FLEX_TOKEN-}${AWS_SECRET_ACCESS_KEY-}${PYTHONPATH-}${CARGO_HOME-}${LD_LIBRARY_PATH-}"
test "$PYTHONDONTWRITEBYTECODE" = 1
test "$RAYON_NUM_THREADS" = 2
test "$OPENBLAS_NUM_THREADS" = 2
test "$OMP_NUM_THREADS" = 2
echo 'invented broker test reached' > "$HOME/broker-reached"
exit 5
"#,
    );
    let result = run(
        checkout.command().envs([
            ("MERRILLFRONT_MODE", "private"),
            ("MERRILLFRONT_PLAN", "/invented/plan.yaml"),
            ("IBKR_FLEX_TOKEN", "invented-token"),
            ("AWS_SECRET_ACCESS_KEY", "invented-secret"),
            ("PYTHONPATH", "/invented/modules"),
            ("CARGO_HOME", "/invented/cargo"),
            ("LD_LIBRARY_PATH", "/invented/lib"),
        ]),
        1,
    );
    assert!(
        lines(&result.stderr).any(|line| line.ends_with("-m pytest --no-cov -q (exit status: 5)"))
    );
    assert!(checkout.home.join("broker-reached").is_file());
    let path = fs::read_to_string(checkout.home.join("broker-scratch")).unwrap();
    assert!(!Path::new(path.trim()).exists());
}

#[test]
fn broker_tests_do_not_run_when_demo_creation_fails_or_supplies_an_invalid_setting() {
    let checkout = Checkout::new();
    checkout.executable(
        "broker/.venv/bin/python",
        "#!/bin/sh\necho 'unexpected invocation' > \"$HOME/broker-reached\"\n",
    );
    for script in [
        DEMO_CREATION.replace("/bin/mkdir \"$PWD/demo\"", "exit 7"),
        DEMO_CREATION.replace(
            "\"MERRILLFRONT_MODE\":\"demo\"",
            "\"MERRILLFRONT_MODE\":\"demo\",\"IBKR_FLEX_TOKEN\":\"invented\"",
        ),
    ] {
        checkout.executable("shared/.venv/bin/python", &format!("{script}\nexit 0\n"));
        run(&mut checkout.command(), 1);
        assert!(!checkout.home.join("broker-reached").exists());
    }
}
