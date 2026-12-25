#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{SystemTime, UNIX_EPOCH};

const CARGO: &str = r#"#!/bin/sh
if [ "$1" = --version ]; then
    echo "cargo 1.95.0"
else
    printf '%s|%s\n' "$PWD" "$*" >> "$HOME/cargo.log"
fi
"#;

/// Held while a file is written and while a process starts: a child started in
/// another test's thread would inherit the open file until it runs its own
/// program, and running the file in that time fails with "Text file busy".
static WRITE_OR_START: Mutex<()> = Mutex::new(());

fn write_or_start() -> MutexGuard<'static, ()> {
    WRITE_OR_START
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
}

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
        checkout.write("shared/spec/proved/Cargo.toml", "[package]\n");
        checkout.executable("bin/cargo", CARGO);
        checkout.executable("bin/git", "#!/bin/sh\nexit 0\n");
        checkout.executable("bin/lake", "#!/bin/sh\necho 'Lake (Lean version 4.36.0)'\n");
        checkout
    }

    fn write(&self, relative: &str, contents: &str) -> PathBuf {
        let path = self.root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        let _held = write_or_start();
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
            .env_clear()
            .env("HOME", &self.home)
            .env("TMPDIR", &self.home)
            .env("PATH", self.root.join("bin"));
        command
    }

    fn cargo_log(&self) -> String {
        fs::read_to_string(self.home.join("cargo.log")).unwrap()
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
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let held = write_or_start();
    let child = command.spawn().unwrap();
    drop(held);
    let output = child.wait_with_output().unwrap();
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
        ("cargo fmt --check", 6),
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
    assert!(checkout.cargo_log().contains("|test --locked --workspace "));
}

#[test]
fn the_checker_tests_run_first_against_the_locked_manifest() {
    let checkout = Checkout::new();
    let output = run(&mut checkout.command(), 0);
    assert!(output.stderr.is_empty());
    let log = checkout.cargo_log();
    assert_eq!(
        log.lines().next().unwrap(),
        format!(
            "{0}/shared|test --locked --offline --manifest-path {0}/tools/workspace-check/Cargo.toml --target-dir {0}/shared/target/workspace-check",
            checkout.root.display()
        )
    );
    // The shared stages follow, in the checker's fixed order.
    let shared = checkout.root.join("shared");
    let expected = [
        "fmt --all --check",
        "clippy --locked --workspace --all-targets -- -D warnings",
        "test --locked --workspace -- --test-threads=2",
        "fmt --check --manifest-path spec/proved/Cargo.toml",
        "clippy --locked --all-targets --manifest-path spec/proved/Cargo.toml -- -D warnings",
        "test --locked --manifest-path spec/proved/Cargo.toml",
    ];
    let shared_stages: Vec<_> = log
        .lines()
        .skip(1)
        .filter_map(|line| line.strip_prefix(&format!("{}|", shared.display())))
        .collect();
    assert_eq!(shared_stages, expected);
}

#[test]
fn shared_stages_use_an_allowlisted_environment() {
    let checkout = Checkout::new();
    checkout.executable(
        "bin/cargo",
        r#"#!/bin/sh
if [ "$1" = --version ]; then
    echo "cargo 1.95.0"
else
    printf '%s|%s\n' "$PWD" "$*" >> "$HOME/cargo.log"
    if [ "$PWD" = "$HOME/checkout/shared" ] && [ "$1" = clippy ]; then
        for name in MERRILLFRONT_PLAN MERRILLFRONT_MODE IBKR_FLEX_TOKEN LM_API_KEY \
            AWS_SECRET_ACCESS_KEY PYTHONPATH CARGO_NET_OFFLINE RUST_TEST_THREADS PATH; do
            eval "printf '%s=%s\\n' $name \"\${$name-unset}\"" >> "$HOME/clippy-env"
        done
    fi
fi
"#,
    );
    let output = run(
        checkout.command().envs([
            ("MERRILLFRONT_PLAN", "/invented/plan.yaml"),
            ("MERRILLFRONT_MODE", "private"),
            ("IBKR_FLEX_TOKEN", "invented-token"),
            ("LM_API_KEY", "invented-key"),
            ("AWS_SECRET_ACCESS_KEY", "invented-aws-key"),
            ("PYTHONPATH", "/invented/modules"),
        ]),
        0,
    );
    assert!(output.stderr.is_empty());
    let seen = fs::read_to_string(checkout.home.join("clippy-env")).unwrap();
    for name in [
        "MERRILLFRONT_PLAN",
        "MERRILLFRONT_MODE",
        "IBKR_FLEX_TOKEN",
        "LM_API_KEY",
        "AWS_SECRET_ACCESS_KEY",
        "PYTHONPATH",
    ] {
        assert!(
            seen.lines().any(|seen| seen == format!("{name}=unset")),
            "{name} reached a stage"
        );
    }
    for line in [
        "CARGO_NET_OFFLINE=true".to_owned(),
        "RUST_TEST_THREADS=2".to_owned(),
        format!("PATH={}", checkout.root.join("bin").display()),
    ] {
        assert!(seen.lines().any(|seen| seen == line), "{line}");
    }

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
    checkout.executable("bin/cargo", "#!/bin/sh\necho 'cargo 1.85.0'\n");
    let output = run(&mut checkout.command(), 2);
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    let fix = "fix: rustup toolchain install 1.95 --component rustfmt,clippy";
    assert!(stderr.contains(fix), "{stderr}");
    assert!(!checkout.home.join("cargo.log").exists());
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
        "elan toolchain install leanprover/lean4:v4.36.0",
    ] {
        assert!(error.contains(fix), "{error}");
    }
    assert!(result.stdout.is_empty());
    assert!(!checkout.home.join("cargo.log").exists());
}
