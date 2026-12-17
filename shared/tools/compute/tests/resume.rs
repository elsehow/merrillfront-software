#![cfg(unix)]

use std::fs::{self, File};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use rustix::io::Errno;
use rustix::process::{Pid, Signal, kill_process, test_kill_process};
use serde_json::Value;
use tempfile::TempDir;

const ENGINE: &str = r#"#!/bin/sh
set -eu
while [ "$#" -gt 0 ]; do
    case "$1" in
        --trial) trial=$2; shift ;;
        --per_path_csv) csv=$2; shift ;;
    esac
    shift
done
seeds=$(tr -d '[:space:]' < "$trial" | sed -n 's/.*"seeds":\[\([^]]*\)\].*/\1/p')
value=1
records=$(
    IFS=,
    for seed in $seeds; do
        printf '{"seed":%s,"value":%s},' "$seed" "$value"
    done
)
printf 'seed,score\n' > "$csv"
for output in 1 2 3; do
    printf '{"per_path":[%s]}\n' "${records%,}"
done
"#;

struct Benchmark {
    root: TempDir,
    engine: PathBuf,
    results: PathBuf,
}

impl Benchmark {
    fn new(engine: &str) -> Self {
        let root = TempDir::new().unwrap();
        let executable = root.path().join("engine");
        fs::write(&executable, engine).unwrap();
        fs::set_permissions(&executable, fs::Permissions::from_mode(0o700)).unwrap();
        let results = root.path().join("results");
        Self {
            root,
            engine: executable,
            results,
        }
    }

    fn command(&self, paths: &[&str], workers: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_mf-synthetic-benchmark"));
        command
            .arg("--binary")
            .arg(&self.engine)
            .arg("--output")
            .arg(&self.results);
        command
            .arg("--paths")
            .args(paths)
            .arg("--workers")
            .args(workers);
        command
    }

    fn summary(&self) -> Value {
        serde_json::from_slice(&fs::read(self.results.join("summary.json")).unwrap()).unwrap()
    }
}

fn check(result: Output, expected_error: Option<&str>) {
    let diagnostics = String::from_utf8_lossy(&result.stderr);
    if let Some(expected) = expected_error {
        assert!(!result.status.success());
        assert!(diagnostics.contains(expected), "{diagnostics}");
    } else {
        assert!(result.status.success(), "{diagnostics}");
    }
}

fn wait_until<T>(mut ready: impl FnMut() -> Option<T>) -> T {
    let deadline = Instant::now() + Duration::from_secs(8);
    loop {
        if let Some(result) = ready() {
            return result;
        }
        assert!(Instant::now() < deadline, "benchmark test timed out");
        thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn resume_verifies_artifacts_and_rejects_changed_design() {
    let benchmark = Benchmark::new(ENGINE);
    let mut command = benchmark.command(&["2"], &["1", "2"]);
    check(command.output().unwrap(), None);
    let summary = benchmark.summary();
    assert_eq!(summary["worker_parity"], true);
    assert_eq!(summary["runs"].as_array().unwrap().len(), 2);
    assert_eq!(summary["identity"]["synthetic"], true);
    let reused = command.output().unwrap();
    assert!(reused.stdout.is_empty());
    check(reused, None);
    assert_eq!(benchmark.summary(), summary);

    let changed = benchmark.command(&["3"], &["1", "2"]).output().unwrap();
    check(changed, Some("identity changed"));
    fs::write(benchmark.results.join("2p-1w/score.jsonl"), "changed").unwrap();
    check(command.output().unwrap(), Some("artifact changed"));
}

#[test]
fn concurrent_run_is_rejected_before_launch() {
    let benchmark = Benchmark::new(ENGINE);
    fs::create_dir(&benchmark.results).unwrap();
    let lock = File::create(benchmark.results.join(".lock")).unwrap();
    lock.try_lock().unwrap();
    let result = benchmark.command(&["2"], &["1"]).output().unwrap();
    check(result, Some("already running"));
    assert!(!benchmark.results.join("manifest.json").exists());
}

struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = kill_process(Pid::from_child(&self.0), Signal::TERM);
            let deadline = Instant::now() + Duration::from_secs(3);
            while Instant::now() < deadline {
                if self.0.try_wait().ok().flatten().is_some() {
                    return;
                }
                thread::sleep(Duration::from_millis(20));
            }
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

fn read_pid(marker: &Path) -> Option<Pid> {
    let pid = fs::read_to_string(marker).ok()?.trim().parse().ok()?;
    Pid::from_raw(pid)
}

#[test]
fn sigterm_reaps_the_worker_and_reuses_completed_jobs_on_resume() {
    let cancel_once = r#"
if [ "$RAYON_NUM_THREADS" = 2 ] && [ ! -e "$0.started" ]; then
    echo "$$" > "$0.started"
    exec sleep 30
fi
"#;
    let benchmark =
        Benchmark::new(&ENGINE.replacen("set -eu\n", &format!("set -eu\n{cancel_once}"), 1));
    let mut command = benchmark.command(&["2"], &["1", "2"]);
    let mut running = Running(
        command
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let worker = wait_until(|| read_pid(&benchmark.root.path().join("engine.started")));
    let receipt = benchmark.results.join("2p-1w/receipt.json");
    let completed = fs::read(&receipt).unwrap();
    kill_process(Pid::from_child(&running.0), Signal::TERM).unwrap();
    let status: ExitStatus = wait_until(|| running.0.try_wait().unwrap());
    assert!(!status.success());
    assert_eq!(test_kill_process(worker), Err(Errno::SRCH));
    assert!(!benchmark.results.join("2p-2w/receipt.json").exists());
    assert!(!benchmark.results.join("summary.json").exists());

    check(
        benchmark.command(&["2"], &["1", "2"]).output().unwrap(),
        None,
    );
    assert_eq!(benchmark.summary()["complete"], true);
    assert_eq!(fs::read(receipt).unwrap(), completed);
}

#[test]
fn detects_cross_worker_outcome_mismatch() {
    let engine = ENGINE.replace("value=1", "value=$RAYON_NUM_THREADS");
    let benchmark = Benchmark::new(&engine);
    let result = benchmark.command(&["2"], &["1", "2"]).output().unwrap();
    check(result, Some("Worker-count parity failed"));
    assert!(!benchmark.results.join("summary.json").exists());
}
