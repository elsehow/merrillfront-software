//! The shared component's bounded development checks.

use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::{Environment, GateResult, SOLVER, Stage, StageKind, nonempty};

const TEST_DIRECTORIES: &[&str] = &[
    "tools/migration",
    "tools/trades",
    "tools/runs",
    "tools/facts",
    "tools/comparison",
    "tools/experiments",
];
const SYNTHETIC_DATA: &str = "market/synthetic-data,home-cost/synthetic-data";
const DEV_ENV: &[(&str, &str)] = &[
    ("MERRILLFRONT_MODE", "demo"),
    ("CARGO_BUILD_JOBS", "2"),
    ("CARGO_INCREMENTAL", "0"),
    ("CARGO_PROFILE_DEV_OPT_LEVEL", "2"),
    ("CARGO_PROFILE_TEST_OPT_LEVEL", "2"),
    ("CARGO_PROFILE_DEV_DEBUG", "0"),
    ("CARGO_PROFILE_TEST_DEBUG", "0"),
    ("RAYON_NUM_THREADS", "2"),
    ("RUST_TEST_THREADS", "2"),
];

pub(crate) struct Scratch(pub(crate) PathBuf);

impl Scratch {
    pub(crate) fn new() -> GateResult<Self> {
        let parent = env::temp_dir();
        let epoch = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        // Exclusive creation avoids adopting preexisting state if invocations
        // overlap. Incidental cleanup is restricted to this owned directory.
        for attempt in 0..10 {
            let path = parent.join(format!(
                "merrillfront-development-{}-{epoch}-{attempt}",
                std::process::id()
            ));
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(format!("creating temporary development state: {error}")),
            }
        }
        Err("Could not allocate temporary development state".into())
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(crate) fn environment(
    shared: &Path,
    base: &Environment,
    scratch: &Scratch,
) -> GateResult<Environment> {
    let mut env = base.clone();
    let python = shared.join(".venv/bin");
    let inherited = nonempty(base, "PATH").ok_or("Shared development PATH is missing")?;
    let path = env::join_paths(std::iter::once(python).chain(env::split_paths(inherited)))
        .map_err(|error| format!("assembling shared development PATH: {error}"))?;
    env.insert("PATH".into(), path);
    env.extend(
        DEV_ENV
            .iter()
            .map(|&(key, value)| (key.into(), value.into())),
    );
    env.insert(
        "MERRILLFRONT_APP_ROOT".into(),
        shared.as_os_str().to_owned(),
    );
    env.insert(
        "MERRILLFRONT_BIN_DIR".into(),
        shared.join("target/debug").into_os_string(),
    );
    env.insert(
        "MERRILLFRONT_STATE_DIR".into(),
        scratch.0.join("state").into_os_string(),
    );
    Ok(env)
}

pub(crate) fn stages(shared: &Path, base: &Environment) -> Vec<Stage> {
    let python = shared.join(".venv/bin/python");
    let mut stages = vec![
        Stage::new(shared, ["cargo", "fmt", "--all", "--check"]),
        Stage::new(
            shared,
            [
                "cargo",
                "clippy",
                "--locked",
                "--workspace",
                "--all-targets",
                "--features",
                SYNTHETIC_DATA,
                "--",
                "-D",
                "warnings",
            ],
        ),
        Stage::new(
            shared,
            [
                "cargo",
                "test",
                "--locked",
                "--workspace",
                "--features",
                SYNTHETIC_DATA,
                "--",
                "--test-threads=2",
            ],
        ),
    ];
    for (package, binary) in [
        ("rebalance", "finplan-rebalance"),
        ("mf-broker-import", "mf-broker-import"),
    ] {
        stages.push(Stage::new(
            shared,
            [
                "cargo",
                "build",
                "--locked",
                "-p",
                package,
                "--bin",
                binary,
                "-p",
                "market",
                "--features",
                "market/synthetic-data",
            ],
        ));
    }
    for manifest in ["spec/rust/Cargo.toml", "spec/taxes/Cargo.toml"] {
        stages.push(Stage::new(
            shared,
            ["cargo", "test", "--locked", "--manifest-path", manifest],
        ));
    }
    for (manifest, target) in [
        ("tools/compute/Cargo.toml", "target/synthetic-benchmark"),
        (
            "tools/housing_snapshot/Cargo.toml",
            "target/workspace-check",
        ),
    ] {
        stages.push(Stage::new(
            shared,
            [
                OsStr::new("cargo"),
                OsStr::new("test"),
                OsStr::new("--locked"),
                OsStr::new("--offline"),
                OsStr::new("--manifest-path"),
                OsStr::new(manifest),
                OsStr::new("--target-dir"),
                shared.join(target).as_os_str(),
            ],
        ));
    }
    for directory in TEST_DIRECTORIES {
        stages.push(Stage::new(
            shared,
            [
                python.as_os_str(),
                OsStr::new("-m"),
                OsStr::new("pytest"),
                OsStr::new("--import-mode=importlib"),
                OsStr::new("-q"),
                OsStr::new(directory),
            ],
        ));
    }
    if nonempty(base, SOLVER).is_some() {
        stages.push(Stage::new(
            shared,
            [
                "cargo",
                "test",
                "--locked",
                "-p",
                "rebalance",
                "-p",
                "market",
                "--features",
                "market/synthetic-data",
                "--lib",
                "native_",
                "--",
                "--ignored",
            ],
        ));
    }
    for stage in &mut stages {
        stage.kind = StageKind::Shared;
    }
    stages
}
