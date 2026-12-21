//! The shared component's bounded development checks.

use std::path::Path;

use crate::{Environment, Stage, StageKind};

/// A private temporary directory the checker's own tests write into.
#[cfg(test)]
pub(crate) struct Scratch(pub(crate) std::path::PathBuf);

#[cfg(test)]
impl Scratch {
    pub(crate) fn new() -> crate::GateResult<Self> {
        use std::time::{SystemTime, UNIX_EPOCH};
        let parent = std::env::temp_dir();
        let epoch = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let mut builder = std::fs::DirBuilder::new();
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
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(format!("creating temporary development state: {error}")),
            }
        }
        Err("Could not allocate temporary development state".into())
    }
}

#[cfg(test)]
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const SYNTHETIC_DATA: &str = "market/synthetic-data";
const DEV_ENV: &[(&str, &str)] = &[
    ("CARGO_BUILD_JOBS", "2"),
    ("CARGO_INCREMENTAL", "0"),
    ("CARGO_PROFILE_DEV_OPT_LEVEL", "2"),
    ("CARGO_PROFILE_TEST_OPT_LEVEL", "2"),
    ("CARGO_PROFILE_DEV_DEBUG", "0"),
    ("CARGO_PROFILE_TEST_DEBUG", "0"),
    ("RAYON_NUM_THREADS", "2"),
    ("RUST_TEST_THREADS", "2"),
];

pub(crate) fn environment(base: &Environment) -> Environment {
    let mut env = base.clone();
    env.extend(
        DEV_ENV
            .iter()
            .map(|&(key, value)| (key.into(), value.into())),
    );
    env
}

pub(crate) fn stages(shared: &Path) -> Vec<Stage> {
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
    for manifest in ["spec/rust/Cargo.toml", "spec/taxes/Cargo.toml"] {
        stages.push(Stage::new(
            shared,
            ["cargo", "test", "--locked", "--manifest-path", manifest],
        ));
    }
    for stage in &mut stages {
        stage.kind = StageKind::Shared;
    }
    stages
}
