//! Run the broker development tests against a freshly generated demo.

use std::ffi::OsStr;
use std::fs::File;
use std::path::Path;

use serde_json::Value;

use crate::{Environment, GateResult, LIBRARIES, SOLVER, Stage, nonempty};

const INHERITED: &[&str] = &["PATH", "HOME", "TMPDIR", "LANG"];
const FIXED: &[(&str, &str)] = &[
    ("PYTHONDONTWRITEBYTECODE", "1"),
    ("RAYON_NUM_THREADS", "2"),
    ("OPENBLAS_NUM_THREADS", "2"),
    ("OMP_NUM_THREADS", "2"),
];
// The invented settings produced by shared/tools/demo/create.py.
const DEMO: &[&str] = &[
    "MERRILLFRONT_APP_ROOT",
    "MERRILLFRONT_BIN_DIR",
    "MERRILLFRONT_PYTHON",
    "MERRILLFRONT_PLAN",
    "MERRILLFRONT_STATE_DIR",
    "MERRILLFRONT_MODE",
    "MERRILLFRONT_NATIVE_EVALUATION",
    "MERRILLFRONT_NATIVE_SEARCH",
    "MERRILLFRONT_PLANNING_RECIPE",
    "MERRILLFRONT_DESCENDANT_TEMPLATE",
    "MERRILLFRONT_POLICY_SPACE",
    "MERRILLFRONT_LIFE_MODEL",
    "MERRILLFRONT_CAPACITY_RECIPE",
    "MERRILLFRONT_SPENDING_CONFIG",
    "MERRILLFRONT_DEMO_SPENDING",
    "MERRILLFRONT_WORKERS",
    "IBKR_TRANSITION_CONFIG",
    "IBKR_TRANSITION_APP_ROOT",
    "IBKR_TRANSITION_PYTHON",
    "IBKR_TRANSITION_STATE_DIR",
    "IBKR_DEMO_OBSERVATIONS",
    "LM_CAD_USD",
    "RAYON_NUM_THREADS",
];

fn environment(inherited: &Environment) -> GateResult<Environment> {
    if nonempty(inherited, "IBKR_PRIVATE_VALIDATION") == Some(OsStr::new("1")) {
        return Err("Development gate cannot run private validation".into());
    }
    let mut env = Environment::new();
    for &key in INHERITED {
        if let Some(value) = inherited.get(OsStr::new(key)) {
            env.insert(key.into(), value.clone());
        }
    }
    if let Some(solver) = nonempty(inherited, SOLVER) {
        env.insert(SOLVER.into(), solver.to_owned());
        if let Some(libraries) = nonempty(inherited, LIBRARIES) {
            env.insert(LIBRARIES.into(), libraries.to_owned());
        }
    }
    env.extend(FIXED.iter().map(|&(key, value)| (key.into(), value.into())));
    Ok(env)
}

fn demo_environment(path: &Path) -> GateResult<Environment> {
    let file = File::open(path).map_err(|error| format!("reading {}: {error}", path.display()))?;
    let configuration: Value = serde_json::from_reader(file)
        .map_err(|error| format!("reading {}: {error}", path.display()))?;
    let values = configuration
        .get("environment")
        .and_then(Value::as_object)
        .filter(|values| {
            configuration["schema_version"] == 1
                && values.get("MERRILLFRONT_MODE").and_then(Value::as_str) == Some("demo")
        })
        .ok_or_else(|| {
            format!(
                "invalid broker demo runtime configuration in {}",
                path.display()
            )
        })?;
    values
        .iter()
        .map(|(key, value)| {
            let value = value
                .as_str()
                .filter(|value| DEMO.contains(&key.as_str()) && !value.contains('\0'))
                .ok_or_else(|| {
                    format!("invalid broker demo setting {key} in {}", path.display())
                })?;
            Ok((key.into(), value.into()))
        })
        .collect()
}

pub(crate) fn run(root: &Path, base: &Environment) -> GateResult<()> {
    let shared = root.join("shared");
    let broker = root.join("broker");
    let binaries = shared.join("target/debug");
    let shared_python = shared.join(".venv/bin/python");
    let broker_python = broker.join(".venv/bin/python");
    for path in [&shared, &binaries, &shared_python] {
        if !path.is_absolute() || !path.exists() {
            return Err(format!(
                "shared software location must be an existing absolute path: {}",
                path.display()
            ));
        }
    }
    let mut env = environment(base)?;
    let scratch = crate::shared::Scratch::new()?;
    let temporary = &scratch.0;
    let destination = temporary.join("demo");
    Stage::new(
        temporary,
        [
            shared_python.as_os_str(),
            shared.join("tools/demo/create.py").as_os_str(),
            OsStr::new("--destination"),
            destination.as_os_str(),
            OsStr::new("--app-root"),
            shared.as_os_str(),
            OsStr::new("--binaries"),
            binaries.as_os_str(),
            OsStr::new("--python"),
            shared_python.as_os_str(),
            OsStr::new("--broker-root"),
            broker.as_os_str(),
            OsStr::new("--broker-python"),
            broker_python.as_os_str(),
        ],
    )
    .run(&env)?;
    env.extend(demo_environment(&destination.join("runtime.json"))?);
    Stage::new(
        &broker,
        [
            broker_python.as_os_str(),
            OsStr::new("-m"),
            OsStr::new("pytest"),
            OsStr::new("--no-cov"),
            OsStr::new("-q"),
        ],
    )
    .run(&env)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn broker_creation_and_tests_only_inherit_explicit_environment() {
        let inherited = [
            ("PATH", "/usr/bin"),
            ("HOME", "/home/invented"),
            ("LANG", "C.UTF-8"),
            ("MERRILLFRONT_PLAN", "/invented/plan.yaml"),
            ("MERRILLFRONT_MODE", "private"),
            ("IBKR_FLEX_TOKEN", "invented-token"),
            ("AWS_SECRET_ACCESS_KEY", "invented-secret"),
            ("PYTHONPATH", "/invented/modules"),
            (LIBRARIES, "/invented/lib"),
        ]
        .into_iter()
        .map(|(key, value)| (key.into(), value.into()));
        let mut inherited = Environment::from_iter(inherited);
        let expected = ["PATH", "HOME", "LANG"]
            .into_iter()
            .map(|key| {
                let key = key.into();
                let value = inherited[&key].clone();
                (key, value)
            })
            .chain(FIXED.iter().map(|&(key, value)| (key.into(), value.into())))
            .collect();
        assert_eq!(environment(&inherited).unwrap(), expected);

        inherited.insert(SOLVER.into(), "/invented/solver".into());
        let env = environment(&inherited).unwrap();
        assert_eq!(env[OsStr::new(SOLVER)], "/invented/solver");
        assert_eq!(env[OsStr::new(LIBRARIES)], "/invented/lib");

        inherited.insert("IBKR_PRIVATE_VALIDATION".into(), "1".into());
        assert_eq!(
            environment(&inherited).unwrap_err(),
            "Development gate cannot run private validation"
        );
    }
}
