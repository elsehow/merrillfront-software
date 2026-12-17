//! The combined workspace development check runner.

mod broker;
mod publish;
mod shared;
#[cfg(test)]
mod spec_layers;

use std::collections::BTreeMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const BLOCKED: u8 = 2;
const SOLVER: &str = "MERRILLFRONT_SOLVER_BIN";
const SCIP: &str = "SCIPOPTDIR";
const LIBRARIES: &str = "LD_LIBRARY_PATH";
const USAGE: &str =
    "Usage: mf-workspace-check --root CHECKOUT [--publish-boundary [--checkout] | --markdown-only]";

// Keep runtime credentials and input paths out of every stage. Toolchain and
// dependency caches can be configured explicitly by the development bootstrap.
const TOOL_ENV: &[&str] = &[
    "PATH",
    "HOME",
    "TMPDIR",
    "LANG",
    "LC_ALL",
    "TZ",
    "CARGO_HOME",
    "RUSTUP_HOME",
    "ELAN_HOME",
    "XDG_CACHE_HOME",
    SCIP,
    LIBRARIES,
    SOLVER,
];

type Environment = BTreeMap<OsString, OsString>;
type GateResult<T> = Result<T, String>;

#[derive(Debug, PartialEq, Eq)]
struct Stage {
    cwd: PathBuf,
    command: Vec<OsString>,
    kind: StageKind,
}

#[derive(Debug, PartialEq, Eq)]
enum StageKind {
    Workspace,
    Shared,
    ScipValidation,
}

impl Stage {
    fn new(cwd: &Path, command: impl IntoIterator<Item = impl Into<OsString>>) -> Self {
        Self {
            cwd: cwd.to_owned(),
            command: command.into_iter().map(Into::into).collect(),
            kind: StageKind::Workspace,
        }
    }

    fn label(&self) -> String {
        self.command
            .iter()
            .map(|part| part.to_string_lossy())
            .collect::<Vec<_>>()
            .join(" ")
    }

    fn subprocess(&self, env: &Environment) -> Command {
        let mut command = Command::new(&self.command[0]);
        command
            .args(&self.command[1..])
            .current_dir(&self.cwd)
            .env_clear()
            .envs(env);
        if self.kind == StageKind::ScipValidation
            && let Some(scip) = nonempty(env, SCIP)
        {
            let mut locations = vec![Path::new(scip).join("lib")];
            if let Some(inherited) = nonempty(env, LIBRARIES) {
                locations.extend(env::split_paths(inherited));
            }
            // SCIP paths come from the explicit validation configuration; a
            // nonrepresentable path still fails in that stage's own loader.
            if let Ok(path) = env::join_paths(locations) {
                command.env(LIBRARIES, path);
            }
        }
        command
    }

    fn run(&self, env: &Environment) -> GateResult<()> {
        let label = self.label();
        println!("Checking: {label}");
        let _ = io::stdout().flush();
        match self.subprocess(env).status() {
            Ok(status) if status.success() => Ok(()),
            Ok(status) => Err(format!("{label} ({status})")),
            Err(error) => Err(format!("{label} ({error})")),
        }
    }
}

fn path_record(env: &Environment) -> Option<PathBuf> {
    nonempty(env, "HOME").map(|home| Path::new(home).join(".local/merrillfront-tools/path.txt"))
}

fn nonempty<'a>(env: &'a Environment, key: &str) -> Option<&'a OsStr> {
    env.get(OsStr::new(key))
        .filter(|value| !value.is_empty())
        .map(OsString::as_os_str)
}

fn stage_environment(ambient: &Environment) -> GateResult<Environment> {
    if nonempty(ambient, "IBKR_PRIVATE_VALIDATION") == Some(OsStr::new("1")) {
        return Err("Development gate cannot run private validation".into());
    }
    let mut env: Environment = TOOL_ENV
        .iter()
        .filter_map(|&key| {
            ambient
                .get(OsStr::new(key))
                .map(|value| (key.into(), value.clone()))
        })
        .collect();
    let mut paths = Vec::new();
    if let Some(record) = path_record(ambient).filter(|path| path.is_file()) {
        let recorded = fs::read_to_string(&record)
            .map_err(|error| format!("reading {}: {error}", record.display()))?;
        paths.extend(env::split_paths(recorded.trim()));
    }
    paths.extend(env::split_paths(
        nonempty(ambient, "PATH").unwrap_or(OsStr::new("/usr/bin:/bin")),
    ));
    let path = env::join_paths(paths).map_err(|error| format!("assembling tool PATH: {error}"))?;
    env.insert("PATH".into(), path);
    env.insert("CARGO_NET_OFFLINE".into(), "true".into());
    env.insert("PYTHONDONTWRITEBYTECODE".into(), "1".into());
    Ok(env)
}

fn version(cwd: &Path, name: &str, env: &Environment) -> Option<String> {
    let output = Stage::new(cwd, [name, "--version"])
        .subprocess(env)
        .output();
    match output {
        Ok(output) if output.status.success() => {
            Some(String::from_utf8_lossy(&output.stdout).trim().to_owned())
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        _ => Some(String::new()),
    }
}

fn rust_channel(path: &Path) -> GateResult<String> {
    let source =
        fs::read_to_string(path).map_err(|error| format!("reading {}: {error}", path.display()))?;
    let mut toolchain = false;
    for line in source.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            toolchain = line == "[toolchain]";
        }
        if toolchain
            && let Some((key, value)) = line.split_once('=')
            && key.trim() == "channel"
        {
            let value = value.split('#').next().unwrap_or_default().trim();
            let channel = value
                .strip_prefix('"')
                .and_then(|value| value.strip_suffix('"'));
            if let Some(channel) = channel
                && !channel.is_empty()
            {
                return Ok(channel.to_owned());
            }
        }
    }
    Err(format!("missing [toolchain] channel in {}", path.display()))
}

fn on_path(directory: &str, record: &Path) -> String {
    format!(
        "add {directory} to {} (colon-separated; tools/bootstrap_linux.sh writes it on a new VM)",
        record.display()
    )
}

fn missing_prerequisites(root: &Path, env: &Environment) -> GateResult<Vec<(String, String)>> {
    let record =
        path_record(env).unwrap_or_else(|| PathBuf::from("~/.local/merrillfront-tools/path.txt"));
    let mut missing = Vec::new();
    for component in ["shared", "broker"] {
        if !root.join(component).join(".venv/bin/python").is_file() {
            missing.push((
                format!("{component}/.venv"),
                format!("uv sync --locked --project {component}"),
            ));
        }
    }
    let shared = root.join("shared");
    let channel = rust_channel(&shared.join("rust-toolchain.toml"))?;
    let expected = format!("cargo {channel}.");
    match version(&shared, "cargo", env) {
        None => missing.push((
            "cargo".into(),
            format!("install rustup, then {}", on_path("~/.cargo/bin", &record)),
        )),
        Some(cargo) if !cargo.starts_with(&expected) => {
            let current = if cargo.is_empty() {
                "no usable toolchain"
            } else {
                &cargo
            };
            missing.push((
                format!("Rust {channel} (found {current})"),
                format!("rustup toolchain install {channel} --component rustfmt,clippy"),
            ));
        }
        Some(_) => {}
    }
    let spec = shared.join("spec");
    let pin = fs::read_to_string(spec.join("lean-toolchain"))
        .map_err(|error| format!("reading {}/lean-toolchain: {error}", spec.display()))?;
    let pin = pin.trim();
    let lean = pin.rsplit_once(":v").map_or(pin, |(_, lean)| lean);
    let lake = version(&spec, "lake", env).unwrap_or_default();
    if !lake.contains(&format!("(Lean version {lean})")) {
        missing.push((
            format!("Lake for {pin}"),
            format!(
                "install elan, run elan toolchain install {pin}, then {}",
                on_path("~/.elan/bin", &record)
            ),
        ));
    }
    Ok(missing)
}

fn executable(path: &Path) -> bool {
    let Ok(metadata) = path.metadata() else {
        return false;
    };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        metadata.is_file() && metadata.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        metadata.is_file()
    }
}

fn solver_stages(shared: &Path, env: &mut Environment) -> GateResult<Vec<Stage>> {
    let solver = shared.join("solvers");
    if !solver.join("Cargo.toml").is_file() {
        return Ok(Vec::new());
    }
    let target = solver.join("target");
    let mut stages = vec![Stage::new(&solver, ["cargo", "fmt", "--check"])];
    let locked = [
        OsStr::new("--locked"),
        OsStr::new("--release"),
        OsStr::new("--target-dir"),
        target.as_os_str(),
    ];
    let binary = if let Some(configured) = nonempty(env, SOLVER) {
        let binary = PathBuf::from(configured);
        if !binary.is_absolute() || !executable(&binary) {
            return Err(format!("Set {SOLVER} to an absolute executable path"));
        }
        binary
    } else {
        for action in ["test", "build"] {
            stages.push(Stage::new(
                &solver,
                [OsStr::new("cargo"), OsStr::new(action)]
                    .into_iter()
                    .chain(locked),
            ));
        }
        target.join("release/mf-milp")
    };
    if nonempty(env, SCIP).is_some() {
        let mut stage = Stage::new(
            &solver,
            [OsStr::new("cargo"), OsStr::new("test")]
                .into_iter()
                .chain(locked)
                .chain([OsStr::new("--features"), OsStr::new("scip-validation")]),
        );
        stage.kind = StageKind::ScipValidation;
        stages.push(stage);
    }
    env.insert(SOLVER.into(), binary.into_os_string());
    Ok(stages)
}

fn stages(root: &Path, env: &mut Environment) -> GateResult<Vec<Stage>> {
    let shared = root.join("shared");
    let shared_python = shared.join(".venv/bin/python");
    let tools = root.join("tools");
    let checker = tools.join("workspace-check");
    let mut steps = vec![
        Stage::new(
            &shared,
            [
                OsStr::new("cargo"),
                OsStr::new("test"),
                OsStr::new("--locked"),
                OsStr::new("--offline"),
                OsStr::new("--manifest-path"),
                checker.join("Cargo.toml").as_os_str(),
                OsStr::new("--target-dir"),
                shared.join("target/workspace-check").as_os_str(),
            ],
        ),
        Stage::new(
            root,
            [
                shared_python.as_os_str(),
                OsStr::new("-m"),
                OsStr::new("pytest"),
                OsStr::new("--import-mode=importlib"),
                OsStr::new("-q"),
                tools.as_os_str(),
            ],
        ),
        Stage::new(&shared.join("spec"), ["lake", "--wfail", "build"]),
    ];
    steps.extend(solver_stages(&shared, env)?);
    steps.extend(shared::stages(&shared, env));
    Ok(steps)
}

fn run(root: &Path, ambient: &Environment) -> GateResult<u8> {
    let mut env = stage_environment(ambient)?;
    let missing = missing_prerequisites(root, &env)?;
    if !missing.is_empty() {
        eprintln!("The development gate cannot start, so nothing was checked:");
        for (requirement, resolution) in missing {
            eprintln!("  missing: {requirement}\n      fix: {resolution}");
        }
        return Ok(BLOCKED);
    }
    let shared = root.join("shared");
    if shared.join("config/household.yaml").exists() {
        return Err(
            "Run the development gate from the clean export, without private config/".into(),
        );
    }
    let stages = stages(root, &mut env)?;
    let scratch = shared::Scratch::new()?;
    let shared_env = shared::environment(&shared, &env, &scratch)?;
    let mut failed = Vec::new();
    println!("Checking: publish boundary");
    match check_publish_boundary(root, &env, false) {
        Ok(true) => {}
        Ok(false) => failed.push("publish boundary".into()),
        Err(error) => failed.push(format!("publish boundary ({error})")),
    }
    for stage in stages {
        let stage_env = match stage.kind {
            StageKind::Shared => &shared_env,
            StageKind::Workspace | StageKind::ScipValidation => &env,
        };
        if let Err(error) = stage.run(stage_env) {
            failed.push(error);
        }
    }
    if let Err(error) = broker::run(root, &env) {
        failed.push(error);
    }
    for stage in &failed {
        eprintln!("FAILED: {stage}");
    }
    Ok(u8::from(!failed.is_empty()))
}

fn check_publish_boundary(root: &Path, env: &Environment, checkout: bool) -> GateResult<bool> {
    let found = publish::boundary(root, env, checkout)?;
    for item in &found {
        eprintln!("publish boundary: {item}");
    }
    Ok(found.is_empty())
}

enum Action {
    Gate,
    PublishBoundary { checkout: bool },
    MarkdownOnly,
}

fn arguments() -> GateResult<Option<(PathBuf, Action)>> {
    let mut args = env::args_os().skip(1);
    let mut root = None;
    let mut publish = false;
    let mut checkout = false;
    let mut markdown = false;
    while let Some(flag) = args.next() {
        match flag.to_str() {
            Some("--help" | "-h") => return Ok(None),
            Some("--root") if root.is_none() => {
                root = Some(PathBuf::from(args.next().ok_or(USAGE)?))
            }
            Some("--publish-boundary") if !publish => publish = true,
            Some("--checkout") if !checkout => checkout = true,
            Some("--markdown-only") if !markdown => markdown = true,
            _ => return Err(USAGE.into()),
        }
    }
    let root = root
        .ok_or(USAGE)?
        .canonicalize()
        .map_err(|error| format!("reading checkout root: {error}"))?;
    let action = match (publish, checkout, markdown) {
        (false, false, false) => Action::Gate,
        (true, checkout, false) => Action::PublishBoundary { checkout },
        (false, false, true) => Action::MarkdownOnly,
        _ => return Err(USAGE.into()),
    };
    Ok(Some((root, action)))
}

fn main() -> ExitCode {
    let result = arguments().and_then(|options| {
        let ambient = env::vars_os().collect();
        match options {
            Some((root, Action::Gate)) => run(&root, &ambient),
            Some((root, Action::PublishBoundary { checkout })) => {
                let env = stage_environment(&ambient)?;
                Ok(u8::from(!check_publish_boundary(&root, &env, checkout)?))
            }
            Some((root, Action::MarkdownOnly)) => Ok(u8::from(!publish::markdown_only(&root)?)),
            None => {
                println!("{USAGE}");
                Ok(0)
            }
        }
    });
    match result {
        Ok(status) => ExitCode::from(status),
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(BLOCKED)
        }
    }
}
