//! Assemble a destination-native installation in a confined build environment.
//! The child environment is an allowlist. It does not provide OS isolation.
use super::*;
use std::collections::BTreeMap;
use std::os::unix::fs::symlink;

const DATA: [&str; 3] = [
    "MERRILLFRONT_LICENSED_GFD_DIR",
    "MERRILLFRONT_MARKET_DATA_DIR",
    "MERRILLFRONT_HOUSING_DATA_DIR",
];

#[derive(clap::Args)]
pub struct Build {
    #[arg(long)]
    shared: PathBuf,
    #[arg(long)]
    broker: PathBuf,
    #[arg(long)]
    python_runtime: PathBuf,
    #[arg(long)]
    destination: PathBuf,
    #[arg(long)]
    work: PathBuf,
    #[arg(long)]
    cargo_home: PathBuf,
    #[arg(long)]
    rustup_home: PathBuf,
    #[arg(long)]
    tool_path: String,
    #[arg(long)]
    profile: Profile,
    #[arg(long)]
    offline: bool,
    #[arg(long)]
    uv_cache: Option<PathBuf>,
    #[arg(long)]
    private_data: Option<PathBuf>,
    #[arg(long)]
    solver_bin: Option<PathBuf>,
    #[arg(long)]
    solver_library: Vec<PathBuf>,
}

pub fn binaries(shared: &Path) -> Vec<&'static str> {
    static NAMES: std::sync::LazyLock<BTreeMap<String, String>> =
        std::sync::LazyLock::new(|| toml::from_str(BINARIES).expect("invalid CLI manifest"));
    NAMES
        .iter()
        .filter(|(_, marker)| marker.is_empty() || shared.join(marker).is_file())
        .map(|(name, _)| name.as_str())
        .collect()
}

fn copy(src: &Path, dst: &Path, links: bool) -> Result<()> {
    mkdir(dst)?;
    for item in fs::read_dir(src)? {
        let item = item?;
        let path = item.path();
        let new = dst.join(item.file_name());
        let kind = item.file_type()?;
        if kind.is_file() {
            fs::copy(path, new)?;
        } else if kind.is_dir() {
            copy(&path, &new, links)?;
        } else if links && kind.is_symlink() {
            symlink(fs::read_link(path)?, new)?;
        } else {
            anyhow::bail!("unexpected source entry {}", path.display());
        }
    }
    Ok(())
}

fn solver_files(binary: &Path, libraries: &[PathBuf]) -> Result<BTreeMap<String, PathBuf>> {
    let mut files = BTreeMap::from([("mf-milp".to_owned(), binary.to_owned())]);
    for path in libraries {
        let name = path
            .file_name()
            .and_then(|v| v.to_str())
            .context("invalid solver library name")?;
        ensure!(
            !name.to_lowercase().starts_with("libscip"),
            "SCIP is a validation dependency and cannot be packaged"
        );
        ensure!(
            name.starts_with("lib")
                && (name.contains(".so") || name.ends_with(".dylib"))
                && files.insert(name.to_owned(), path.clone()).is_none(),
            "Specify each solver shared library by a unique filename"
        );
    }
    ensure!(
        files.values().all(|p| p.is_absolute() && p.is_file()) && executable(binary),
        "Use absolute paths to the built solver executable and its shared libraries"
    );
    Ok(files)
}

fn check_solver(root: &Path, path: &str) -> Result<()> {
    let mut command = Command::new(root.join("bin/mf-milp"));
    command.env_clear().env("PATH", path);
    let inputs = probe(command.arg("--build-inputs"), None)?;
    let mut expected = json!({});
    for name in ["Cargo.toml", "Cargo.lock", "src/main.rs", "src/solver.rs"] {
        expected[name] = json!(fs::read_to_string(root.join("shared/solvers").join(name))?);
    }
    ensure!(
        inputs == expected,
        "Prebuilt solver differs from the reviewed solver sources or lockfile"
    );
    let problem = json!({"variables":[{"lower":0,"upper":1,"integer":true,"objective":3}],"sense":"maximize","time_limit_seconds":2});
    let claims = probe(
        Command::new(root.join("bin/mf-milp"))
            .env_clear()
            .env("PATH", path),
        Some(&problem),
    )?;
    check_claim(&claims)
}

fn check_claim(claims: &Value) -> Result<()> {
    let h = &claims["highs"];
    ensure!(
        claims.as_object().is_some_and(|c| c.len() == 1)
            && h["status"] == "optimal"
            && h["values"]
                .as_array()
                .is_some_and(|v| v.len() == 1 && v[0].as_f64() == Some(1.))
            && h["objective"].as_f64() == Some(3.)
            && h["bound"].as_f64() == Some(3.),
        "Installed solver failed its HiGHS-only check"
    );
    Ok(())
}

impl Build {
    fn inputs(&self) -> Result<BTreeMap<String, PathBuf>> {
        let data: BTreeMap<String, PathBuf> = match &self.private_data {
            Some(path) => serde_json::from_slice(&fs::read(path)?)?,
            None => BTreeMap::new(),
        };
        ensure!(
            match self.profile {
                Profile::Demo => data.is_empty(),
                Profile::Private =>
                    data.len() == DATA.len() && DATA.iter().all(|k| data.contains_key(*k)),
            },
            "Private builds require three explicit external datasets, demo accepts none"
        );
        for path in data
            .values()
            .chain([
                &self.shared,
                &self.broker,
                &self.python_runtime,
                &self.rustup_home,
                &self.cargo_home,
            ])
            .chain(self.uv_cache.iter())
        {
            directory(path)?;
        }
        for path in [&self.destination, &self.work] {
            ensure!(
                path.is_absolute()
                    && !path.try_exists()?
                    && !path.is_symlink()
                    && path.file_name().is_some()
                    && path.parent().is_some_and(|p| directory(p).is_ok()),
                "Build and installation directories must be new canonical absolute paths"
            );
            for src in [&self.shared, &self.broker, &self.python_runtime] {
                ensure!(
                    !path.starts_with(src),
                    "Build output must be outside its source inputs"
                );
            }
        }
        ensure!(
            self.destination != self.work,
            "Build scratch and final installation must be separate"
        );
        for name in ["credentials", "credentials.toml", "config", "config.toml"] {
            ensure!(
                !self.cargo_home.join(name).try_exists()?,
                "Use a build-only Cargo home without credentials/config"
            );
        }
        Ok(data)
    }

    fn command(&self, program: &Path, data: &BTreeMap<String, PathBuf>) -> Command {
        let mut cmd = Command::new(program);
        cmd.env_clear()
            .env("PATH", &self.tool_path)
            .env("LANG", "en_US.UTF-8")
            .env("HOME", self.work.join("build-home"))
            .env("TMPDIR", self.work.join("tmp"))
            .env(
                "UV_CACHE_DIR",
                self.uv_cache
                    .clone()
                    .unwrap_or_else(|| self.work.join("uv-cache")),
            )
            .env("UV_PYTHON_DOWNLOADS", "never")
            .env("UV_LINK_MODE", "copy")
            .env("CARGO_BUILD_JOBS", "2")
            .env("CARGO_INCREMENTAL", "0")
            .env("CARGO_PROFILE_DEV_DEBUG", "0")
            .env("CARGO_PROFILE_DEV_OPT_LEVEL", "2")
            .env("RAYON_NUM_THREADS", "2")
            .env("PYTHONDONTWRITEBYTECODE", "1")
            .env("CARGO_HOME", &self.cargo_home)
            .env("RUSTUP_HOME", &self.rustup_home)
            .env("CARGO_TARGET_DIR", self.work.join("target"))
            .envs(data);
        cmd
    }

    pub fn run(&self) -> Result<String> {
        let data = self.inputs()?;
        let sources = [&self.shared, &self.broker];
        for source in sources {
            release::reviewed(source, true)?;
        }
        let solver = self.shared.join("solvers/Cargo.toml").is_file();
        let files = if solver {
            solver_files(
                self.solver_bin
                    .as_deref()
                    .context("This reviewed export requires the built mf-milp executable")?,
                &self.solver_library,
            )?
        } else {
            ensure!(
                self.solver_bin.is_none() && self.solver_library.is_empty(),
                "The reviewed export does not contain the native solver source"
            );
            BTreeMap::new()
        };
        release::inventory(&self.python_runtime)?;
        ensure!(
            executable(&self.python_runtime.join("bin/python3")),
            "Python distribution lacks bin/python3"
        );
        let out = &self.destination;
        mkdir(out)?;
        mkdir(&self.work)?;
        for name in ["build-home", "tmp"] {
            mkdir(&self.work.join(name))?;
        }
        let prefix = out.join("python");
        copy(&self.python_runtime, &prefix, true)?;
        release::inventory(&prefix)?;
        let python = prefix.join("bin/python3");
        let probe_data=probe(self.command(&python,&data).args(["-I","-c","import json,sys; print(json.dumps(['.'.join(map(str,sys.version_info[:3])),sys.prefix]))"]),None)?;
        let version = fs::read_to_string(self.shared.join(".python-version"))?;
        ensure!(
            probe_data == json!([version.trim(), prefix])
                && fs::read_to_string(self.broker.join(".python-version"))?.trim()
                    == version.trim(),
            "Packaged Python version or prefix differs from the pinned standalone runtime"
        );

        let mut records = Vec::new();
        let mut run = |cmd: &mut Command, dir: &Path| -> Result<()> {
            let args = std::iter::once(cmd.get_program())
                .chain(cmd.get_args())
                .map(|v| v.to_string_lossy().into_owned())
                .collect::<Vec<_>>();
            eprintln!("Building: {}", args.join(" "));
            ensure!(
                cmd.current_dir(dir)
                    .stdout(Stdio::from(io::stderr()))
                    .status()?
                    .success(),
                "build failed: {args:?}"
            );
            records.push(args);
            Ok(())
        };
        for (src, name) in sources.into_iter().zip(COMPONENTS) {
            let dst = out.join(name);
            copy(src, &dst, false)?;
            release::reviewed(&dst, true)?;
            let mut uv = self.command(Path::new("uv"), &data);
            uv.args(["sync", "--locked", "--no-dev", "--no-editable"]);
            if self.offline {
                uv.arg("--offline");
            }
            run(uv.arg("--python").arg(&python), &dst)?;
        }
        let shared = self.work.join("shared");
        copy(&self.shared, &shared, false)?;
        release::reviewed(&shared, true)?;
        let bin = out.join("bin");
        mkdir(&bin)?;
        let mut hashes = BTreeMap::new();
        let build = |package: &str| {
            let mut cargo = self.command(Path::new("cargo"), &data);
            cargo.args(["build", "--locked"]);
            if self.offline {
                cargo.arg("--offline");
            }
            cargo.args(["-p", package]);
            cargo
        };
        let names = binaries(&shared);
        let mut main = build("cli");
        if names.contains(&"mf-broker-import") {
            main.args(["-p", "mf-broker-import"]);
        }
        if self.profile == Profile::Demo {
            main.args([
                "--features",
                "market/synthetic-data,home-cost/synthetic-data",
            ]);
        }
        for name in &names {
            main.args(["--bin", name]);
        }
        run(&mut main, &shared)?;
        let native = self.work.join("target/debug");
        for name in names {
            fs::copy(native.join(name), bin.join(name))?;
        }
        if solver {
            let mut rebalance = build("rebalance");
            if self.profile == Profile::Demo {
                rebalance.args(["-p", "market", "--features", "market/synthetic-data"]);
            }
            run(rebalance.args(["--bin", "finplan-rebalance"]), &shared)?;
            fs::copy(
                native.join("finplan-rebalance"),
                bin.join("finplan-rebalance"),
            )?;
            for (name, src) in files {
                let dst = bin.join(&name);
                fs::copy(src, &dst)?;
                hashes.insert(name, sha(&dst)?);
            }
            check_solver(out, &self.tool_path)?;
        }
        let metadata = json!({"schema_version":1,"profile":self.profile.name(),"commands":records,
            "solver_files":hashes,"python_version":version.trim(),"builder_sha256":sha(&std::env::current_exe()?)?,
            "private_data_embedded":self.profile==Profile::Private});
        fs::write(
            out.join("build.json"),
            serde_json::to_string_pretty(&metadata)? + "\n",
        )?;
        release::seal(out, self.profile)
    }
}

#[test]
fn solver_probe_rejects_other_solvers_and_inconsistent_bounds() {
    let claim = json!({"status":"optimal","objective":3,"values":[1],"bound":3});
    assert!(check_claim(&json!({"highs":claim})).is_ok());
    assert!(check_claim(&json!({"scip":claim})).is_err());
    assert!(check_claim(&json!({"highs":claim,"scip":claim})).is_err());
    for (field, wrong) in [
        ("bound", Value::Null),
        ("objective", json!(4)),
        ("values", json!([0])),
    ] {
        let mut invalid = json!({"highs":claim});
        invalid["highs"][field] = wrong;
        assert!(check_claim(&invalid).is_err());
    }
}
