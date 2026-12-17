//! Reproducible, resumable opening-trade benchmark using invented inputs.

mod process;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use anyhow::{Context, Result, bail, ensure};
use clap::Parser;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use tempfile::NamedTempFile;

const PLAN: &str = r#"evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: 1980, sex: female}]
accounts: [{name: broker, owner: alice, type: taxable, lots_file: lots.csv}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 30000, end_year: 2085}]
  flexible: [{name: travel, amount_per_yr: 12000, end_year: 2085}]
goals:
  - id: travel
    priority: 1
    binds: [{lines: [travel]}]
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic benchmark
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: synthetic}
  tax_paid_cad: {}
  remaining_income: {}
"#;

#[derive(Parser)]
#[command(about = "Run a resumable native benchmark on invented opening trades")]
struct Args {
    #[arg(long)]
    binary: PathBuf,
    #[arg(long)]
    output: PathBuf,
    #[arg(long, num_args = 1.., default_values = ["8", "32"], value_parser = clap::value_parser!(u32).range(2..=4096))]
    paths: Vec<u32>,
    #[arg(long, num_args = 1.., default_values = ["1", "2"], value_parser = clap::value_parser!(u32).range(1..))]
    workers: Vec<u32>,
}

fn fixture() -> Result<BTreeMap<&'static str, Vec<u8>>> {
    const STOCKS: [&str; 4] = ["AAPL", "MSFT", "AMZN", "GOOG"];
    let mut csv = Vec::new();
    writeln!(
        csv,
        "Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass"
    )?;
    let mut lots = Vec::new();
    for index in 0..140 {
        let (symbol, cost) = if index < 120 {
            (STOCKS[index % 4], if index % 3 == 0 { 12000 } else { 8000 })
        } else {
            ("VGSH", 10000)
        };
        writeln!(
            csv,
            "{symbol},100,10000,{cost},20200102;120000,20200102;120000,STK"
        )?;
        lots.push(json!({
            "symbol":symbol, "quantity":100, "value_usd":10000,
            "basis_usd":cost,"basis_cad": f64::from(cost) / 0.73,
            "acquired":"2020-01-02",
        }));
    }
    let trades = json!({
        "schema_version":2, "account":"broker", "as_of":"2026-10-05", "source_revision":"a".repeat(64),
        "cash_usd":0, "cad_per_usd":1.5, "lots":lots,
        "candidates":[
           {"id":"baseline","sales":[],"buys":[],"fees_usd":0},
           {"id":"harvest","sales":[{"lot":0,"fraction":1}],
            "buys":[{"symbol":"VTI","quantity":99,"value_usd":9999}],"fees_usd":1},
        ],
    });
    let relative = (0..24)
        .map(|i| if i % 2 == 0 { 0.97 } else { 1.03 })
        .collect::<Vec<_>>();
    let mut securities: BTreeMap<_, _> = STOCKS
        .into_iter()
        .map(|symbol| (symbol, &relative))
        .collect();
    let flat = vec![1.0; 24];
    securities.extend(
        ["VT", "VTI", "SYNTH_STOCKS"]
            .into_iter()
            .map(|symbol| (symbol, &flat)),
    );
    let risk = json!({
        "schema_version":1,"method":"empirical-relative-gross-core-bootstrap-v2","calibrated_on":"2026-10-05",
        "block_months":3, "months":(0..24).map(|i| i.to_string()).collect::<Vec<_>>(),
        "securities":securities,"provenance":{"synthetic":true},
    });
    Ok(BTreeMap::from([
        ("lots.csv", csv),
        ("plan.yaml", PLAN.as_bytes().to_vec()),
        ("trades.json", serde_json::to_vec(&trades)?),
        ("risk.json", serde_json::to_vec(&risk)?),
    ]))
}

fn digest_bytes(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn digest(path: &Path) -> Result<String> {
    let mut file = File::open(path).with_context(|| format!("reading {}", path.display()))?;
    let mut hasher = Sha256::new();
    io::copy(&mut file, &mut hasher).with_context(|| format!("hashing {}", path.display()))?;
    Ok(format!("{:x}", hasher.finalize()))
}

fn install(path: &Path, contents: &[u8]) -> Result<()> {
    let folder = path
        .parent()
        .context("benchmark artifact has no parent directory")?;
    let mut temp = NamedTempFile::new_in(folder)?;
    temp.write_all(contents)?;
    temp.as_file().sync_all()?;
    temp.persist(path)?;
    Ok(())
}

fn json_file(path: &Path) -> Result<Value> {
    let context = || format!("reading benchmark JSON {}", path.display());
    serde_json::from_reader(BufReader::new(File::open(path).with_context(context)?))
        .with_context(context)
}

fn json_install(path: &Path, value: &Value) -> Result<()> {
    install(path, &serde_json::to_vec_pretty(value)?)
        .with_context(|| format!("writing benchmark artifact {}", path.display()))
}

fn inventory(
    base: &Path,
    directory: &Path,
    data: bool,
    found: &mut BTreeMap<String, String>,
) -> Result<()> {
    for entry in
        fs::read_dir(directory).with_context(|| format!("reading {}", directory.display()))?
    {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if data && kind.is_dir() {
            inventory(base, &path, data, found)?;
        }
        if !kind.is_file()
            || (data && path.extension().is_none_or(|suffix| suffix != "toml"))
            || (!data && entry.file_name() == "receipt.json")
        {
            continue;
        }
        let name = path
            .strip_prefix(base)?
            .to_str()
            .context("Non-UTF-8 benchmark artifact path")?;
        found.insert(name.to_owned(), digest(&path)?);
    }
    Ok(())
}

fn outcomes(path: &Path, seeds: &[u32]) -> Result<Vec<Value>> {
    let lines = BufReader::new(File::open(path)?).lines();
    let rows = lines
        .map(|line| -> Result<_> {
            let row: Value = serde_json::from_str(&line?)?;
            let records = row
                .get("per_path")
                .and_then(Value::as_array)
                .context("Native score omitted per-path outcomes")?;
            ensure!(
                records
                    .iter()
                    .map(|entry| entry["seed"].as_u64())
                    .eq(seeds.iter().map(|&seed| Some(u64::from(seed)))),
                "Native seed roster mismatch"
            );
            Ok(Value::Array(records.clone()))
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        rows.len() == 3 && rows[0] == rows[1],
        "Native no-op parity failed"
    );
    Ok(rows)
}

fn run_job(
    binary: &Path,
    output: &Path,
    data: &Path,
    paths: u32,
    workers: u32,
) -> Result<(Value, Vec<Value>)> {
    process::check_cancelled()?;
    let folder = output.join(format!("{paths}p-{workers}w"));
    fs::create_dir_all(&folder)?;
    let receipt = folder.join("receipt.json");
    let score = folder.join("score.jsonl");
    let seeds = (42..42 + paths).collect::<Vec<_>>();
    let mut files = BTreeMap::new();
    if receipt.try_exists()? {
        let prior = json_file(&receipt)?;
        inventory(&folder, &folder, false, &mut files)?;
        ensure!(
            prior["paths"] == paths
                && prior["workers"] == workers
                && prior["seconds"].as_f64().is_some()
                && prior["files"] == json!(files),
            "Completed benchmark artifact changed"
        );
        return Ok((prior, outcomes(&score, &seeds)?));
    }
    let trial = folder.join("trial.json");
    json_install(
        &trial,
        &json!({
            "strategy":"fixed-e90",
            "params":{"gamma":4,"additional_spending_tilt":0,"time_preference":0.01},
            "seeds":seeds,"tail_alpha":0.1,
        }),
    )?;
    let csv = folder.join("scores.csv");
    if csv.try_exists()? {
        fs::remove_file(&csv)?;
    }
    let stderr = folder.join("stderr.log");
    let started = Instant::now();
    let mut command = Command::new(binary);
    command
        .arg("score")
        .arg("--plan")
        .arg(output.join("plan.yaml"))
        .arg("--trial")
        .arg(&trial)
        .arg("--opening_trades")
        .arg(output.join("trades.json"))
        .arg("--security_risk")
        .arg(output.join("risk.json"))
        .arg("--emit_per_path")
        .arg("--per_path_csv")
        .arg(&csv)
        .env("MERRILLFRONT_MODE", "demo")
        .env(
            "MERRILLFRONT_MORTALITY_TABLE",
            data.join("mortality/statcan_life_table_2026.toml"),
        )
        .env("MERRILLFRONT_DISABILITY_DIR", data.join("disability"))
        .env("MERRILLFRONT_UNEMPLOYMENT_DIR", data.join("unemployment"))
        .env("RAYON_NUM_THREADS", workers.to_string())
        .stdout(File::create(&score)?)
        .stderr(File::create(&stderr)?);
    ensure!(
        process::run(command)?.success(),
        "Native benchmark failed; see {}",
        stderr.display()
    );
    process::check_cancelled()?;
    let results = outcomes(&score, &seeds)?;
    inventory(&folder, &folder, false, &mut files)?;
    let seconds = started.elapsed().as_secs_f64();
    let record = json!({"paths":paths,"workers":workers,"seconds":seconds,"files":files});
    json_install(&receipt, &record)?;
    println!(
        "{}",
        json!({"paths":paths,"workers":workers,"seconds":seconds})
    );
    io::stdout().flush()?;
    Ok((record, results))
}

fn run(args: Args) -> Result<()> {
    process::install_signal_handlers()?;
    fs::create_dir_all(&args.output)?;
    let output = args.output.canonicalize()?;
    let lock = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(output.join(".lock"))?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(TryLockError::WouldBlock) => {
            bail!("Benchmark is already running in this output directory")
        }
        Err(TryLockError::Error(error)) => return Err(error).context("locking benchmark output"),
    }
    ensure!(
        args.paths.iter().collect::<BTreeSet<_>>().len() == args.paths.len()
            && args.workers.iter().collect::<BTreeSet<_>>().len() == args.workers.len(),
        "Duplicate benchmark jobs"
    );
    let binary = args
        .binary
        .canonicalize()
        .context("locating native benchmark executable")?;
    let data = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../crates/sim/data")
        .canonicalize()?;
    let mut runtime_hashes = BTreeMap::new();
    inventory(&data, &data, true, &mut runtime_hashes)?;
    ensure!(
        !runtime_hashes.is_empty(),
        "Synthetic benchmark needs the vendored lifecycle tables"
    );
    let executable_sha = digest(&binary)?;
    let inputs = fixture()?;
    let hashes: BTreeMap<_, _> = inputs
        .iter()
        .map(|(&name, bytes)| (name, digest_bytes(bytes)))
        .collect();
    let identity = json!({
        "schema_version":1,"synthetic":true,"executable_sha256":executable_sha,
        "runner_sha256":digest(&env::current_exe()?)?,
        "inputs":hashes,"runtime_data":runtime_hashes,"paths":args.paths,"workers":args.workers,
    });
    let manifest = output.join("manifest.json");
    if manifest.try_exists()? {
        ensure!(
            json_file(&manifest)? == identity,
            "Benchmark identity changed; choose a fresh output directory"
        );
    }
    for (name, content) in inputs {
        let path = output.join(name);
        if path.try_exists()? {
            ensure!(
                digest(&path)? == hashes[name],
                "Benchmark input was changed: {name}"
            );
        } else {
            install(&path, &content)?;
        }
    }
    json_install(&manifest, &identity)?;
    let mut completed = Vec::new();
    for paths in args.paths {
        let mut baseline = None;
        for &workers in &args.workers {
            let (record, results) = run_job(&binary, &output, &data, paths, workers)?;
            if let Some(baseline) = &baseline {
                ensure!(
                    &results == baseline,
                    "Worker-count parity failed ({paths} paths)"
                );
            } else {
                baseline = Some(results);
            }
            completed.push(json!({"paths":paths,"workers":workers,"seconds":record["seconds"]}));
        }
    }
    process::check_cancelled()?;
    ensure!(
        digest(&binary)? == executable_sha,
        "Executable changed during benchmark"
    );
    let mut current_data = BTreeMap::new();
    inventory(&data, &data, true, &mut current_data)?;
    ensure!(
        current_data == runtime_hashes,
        "Runtime data changed during benchmark"
    );
    for (name, expected) in hashes {
        ensure!(
            digest(&output.join(name))? == expected,
            "Benchmark input was changed: {name}"
        );
    }
    json_install(
        &output.join("summary.json"),
        &json!({
            "identity":identity, "complete":true, "worker_parity":true, "runs":completed,
        }),
    )?;
    Ok(())
}

fn main() -> ExitCode {
    match run(Args::parse()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error:#}");
            ExitCode::FAILURE
        }
    }
}
