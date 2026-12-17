use std::collections::{BTreeMap, BTreeSet};
use std::fs::{File, rename};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use clap::{Args, ValueEnum};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::study::bound_file;
use super::{array, hash, read_json, text, write_json};

const FLAGS: &[&str] = &[
    "--sequencer",
    "tax-aware",
    "--market_deck",
    "global-developed-with-housing",
    "--global_equity",
    "cap-weight",
    "--global_safe_asset",
    "real-tips",
    "--global_block_size",
    "120",
    "--discretionary_spending_ceiling",
    "0",
    "--withdrawal_sourcing",
    "estrada_t1",
    "--descendant_depth",
    "0",
];

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Phase {
    Search,
    Validation,
}

#[derive(Args)]
pub struct RunArgs {
    #[arg(long)]
    out: PathBuf,
    #[arg(long)]
    bin: PathBuf,
    #[arg(long)]
    phase: Phase,
    #[arg(long)]
    smoke: bool,
    #[arg(long)]
    exploratory: bool,
    #[arg(long)]
    working_directory: PathBuf,
}

fn reduce(out: &Path, binary: &Path) -> Result<Value> {
    let result = Command::new(binary)
        .arg("capacity")
        .arg(out.join("manifest.json"))
        .output()?;
    ensure!(
        result.status.success(),
        "native capacity reduction failed: {}",
        String::from_utf8_lossy(&result.stderr).trim()
    );
    Ok(serde_json::from_slice(&result.stdout)?)
}

pub(super) fn verify(out: &Path, manifest: &Value) -> Result<()> {
    for (name, digest) in manifest["files"]
        .as_object()
        .context("missing frozen input inventory")?
    {
        let file = bound_file(out, name)?;
        ensure!(
            hash(&file).is_ok_and(|actual| digest == &actual),
            "frozen input changed: {name}"
        );
    }
    Ok(())
}

fn pair(case: &Value) -> Result<(u64, u64)> {
    Ok((
        case["stock_percent"]
            .as_u64()
            .context("case missing stock percentage")?,
        case["extra_monthly_cad"]
            .as_u64()
            .context("case missing extra monthly spending")?,
    ))
}

fn confirmations(
    out: &Path,
    binary: &Path,
    cases: &[Value],
    receipt: &Value,
) -> Result<BTreeSet<(u64, u64)>> {
    let path = out.join("confirmation.json");
    if !path.try_exists()? {
        let reports = cases
            .iter()
            .filter(|case| case["phase"] == "search")
            .map(|case| {
                let directory = text(case, "directory")?;
                let path = out.join(directory).join("scores.csv.provenance.json");
                ensure!(
                    path.is_file(),
                    "complete the declared search before freezing confirmation"
                );
                Ok((directory, hash(&path)?))
            })
            .collect::<Result<BTreeMap<_, _>>>()?;
        let search = reduce(out, binary)?;
        let pairs = array(&search, "selections")?
            .iter()
            .map(|selection| &selection["search_candidate"])
            .filter(|candidate| !candidate.is_null())
            .map(pair)
            .collect::<Result<BTreeSet<_>>>()?;
        write_json(
            &path,
            &json!({
                "manifest_sha256":receipt["manifest_sha256"],
                "executable_sha256":receipt["executable_sha256"],
                "search_artifact_sha256":format!("{:x}", Sha256::digest(serde_json::to_vec(&search)?)),
                "search_receipts":reports,"pairs":pairs,
            }),
        )?;
    }
    let frozen: Value = read_json(&path)?;
    ensure!(
        ["manifest_sha256", "executable_sha256"]
            .iter()
            .all(|key| frozen[*key] == receipt[*key]),
        "confirmation receipt changed"
    );
    Ok(serde_json::from_value(frozen["pairs"].clone())?)
}

fn run_job(out: &Path, binary: &Path, working: &Path, case: &Value, receipt: &Value) -> Result<()> {
    let name = text(case, "directory")?;
    let directory = bound_file(out, name)?;
    if directory.join("scores.csv.provenance.json").is_file() {
        return Ok(());
    }
    ensure!(
        !directory.join("running.json").exists(),
        "partial or active job; inspect before retrying: {}",
        directory.display()
    );
    write_json(&directory.join("running.json"), receipt)?;
    let plan = bound_file(out, text(case, "plan")?)?;
    let mut command = Command::new(binary);
    command
        .arg("score")
        .arg("--plan")
        .arg(plan)
        .arg("--trial")
        .arg(directory.join("trial.json"))
        .args(FLAGS)
        .arg("--calibration_toml")
        .arg(out.join("calibration.toml"))
        .arg("--lifecycle_template")
        .arg(out.join("lifecycle.yaml"));
    if case["assumption"] == "equity_real_2pct" {
        command.args(["--equity_real_drift", "0.02"]);
    }
    let status = command
        .arg("--trace_csv")
        .arg(directory.join("trace.csv"))
        .arg("--per_path_csv")
        .arg(directory.join("scores.csv"))
        .current_dir(working)
        .stdout(File::create_new(directory.join("score.json"))?)
        .stderr(File::create_new(directory.join("run.log"))?)
        .status()?;
    ensure!(
        status.success(),
        "native scoring failed ({status}); inspect {}",
        directory.display()
    );
    println!("completed {name}");
    std::io::stdout().flush()?;
    Ok(())
}

pub fn execute(args: RunArgs) -> Result<()> {
    let out = args.out.canonicalize()?;
    let manifest_path = out.join("manifest.json");
    let manifest: Value = read_json(&manifest_path)?;
    verify(&out, &manifest)?;
    ensure!(
        !args.exploratory || args.phase == Phase::Search,
        "exploratory execution is search only; confirmation needs household criteria"
    );
    ensure!(
        manifest["preferences_confirmed"] == true || args.smoke || args.exploratory,
        "confirm the life/spending contract and probability limit before the full study"
    );
    crate::capacity::validate_execution(&out, &manifest)?;
    let binary = args.bin.canonicalize()?;
    let receipt =
        json!({"manifest_sha256":hash(&manifest_path)?,"executable_sha256":hash(&binary)?});
    let start = out.join("started.json");
    if start.exists() {
        ensure!(
            read_json::<Value>(&start)? == receipt,
            "resuming requires the identical engine and manifest"
        );
    } else {
        write_json(&start, &receipt)?;
    }
    let cases = array(&manifest, "cases")?;
    let jobs = if args.phase == Phase::Validation {
        let pairs = confirmations(&out, &binary, cases, &receipt)?;
        cases
            .iter()
            .filter(|case| case["phase"] == "validation")
            .filter_map(|case| match pair(case) {
                Ok(pair) if pairs.contains(&pair) => Some(Ok(case)),
                Ok(_) => None,
                Err(error) => Some(Err(error)),
            })
            .collect::<Result<Vec<_>>>()?
    } else {
        cases
            .iter()
            .filter(|case| case["phase"] == "search")
            .collect()
    };
    let count = if args.smoke {
        ensure!(
            args.phase == Phase::Search && array(&manifest, "search_seeds")?.len() <= 2,
            "smoke requires a separate study with at most two search seeds"
        );
        1
    } else {
        jobs.len()
    };
    for case in jobs.into_iter().take(count) {
        run_job(&out, &binary, &args.working_directory, case, &receipt)?;
    }
    let artifact = reduce(&out, &binary)?;
    let mut temporary = tempfile::NamedTempFile::new_in(&out)?;
    {
        let mut writer = BufWriter::new(temporary.as_file_mut());
        serde_json::to_writer_pretty(&mut writer, &artifact)?;
        writeln!(writer)?;
        writer.flush()?;
    }
    // Same-directory rename publishes the completed reducer artifact at once.
    rename(temporary.path(), out.join("capacity.json"))?;
    Ok(())
}
