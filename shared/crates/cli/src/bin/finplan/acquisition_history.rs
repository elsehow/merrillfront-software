//! Offline evidence inspection; no household/tax eligibility or plan mutation.
use anyhow::Context;
use std::path::PathBuf;

#[derive(clap::Args)]
pub struct Args {
    /// Read model produced by tools/facts/acquisition_history.py; '-' reads stdin.
    #[arg(long)]
    history: PathBuf,
    /// Bind verified position rows to this adopted native plan, without scoring.
    #[arg(long)]
    plan: Option<PathBuf>,
}

pub fn run(args: Args) -> anyhow::Result<()> {
    use sha2::{Digest, Sha256};
    let bytes = if args.history.as_os_str() == "-" {
        use std::io::Read;
        let mut bytes = Vec::new();
        std::io::stdin().read_to_end(&mut bytes)?;
        bytes
    } else {
        std::fs::read(&args.history).context("reading acquisition evidence")?
    };
    let report: portfolio::acquisition_history::Report = serde_json::from_slice(&bytes)?;
    let inventory = report.reconcile().map_err(anyhow::Error::msg)?;
    let bound_opening = args
        .plan
        .as_ref()
        .map(|path| -> anyhow::Result<_> {
            let fingerprint = plan_loader::plan_fingerprint(path)?;
            let loaded = plan_loader::load_plan(path)?;
            let at = sim::horizon::horizon_from_log(&loaded.log).start_at.date();
            let bound = report
                .bind_opening(&loaded.log, at)
                .map_err(anyhow::Error::msg)?;
            anyhow::ensure!(
                plan_loader::plan_fingerprint(path)? == fingerprint,
                "adopted plan inputs changed during acquisition binding"
            );
            Ok(serde_json::json!({"plan_fingerprint":fingerprint,"book":bound}))
        })
        .transpose()?;
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "schema_version":1, "kind":"reported_acquisition_inventory",
            "input_sha256":format!("{:x}", Sha256::digest(&bytes)),
            "source_statement_sha256":report.source.statement_sha256,
            "source_positions_sha256":report.source.positions_sha256,
            "coverage":report.coverage, "inventory":inventory,
            "bound_opening":bound_opening,
            "source_bundle_reverified":false, "tax_eligibility_evaluated":false,
            "execution_authority":false,
        }))?
    );
    Ok(())
}
