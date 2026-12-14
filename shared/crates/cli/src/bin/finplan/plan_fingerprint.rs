//! `finplan plan-fingerprint` — print a plan's ADR 0108 §4 identity hash.
//!
//! Run receipts can record the fingerprint of the exact plan and referenced
//! inputs used for evaluation. Output is a single JSON object with `plan_hash`.

use anyhow::{Context, Result};
use clap::Args;
use std::path::PathBuf;

#[derive(Args)]
pub struct PlanFingerprintArgs {
    /// Path to the plan YAML.
    pub plan: PathBuf,
    /// Include native-discovered source dependencies for private backup verification.
    #[arg(long)]
    pub source_files: bool,
}

pub fn run(args: PlanFingerprintArgs) -> Result<()> {
    let hash = plan_loader::plan_fingerprint(&args.plan)
        .with_context(|| format!("fingerprinting {}", args.plan.display()))?;
    let mut output = serde_json::json!({ "plan_hash": hash });
    if args.source_files {
        output["source_files"] =
            serde_json::to_value(plan_loader::fingerprint::plan_source_files(&args.plan)?)?;
    }
    println!("{output}");
    Ok(())
}
