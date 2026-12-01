//! Retained paired outcomes -> the same native goal scorer used by trade-compare.
//! Missing preferences/capabilities are reported, never replaced by defaults.
use anyhow::{Result, ensure};
use scoring::goal_utility::{Profile, packet};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::path::PathBuf;

#[derive(clap::Args)]
pub struct Args {
    #[arg(long)]
    input: PathBuf,
    #[arg(long)]
    reference: String,
    #[arg(long)]
    candidate: String,
    /// Omission reports missing preferences; it never assigns equal weights.
    #[arg(long)]
    profile: Option<PathBuf>,
    /// Verify exact retained bytes against a separately recorded file hash.
    #[arg(long)]
    expected_input_sha256: Option<String>,
    /// Number of predeclared comparisons sharing the sampling error budget.
    #[arg(long, default_value_t = 1)]
    family_pairs: usize,
    /// Explicit assumed absolute error per path utility; absent = unqualified.
    #[arg(long)]
    utility_error_bound: Option<f64>,
}

pub fn run(args: Args) -> Result<()> {
    let bytes = std::fs::read(&args.input)?;
    let hash = format!("{:x}", Sha256::digest(&bytes));
    if let Some(expected) = &args.expected_input_sha256 {
        ensure!(*expected == hash, "retained input file hash differs");
    }
    let input: Value = serde_json::from_slice(&bytes)?;
    let profile_bytes = args.profile.as_ref().map(std::fs::read).transpose()?;
    let profile: Option<Profile> = profile_bytes
        .as_ref()
        .map(|b| serde_json::from_slice(b))
        .transpose()?;
    let mut result = packet::compare(
        &input,
        &args.reference,
        &args.candidate,
        profile.as_ref(),
        packet::Options {
            family_pairs: args.family_pairs,
            utility_error_bound: args.utility_error_bound,
        },
    )?;
    result["input_file_sha256"] = json!(hash);
    result["input_path"] = json!(args.input);
    result["expected_input_hash_verified"] = json!(args.expected_input_sha256.is_some());
    result["profile_file_sha256"] = json!(
        profile_bytes
            .as_ref()
            .map(|b| format!("{:x}", Sha256::digest(b)))
    );
    result["evaluator_sha256"] = json!(crate::score_provenance::hash_file(
        &std::env::current_exe()?
    )?);
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}
