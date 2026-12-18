//! Interactive, deliberately bounded TPAW policy comparison.
//!
//! Uses the existing TPAW arithmetic on supplied paired observations. This is
//! a separate approximation, never a replacement receipt for the native
//! accounting.
use anyhow::Result;
use clap::{Args, Subcommand};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::path::PathBuf;

#[path = "tpaw_compare_policies.rs"]
mod compare_policies;
#[path = "tpaw_goals.rs"]
mod goals;

#[derive(Args)]
pub struct PreviewArgs {
    #[command(subcommand)]
    command: PreviewCommand,
}
#[derive(Subcommand)]
enum PreviewCommand {
    /// Compare scheduled 90/10 and 80/20 with adaptive TPAW on supplied paired observations.
    ComparePolicies {
        #[arg(long)]
        request: PathBuf,
        /// Run independent paired paths on this many workers.
        #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u32).range(1..=64))]
        workers: u32,
    },
}
fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
#[derive(Serialize)]
struct Quantiles {
    p10: f64,
    p50: f64,
    p90: f64,
}
fn quantiles(mut values: Vec<f64>) -> Quantiles {
    values.sort_by(f64::total_cmp);
    let at = |q: f64| values[((values.len() - 1) as f64 * q).round() as usize];
    Quantiles {
        p10: at(0.1),
        p50: at(0.5),
        p90: at(0.9),
    }
}

pub fn run(args: PreviewArgs) -> Result<()> {
    let value = match args.command {
        PreviewCommand::ComparePolicies { request, workers } => {
            let bytes = std::fs::read(request)?;
            let mut report =
                compare_policies::compare(serde_json::from_slice(&bytes)?, workers as usize)?;
            report["input_sha256"] = digest(&bytes).into();
            report
        }
    };
    println!("{}", serde_json::to_string(&value)?);
    Ok(())
}
