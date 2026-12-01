//! Offline adapter to the shared typed projection. Does not load a plan or trade.
use clap::Args;
use std::path::PathBuf;
use tax_optimize::composition::{ProjectionRequest, project};

#[derive(Args)]
pub struct CompositionArgs {
    /// JSON request with pinned composition, marked holdings and allocation.
    #[arg(long)]
    pub request: PathBuf,
}

pub fn paper(args: CompositionArgs) -> anyhow::Result<()> {
    anyhow::ensure!(
        domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
        "Paper composition search requires explicit demo mode and invented zero-friction inputs"
    );
    let request: tax_optimize::composition_paper::PaperRequest =
        serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::composition_paper::search(&request)?)?
    );
    Ok(())
}

pub fn run(args: CompositionArgs) -> anyhow::Result<()> {
    let request: ProjectionRequest = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!("{}", serde_json::to_string_pretty(&project(&request)?)?);
    Ok(())
}

pub fn optimizer(args: CompositionArgs) -> anyhow::Result<()> {
    let request = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::composition_optimizer::prepare(&request)?)?
    );
    Ok(())
}

pub fn review(args: CompositionArgs) -> anyhow::Result<()> {
    let request = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::composition_optimizer::review(&request)?)?
    );
    Ok(())
}

pub fn scenario(args: CompositionArgs) -> anyhow::Result<()> {
    anyhow::ensure!(
        domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
        "Approximation scenario requires demo mode"
    );
    let request = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::composition_scenario::compile(request)?)?
    );
    Ok(())
}

pub fn sensitivity(args: CompositionArgs) -> anyhow::Result<()> {
    let request = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::composition_scenario::sensitivity(request)?)?
    );
    Ok(())
}

pub fn basket(args: CompositionArgs) -> anyhow::Result<()> {
    anyhow::ensure!(
        domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
        "Provider basket diagnostics require demo mode"
    );
    let request = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::composition_scenario::basket_diagnostic(
            request
        )?)?
    );
    Ok(())
}

pub fn warnings(args: CompositionArgs) -> anyhow::Result<()> {
    let request = serde_json::from_slice(&std::fs::read(args.request)?)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&tax_optimize::rebalance_warnings::assess(request)?)?
    );
    Ok(())
}
