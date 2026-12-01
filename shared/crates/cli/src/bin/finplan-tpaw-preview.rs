//! Small launcher for the interactive preview; shares the exact finplan command.
//! Keeping this executable separate avoids rebuilding the full scoring CLI to
//! deploy an interactive planning change.
use clap::{Parser, Subcommand};
#[path = "finplan/market_inputs.rs"]
mod market_inputs;
#[path = "finplan/score/opening_trades.rs"]
#[allow(dead_code)] // The preview uses validation/valuation, not trade execution.
mod opening_trades;
#[path = "finplan/tax_inputs.rs"]
mod tax_inputs;
#[path = "finplan/tpaw_preview.rs"]
mod tpaw_preview;

#[derive(Parser)]
struct Args {
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    TpawPreview(tpaw_preview::PreviewArgs),
    MarketInputs(market_inputs::Args),
}
fn main() -> anyhow::Result<()> {
    match Args::parse().command {
        Command::TpawPreview(args) => tpaw_preview::run(args),
        Command::MarketInputs(args) => market_inputs::run(args),
    }
}
