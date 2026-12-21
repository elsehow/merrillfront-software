//! The forecaster's program: `tpaw-preview compare-policies --request FILE`.
use clap::{Parser, Subcommand};
#[path = "finplan_tpaw_preview/tpaw_preview.rs"]
mod tpaw_preview;

#[derive(Parser)]
struct Args {
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    TpawPreview(tpaw_preview::PreviewArgs),
}
fn main() -> anyhow::Result<()> {
    match Args::parse().command {
        Command::TpawPreview(args) => tpaw_preview::run(args),
    }
}
