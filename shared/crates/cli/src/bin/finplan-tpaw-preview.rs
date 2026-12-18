//! Small launcher for the interactive preview; shares the exact finplan command.
//! Keeping this executable separate avoids rebuilding the full scoring CLI to
//! deploy an interactive planning change.
use clap::{Parser, Subcommand};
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
}
fn main() -> anyhow::Result<()> {
    match Args::parse().command {
        Command::TpawPreview(args) => tpaw_preview::run(args),
    }
}
