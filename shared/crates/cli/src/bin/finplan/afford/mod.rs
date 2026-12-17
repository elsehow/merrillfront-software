//! `finplan afford` — aggregate scoring artifacts into `grid_afford.json`.
//!
//! The grid answers "how much can we give the kids?": for each LIFE (a cell of
//! the kids × home × retire grid) it carries that life's futures as
//! `(net worth at 2057, terminal wealth)` pairs plus the reserve those futures
//! must cover. The affordable gift per child is
//! `max(0, W2057 − reserve) / kids`.
//!
//! `stage-nogift` removes both scheduled gifts and their goals from staged
//! plans before simulation, so the reserve excludes those gifts. `reduce`
//! reads one scored cell, `grid` assembles the cells and `verify` checks
//! completeness, numeric ranges and provenance.

mod grid;
mod reduce;
mod stage;
mod verify;

use clap::{Args, Subcommand};

#[derive(Args)]
pub struct AffordArgs {
    #[command(subcommand)]
    command: AffordCommand,
}

#[derive(Subcommand)]
enum AffordCommand {
    /// Stage the corner plans and their relative assets without the scheduled gifts.
    #[command(name = "stage-nogift")]
    Stage(stage::StageArgs),
    /// Check a completed grid, including the minimum number of futures.
    Verify(verify::VerifyArgs),
    /// Fold one swept cell's `scores.csv` + `trace.csv` into its
    /// `grid_afford.json` cell block.
    Reduce(reduce::ReduceArgs),
    /// Aggregate reduced cells into `grid_afford.json`.
    Grid(grid::GridArgs),
}

pub fn run(args: AffordArgs) -> anyhow::Result<()> {
    match args.command {
        AffordCommand::Stage(a) => stage::run(a),
        AffordCommand::Verify(a) => verify::run(a),
        AffordCommand::Reduce(a) => reduce::run(a),
        AffordCommand::Grid(a) => grid::run(a),
    }
}
