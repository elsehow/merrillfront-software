//! `finplan afford` — the affordability grid the web app's front door reads
//! (`web/public/grid_afford.json`, tk sv3h0y).
//!
//! The grid answers "how much can we give the kids?": for each LIFE (a cell of
//! the kids × home × retire grid) it carries that life's futures as
//! `(net worth at 2057, terminal wealth)` pairs plus the reserve those futures
//! must cover, and the viewer derives the gift live as
//! `max(0, W2057 − reserve) / kids`.
//!
//! The grid had no generator in this repo — it was built by scratchpad scripts
//! on a box, so the artifact could be *read* but not *rebuilt*, and it silently
//! aged past the engine that produced it. These two subcommands put the
//! reduction in the tree next to the pipeline that feeds it:
//!
//! - `afford reduce` folds ONE swept cell (`scores.csv` + `trace.csv`) into that
//!   cell's block. Pure over the two CSVs — no plan, no sim, no network — so it
//!   is unit-testable and rerunnable without re-scoring.
//! - `afford grid` aggregates the reduced cells into `grid_afford.json` with the
//!   fixed histogram bins and a provenance block.
//!
//! `tools/afford/sweep.sh` is the orchestrator that runs the sweep and calls
//! both. See that script for the run contract.

mod grid;
mod reduce;

use clap::{Args, Subcommand};

#[derive(Args)]
pub struct AffordArgs {
    #[command(subcommand)]
    command: AffordCommand,
}

#[derive(Subcommand)]
enum AffordCommand {
    /// Fold one swept cell's `scores.csv` + `trace.csv` into its
    /// `grid_afford.json` cell block.
    Reduce(reduce::ReduceArgs),
    /// Aggregate reduced cells into `grid_afford.json`.
    Grid(grid::GridArgs),
}

pub fn run(args: AffordArgs) -> anyhow::Result<()> {
    match args.command {
        AffordCommand::Reduce(a) => reduce::run(a),
        AffordCommand::Grid(a) => grid::run(a),
    }
}
