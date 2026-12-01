//! `finplan plan-view` — emit the MATERIALIZED priority ladder as JSON.
//!
//! Thin CLI wrapper over the [`read_model`] crate (ADR 0077): the read-model
//! types + materialization logic are canonical there (and `ts-rs`-exported for
//! the webapp), so this subcommand and the axum webserver render byte-identical
//! views. See `read_model::build_plan_view` for what "materialized" means
//! (children expanded, housing `flex_tiers` desugared into the goal ladder,
//! essentials broken down, uncertainty facets surfaced).

use anyhow::Context;
use clap::Args;

#[derive(Args)]
pub struct PlanViewArgs {
    /// Path to the household plan YAML.
    #[arg(long)]
    pub plan: std::path::PathBuf,
    /// The strategy the household is running (e.g. `tpawg-with-housing`).
    /// Free-form label: the strategy is a run choice, not part of the plan, so
    /// the view renders whatever it is told it is running. Absent ⇒ omitted.
    #[arg(long)]
    pub strategy: Option<String>,
}

pub fn run(args: PlanViewArgs) -> anyhow::Result<()> {
    // No rebalance recommendation here: this feeds the per-corner `corners.json`
    // the Plan tab renders (structure only). E* enters via the OPTIMIZE tab's
    // live `/api/plan-view?e_star=` read, not the static corner bundle — the
    // objective is inert without E*.
    let pv = read_model::build_plan_view(&args.plan, args.strategy, None, Default::default())
        .with_context(|| format!("building plan-view for {}", args.plan.display()))?;
    println!("{}", serde_json::to_string_pretty(&pv)?);
    Ok(())
}
