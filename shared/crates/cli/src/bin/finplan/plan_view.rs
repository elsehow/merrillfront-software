//! `finplan plan-view` — emit the MATERIALIZED priority ladder as JSON.
//!
//! Uses [`read_model`] (ADR 0077) to expand children, turn housing `flex_tiers`
//! into goal rungs, itemize essential expenses, and identify uncertainty facets.

use anyhow::Context;
use clap::Args;

#[derive(Args)]
pub struct PlanViewArgs {
    /// Path to the household plan YAML.
    #[arg(long)]
    pub plan: std::path::PathBuf,
    /// The strategy the household is running (e.g. `conditional-plan`).
    /// Free-form label: the strategy is a run choice, not part of the plan, so
    /// the view renders whatever it is told it is running. Absent ⇒ omitted.
    #[arg(long)]
    pub strategy: Option<String>,
}

pub fn run(args: PlanViewArgs) -> anyhow::Result<()> {
    let pv = read_model::build_plan_view(&args.plan, args.strategy, None, Default::default())
        .with_context(|| format!("building plan-view for {}", args.plan.display()))?;
    println!("{}", serde_json::to_string_pretty(&pv)?);
    Ok(())
}
