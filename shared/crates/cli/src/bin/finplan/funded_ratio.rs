//! `finplan funded-ratio` — the deterministic funded-ratio SCREEN (ADR 0125).
//!
//! A balance-sheet feasibility check ahead of the MC essentials gate:
//! PV(dedicated wealth + net-of-tax income) vs PV(essential liabilities +
//! purchase outlays) on the flat safe real curve. Emits the
//! [`read_model::funded_ratio::FundedRatioView`] JSON to stdout — component
//! breakdown + `verdict: dead|near|safe`. A SCREEN, never a verdict: study
//! scripts skip the multi-minute 2000p `score` cell only on `dead`/`safe`,
//! and still run every `near` cell.
//!
//! Runs in milliseconds on the same inputs the `score` call takes
//! (`--plan <corner.yaml> --housing_buy_rung <n>`), so boundary walks and
//! cap studies can screen a whole grid before paying for MC.

use anyhow::Context;
use clap::Args;
use read_model::funded_ratio::{FundedRatioParams, build_funded_ratio};

#[derive(Args)]
pub struct FundedRatioArgs {
    /// Path to the household plan YAML (a corner instance works directly).
    #[arg(long)]
    pub plan: std::path::PathBuf,
    /// Buy scenario: engage the auto-buy ladder at this rung (1-based),
    /// matching `finplan score --housing_buy_rung`. Absent ⇒ rent base case.
    #[arg(long = "housing_buy_rung")]
    pub housing_buy_rung: Option<u8>,
    /// Flat safe real discount rate (annual). Default = the historical safe
    /// real mean the funding-ratio example anchored on.
    #[arg(long = "discount_rate", default_value_t = 0.0219)]
    pub discount_rate: f64,
    /// All-in real mortgage coupon (annual, spread included). Default = the
    /// calibrated SYNTH_CA_RATE mortgage level.
    #[arg(long = "mortgage_rate", default_value_t = 0.045)]
    pub mortgage_rate: f64,
    /// Screen band override: ratio at or below ⇒ `dead`.
    #[arg(long = "dead_below", default_value_t = read_model::funded_ratio::DEFAULT_DEAD_BELOW)]
    pub dead_below: f64,
    /// Screen band override: ratio at or above ⇒ `safe`.
    #[arg(long = "safe_above", default_value_t = read_model::funded_ratio::DEFAULT_SAFE_ABOVE)]
    pub safe_above: f64,
}

pub fn run(args: FundedRatioArgs) -> anyhow::Result<()> {
    let compiled = plan_loader::load_plan(&args.plan)
        .with_context(|| format!("compiling plan {}", args.plan.display()))?;

    // Starting wealth: sum of per-account market values (lots-backed accounts
    // resolve through `account_allocation`, ADR 0107), else the scalar.
    let raw = plan_loader::load_plan_schema(&args.plan)
        .with_context(|| format!("loading plan schema {}", args.plan.display()))?;
    let plan_dir = args.plan.parent();
    let wealth_usd = if let Some(accounts) = raw.accounts.as_ref() {
        accounts
            .iter()
            .map(|a| plan_loader::account_allocation(a, plan_dir).map(|al| al.total_usd()))
            .sum::<Result<f64, _>>()?
    } else {
        raw.initial_wealth
    };

    let params = FundedRatioParams {
        discount_rate_annual: args.discount_rate,
        mortgage_rate_annual: args.mortgage_rate,
        buy_rung: args.housing_buy_rung,
        dead_below: args.dead_below,
        safe_above: args.safe_above,
    };
    let view = build_funded_ratio(&compiled.log, wealth_usd, &params)?;
    println!("{}", serde_json::to_string_pretty(&view)?);
    Ok(())
}
