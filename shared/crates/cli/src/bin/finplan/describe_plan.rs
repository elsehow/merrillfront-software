//! `finplan describe-plan` — emit plan-derived aggregates for BO ref-point.
//!
//! Phase 2 BO driver derives qNEHVI reference point from horizon +
//! essential + flex aggregates. Implementing this in Rust avoids
//! duplicating the plan time-series buildup in Python.
//!
//! The expense aggregates are split by NATIVE currency (no FX conversion):
//! describe-plan is a static plan-time read with no sampled path, and per the
//! block-bootstrap-sampled-FX rule FX belongs to the scoring engine, not to a
//! plan-time helper. Reporting native CAD/USD subtotals keeps the figure honest
//! rather than collapsing currencies into a mislabeled "usd" scalar.

use anyhow::Context;
use cashflow::{CashflowState, CashflowView, CurrencyFacet, MfnWindow, YearMonth};
use clap::Args;
use plan_loader::load_for_scoring;
use sim::horizon::horizon_from_log;

#[derive(Args)]
pub struct DescribePlanArgs {
    /// Path to plan-spec YAML.
    #[arg(long)]
    pub plan: std::path::PathBuf,
    /// Directory to resolve relative `lots_file:` / children `template:` refs
    /// against, instead of the plan file's own parent (ADR 0099: load an expanded
    /// instance from a scratch dir with `--base <source-plan-dir>`).
    #[arg(long)]
    pub base: Option<std::path::PathBuf>,
    /// Include compiled opening holdings and the declarations needed for native
    /// accounting. Does not infer tax costs or admit those facts as evidence.
    #[arg(long)]
    pub accounting_inventory: bool,
    /// Match the native source-preparation lifecycle expansion.
    #[arg(long, requires = "accounting_inventory")]
    pub lifecycle_template: Option<std::path::PathBuf>,
    #[arg(long, default_value_t = 0, requires = "accounting_inventory")]
    pub descendant_depth: u32,
    #[arg(long, requires = "accounting_inventory")]
    pub housing_whole_house_rent: Option<String>,
}

/// A plan-time expense aggregate split by NATIVE currency. describe-plan runs
/// with no FX rate (no sampled path exists at plan time), so each subtotal is
/// the streams' native face value — `usd` sums USD-tagged streams, `cad` sums
/// CAD-tagged streams. There is NO FX assumption in this static read; any
/// USD-accurate aggregate must come from a sampled run, not from collapsing
/// currencies here. A consumer that only needs a coarse bound (the qNEHVI
/// floor) may sum the two at parity — explicitly, and knowing parity overstates
/// CAD (the safe direction for a conservative floor).
#[derive(serde::Serialize)]
struct CurrencyTotals {
    usd: f64,
    cad: f64,
}

#[derive(serde::Serialize)]
struct PlanDescription {
    horizon_months: u32,
    total_essentials_real: CurrencyTotals,
    total_flex_target_real: CurrencyTotals,
    #[serde(skip_serializing_if = "Option::is_none")]
    opening_accounting_inventory: Option<serde_json::Value>,
}

pub fn run(args: DescribePlanArgs) -> anyhow::Result<()> {
    let base = args.base.as_deref().or_else(|| args.plan.parent());
    let loaded = if args.accounting_inventory {
        crate::score::load_conditional_source_with_base(
            &args.plan,
            base,
            args.lifecycle_template.as_deref(),
            args.descendant_depth,
            args.housing_whole_house_rent.as_deref(),
        )
    } else {
        load_for_scoring(&args.plan, base, None, 0, None).map_err(Into::into)
    }
    .with_context(|| format!("loading plan {}", args.plan.display()))?;
    let opening_accounting_inventory = args
        .accounting_inventory
        .then(|| {
            crate::score::custody_source::inventory::describe(
                &loaded,
                base.unwrap_or_else(|| std::path::Path::new(".")),
            )
        })
        .transpose()?;
    let compiled = loaded.compiled;
    let plan_log = compiled.log;

    let horizon = horizon_from_log(&plan_log);
    let horizon_months = horizon.len_months;

    let cashflow = CashflowState::from_log(&plan_log);
    // No FX rate: a `CurrencyFacet::Cad` flow contributes its native face value,
    // so the per-currency filters below read true CAD / USD subtotals.
    let view = CashflowView::new(&cashflow);

    let start_date = horizon.start_at.date();
    let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
    let window = MfnWindow::from_origin(window_origin, horizon_months as usize);

    let totals = |essential: bool| CurrencyTotals {
        usd: view
            .sum_by_mfn(window, |f| {
                cat_match(f, essential) && f.facets.currency == CurrencyFacet::Usd
            })
            .iter()
            .sum(),
        cad: view
            .sum_by_mfn(window, |f| {
                cat_match(f, essential) && f.facets.currency == CurrencyFacet::Cad
            })
            .iter()
            .sum(),
    };

    let desc = PlanDescription {
        horizon_months,
        total_essentials_real: totals(true),
        total_flex_target_real: totals(false),
        opening_accounting_inventory,
    };

    println!("{}", serde_json::to_string(&desc)?);
    Ok(())
}

/// `true` if `f` is in the requested category (essential when `essential`,
/// else flex/discretionary). Income and savings flows match neither.
fn cat_match(f: &cashflow::RealizedCashflow, essential: bool) -> bool {
    if essential {
        f.is_essential()
    } else {
        f.is_flex()
    }
}
