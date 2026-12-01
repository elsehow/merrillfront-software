//! Kaplan-arm balance-sheet diagnostic (ADR 0122, tk 7q3vr8).
//!
//! Prints the `KaplanBudgetStrategy` view of a compiled plan: the derived
//! calibration scalars (σ_SDF, kY, kC, h, g), then per-θ-variant rows of
//! the precomputed balance sheet — H(t) (human capital), L_ess(t)
//! (essential-floor liability), Δ(t) (amortization divisor) — with the
//! resulting annual flex budget CD(t) and the balance-sheet stock fraction,
//! both evaluated at the plan's ACTUAL starting wealth held fixed (so the
//! movement across months isolates the state response to H/L, the arm's
//! distinguishing behavior in the retirement-timing corner).
//!
//! Run (base plan, then a corner instance from `finplan expand-uncertainty`):
//!     cargo run --release --example kaplan_balance_sheet -p cli -- PLAN
//!     cargo run --release --example kaplan_balance_sheet -p cli -- \
//!         <corners>/retirement.yaml PLAN_BASE
//!
//! The second arg is the `--base` dir for relative `lots_file:`/template
//! refs when the plan instance lives outside `config/` (same as
//! `finplan score --base`).

use std::path::PathBuf;

use events::StrategyId;
use preference::PreferenceSnapshot;
use strategy::kaplan::strategy::{KaplanBudgetStrategy, KaplanParams};

fn main() -> anyhow::Result<()> {
    let mut args = std::env::args().skip(1);
    let plan_path = args
        .next()
        .map(PathBuf::from)
        .ok_or_else(|| anyhow::anyhow!("usage: kaplan_balance_sheet PLAN [BASE]"))?;
    let base = args.next().map(PathBuf::from);

    let loaded = plan_loader::load_for_scoring(
        &plan_path,
        base.as_deref().or_else(|| plan_path.parent()),
        None,
        0,
        None,
    )?;
    let log = loaded.compiled.log;

    // Actual starting wealth from the compiled log — the same projections
    // the runners perform.
    let holdings = events::project(&log, &portfolio::HoldingsProjection, None)?;
    let accounts = events::project(&log, &portfolio::AccountProjection, None)?;
    let f0 = sim::PortfolioState::from_holdings_with_accounts(&holdings, &accounts).total_balance();

    println!("plan: {}", plan_path.display());
    println!("starting wealth F0: {f0:>14.0}");

    let params = KaplanParams::default();
    let months_to_show = [0usize, 12, 24, 36, 60, 120, 264, 360, 480];

    for theta in [0.55, 0.75, 1.0] {
        let s = KaplanBudgetStrategy::from_plan(
            StrategyId(format!("kaplan-diag-t{}", (theta * 100.0) as u32).into()),
            theta,
            params,
            &log,
            &PreferenceSnapshot::default(),
        )
        .map_err(|e| anyhow::anyhow!("strategy construction: {e}"))?;
        let d = s.derived;
        println!(
            "\ntheta {theta}: sigma_sdf {:.6}  kY {:.6}  kC {:.6}  h {:.6}  g {:.6}",
            d.sigma_sdf, d.k_y, d.k_c, d.h, d.g
        );
        println!(
            "{:>6} {:>14} {:>14} {:>10} {:>14} {:>8}",
            "month", "H(t)", "L_ess(t)", "Delta(t)", "CD(t)/yr@F0", "eq%"
        );
        let (h, l, delta) = s.balance_sheet();
        for &m in &months_to_show {
            if m >= h.len() {
                continue;
            }
            let cd = s.cd_annual(f0, m);
            let sf = strategy::kaplan::math::stock_fraction(
                theta,
                f0,
                h[m],
                l[m],
                params.beta_hc,
                params.beta_liab,
            );
            println!(
                "{m:>6} {:>14.0} {:>14.0} {:>10.3} {:>14.0} {:>7.1}%",
                h[m],
                l[m],
                delta[m],
                cd,
                sf * 100.0
            );
        }
    }
    Ok(())
}
