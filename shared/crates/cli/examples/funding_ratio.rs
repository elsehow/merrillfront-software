//! Funding-ratio diagnostic for an explicitly selected plan.
//!
//! Computes
//!
//!     FR = total_wealth / PV(essential_schedule, FlatRealRateCurve, survival)
//!
//! at `t = evaluation_date`, under
//!
//! 1. Two survival regimes:
//!    - `AlwaysSurvives` (no mortality discount)
//!    - Joint "at-least-one-adult-alive" survival derived directly from
//!      the vendored statcan life table (`MortalityTable`). Adults =
//!      every plan member whose starting age at t=0 is ≥ 18. The probability used for
//!      a given month m is `1 - Π_i (1 - p_alive_i(m))` over adult
//!      members i. Pre-adult kids are excluded because the essential
//!      floor is funded *by* the adults: if neither adult is alive,
//!      the essential schedule doesn't run.
//!
//! 2. Four illustrative discount-rate assumptions: 1%, 2%, 2.5%, 3%.
//!
//! Run:
//!     cargo run --release --example funding_ratio -p cli -- PLAN

use cashflow::facet::CategoryFacet;
use cashflow::schedule::CashflowSchedule;
use cashflow::{
    AlwaysSurvives, FlatRealRateCurve, SurvivalProbability, pv_of_cashflows, schedule_from_log,
};
use domain::rate::ReturnRate;
use domain::sex::Sex;
use domain::time::{Date, Timestamp};
use plan_loader::load_plan_schema;
use rust_decimal::Decimal;
use rust_decimal::prelude::{FromPrimitive, ToPrimitive};
use sim::MortalityTable;

const ADULT_THRESHOLD: u32 = 18;

/// Joint "at-least-one-adult-alive" survival.
///
/// Pre-computes monthly per-adult survival arrays and exposes `survive`
/// as the union probability `1 - Π_i (1 - S_i(m))`. The lookup is by
/// month-offset from `anchor` (the plan's evaluation date), so the
/// trait's `at: Timestamp` arg is ignored beyond consistency-checking
/// in debug builds.
struct AdultJointSurvival {
    anchor: Timestamp,
    /// `per_adult[i][m]` = probability adult i is alive at month m.
    per_adult: Vec<Vec<f64>>,
    horizon_months: usize,
}

impl AdultJointSurvival {
    fn new(
        table: &MortalityTable,
        adults: &[(Sex, u32)], // (sex, starting_age_years)
        anchor: Timestamp,
        horizon_months: usize,
    ) -> Self {
        let mut per_adult = Vec::with_capacity(adults.len());
        for (sex, starting_age) in adults {
            let mut surv = Vec::with_capacity(horizon_months + 1);
            surv.push(1.0);
            let mut s = 1.0_f64;
            for m in 0..horizon_months {
                let age = starting_age + (m as u32) / 12;
                let year = anchor.date().year() as u32 + (m as u32) / 12;
                // Multiplier 1.0 (population); this example loads a bare
                // table, so projection is inert and no select discount.
                let q_m = table.monthly_hazard_at(*sex, age, year, 1.0);
                s *= 1.0 - q_m;
                surv.push(s);
            }
            per_adult.push(surv);
        }
        Self {
            anchor,
            per_adult,
            horizon_months,
        }
    }

    fn months_since_anchor(&self, ym: cashflow::schedule::YearMonth) -> usize {
        let anchor_ym = cashflow::schedule::YearMonth::from_date(self.anchor.date());
        let dy = ym.year() - anchor_ym.year();
        let dm = ym.month() as i32 - anchor_ym.month() as i32;
        let total = dy * 12 + dm;
        total.max(0) as usize
    }
}

impl SurvivalProbability for AdultJointSurvival {
    fn survive(&self, _at: Timestamp, target: cashflow::schedule::YearMonth) -> f64 {
        let m = self.months_since_anchor(target).min(self.horizon_months);
        let prod_dead: f64 = self.per_adult.iter().map(|s| 1.0 - s[m]).product();
        1.0 - prod_dead
    }
}

/// Filter `schedule` to flows whose `facets.category == Essential`.
fn essential_subschedule(full: &CashflowSchedule) -> CashflowSchedule {
    let mut out = CashflowSchedule::new();
    for (ym, flows) in full.by_month.iter() {
        for f in flows {
            if f.facets.category == CategoryFacet::Essential {
                out.append(*ym, f.clone());
            }
        }
    }
    out
}

fn fmt_money(d: Decimal) -> String {
    let f = d.to_f64().unwrap_or(f64::NAN);
    format!("${:>14.0}", f)
}

fn main() -> anyhow::Result<()> {
    let plan_path = std::env::args()
        .nth(1)
        .map(std::path::PathBuf::from)
        .ok_or_else(|| anyhow::anyhow!("usage: funding_ratio PLAN"))?;
    let mortality_path = sim::mortality::MortalitySampler::default_table_path()?;

    // ----- Load the plan schema (for members + total wealth + eval date) -----
    let raw_plan = load_plan_schema(&plan_path)?;
    let eval_date = raw_plan
        .evaluation_date
        .expect("selected plan must declare evaluation_date");
    let eval_year = eval_date.format("%Y").to_string().parse::<i32>().unwrap();
    let eval_month = eval_date.format("%m").to_string().parse::<u32>().unwrap();
    let eval_day = eval_date.format("%d").to_string().parse::<u32>().unwrap();
    let t0 = Timestamp::from_date(Date::from_ymd(eval_year, eval_month, eval_day).unwrap());

    // Total starting wealth is the sum of per-account market values when
    // `accounts:` is declared; otherwise the scalar `initial_wealth`. Use
    // `account_allocation` so a lots-backed account (balance omitted, ADR 0107)
    // contributes its resolved equity+bond+cash value, not zero.
    let plan_dir = plan_path.parent();
    let initial_wealth_f64 = if let Some(accounts) = raw_plan.accounts.as_ref() {
        accounts
            .iter()
            .map(|a| plan_loader::account_allocation(a, plan_dir).map(|al| al.total_usd()))
            .sum::<Result<f64, _>>()?
    } else {
        raw_plan.initial_wealth
    };
    let initial_wealth = Decimal::from_f64(initial_wealth_f64)
        .expect("starting wealth (sum of account balances or initial_wealth) in Decimal range");

    // ----- Compile the plan to an EventLog and project the schedule -----
    // We use `plan_loader::load_plan` (no descendant expansion) because:
    //   - children must already be enumerated as Members in the supplied YAML
    //   - their essentials are explicitly written out
    //   - household-level descendants only auto-generate flex gifts, which
    //     don't affect the essential PV.
    let compiled = plan_loader::load_plan(&plan_path)?;

    // Horizon: 720 months (60 years) from eval_date.
    // This is a synthetic illustrative horizon for the funding-ratio
    // example; it is NOT derived from the plan log and intentionally
    // left hardcoded (sim::horizon::horizon_from_log is for the MC sim).
    let horizon_months: usize = 720;
    let horizon_end = Date::from_ymd(eval_year + 60, eval_month, eval_day).unwrap();
    let full_schedule = schedule_from_log(&compiled.log, horizon_end);
    let essential_schedule = essential_subschedule(&full_schedule);

    // Diagnostic: how many months of essential flow do we have?
    let essential_months = essential_schedule.by_month.len();
    let total_essential_undiscounted: Decimal = essential_schedule
        .by_month
        .values()
        .flat_map(|v| v.iter())
        .map(|f| f.amount.amount())
        .sum();

    // ----- Adult survival arrays -----
    let table = MortalityTable::load_from_file(&mortality_path)?;
    let adults: Vec<(Sex, u32)> = raw_plan
        .members
        .iter()
        .filter_map(|m| {
            let starting_age = eval_year - m.birth_year;
            if starting_age < ADULT_THRESHOLD as i32 {
                return None;
            }
            let sex = match m.sex {
                plan_loader::schema::SexYaml::Male => Sex::Male,
                plan_loader::schema::SexYaml::Female => Sex::Female,
            };
            Some((sex, starting_age as u32))
        })
        .collect();
    let joint = AdultJointSurvival::new(&table, &adults, t0, horizon_months);

    // ----- Header -----
    println!("===========================================================");
    println!(" Funding-ratio diagnostic — selected plan");
    println!("===========================================================");
    println!(" Plan:               {}", plan_path.display());
    println!(" Evaluation date:    {}", eval_date);
    println!(" Initial wealth:     {}", fmt_money(initial_wealth));
    println!(
        " Essential flows:    {} months, undiscounted sum = {}",
        essential_months,
        fmt_money(total_essential_undiscounted)
    );
    println!(
        " Adults:             {} (used for joint survival)",
        adults.len()
    );
    for (i, (sex, age)) in adults.iter().enumerate() {
        println!("   [{}] sex={:?}, starting_age={}", i, sex, age);
    }
    println!(
        " Horizon:            {} months ({} years)",
        horizon_months,
        horizon_months / 12
    );
    println!();

    // ----- Sensitivity sweep across discount rates -----
    let rates: &[(&str, f64)] = &[
        ("r = 1.00%", 0.01),
        ("r = 2.00%", 0.02),
        ("r = 2.50%", 0.025),
        ("r = 3.00%", 0.03),
    ];

    println!(
        "{:>34}  {:>16}  {:>10}  {:>16}  {:>10}",
        "rate label", "PV_essen (no mort)", "FR_no_m", "PV_essen (joint)", "FR_joint"
    );
    println!("{}", "-".repeat(94));
    for (label, r) in rates {
        let curve = FlatRealRateCurve::new(ReturnRate::new(
            Decimal::from_f64(*r).expect("rate convertible to Decimal"),
        ));
        let pv_no_mort = pv_of_cashflows(&essential_schedule, &curve, &AlwaysSurvives, t0);
        let pv_joint = pv_of_cashflows(&essential_schedule, &curve, &joint, t0);

        let fr_no_mort = (initial_wealth / pv_no_mort).to_f64().unwrap_or(f64::NAN);
        let fr_joint = (initial_wealth / pv_joint).to_f64().unwrap_or(f64::NAN);

        println!(
            "{:>34}  {}  {:>10.3}  {}  {:>10.3}",
            label,
            fmt_money(pv_no_mort),
            fr_no_mort,
            fmt_money(pv_joint),
            fr_joint
        );
    }

    println!();
    println!("Notes:");
    println!(" - Wealth = sum of canonical YAML `accounts[].balance` (real USD).");
    println!(" - PV uses `pv_of_cashflows` from crates/cashflow (v1.3.0).");
    println!(" - 'no mort' = AlwaysSurvives (both adults certain to live forever).");
    println!(" - 'joint'   = P(at least one adult alive at month m), where p_alive");
    println!("              comes from per-sex statcan q_x compounded monthly.");
    println!(" - The 2.19% column is the historical mean from v7 SERIES (per the");
    println!("   v1.3.0 sanity study). Flat-curve assumption — v1.3.x patch will");
    println!("   swap in a TIPS-curve impl behind the same `DiscountCurve` trait.");

    Ok(())
}
