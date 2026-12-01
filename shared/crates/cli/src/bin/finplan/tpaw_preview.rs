//! Interactive, deliberately bounded TPAW exploration (tk vvsqmw).
//!
//! Uses the existing TPAW arithmetic and block bootstrap, without an event log
//! per simulated month. The input bridge retains materialized child cashflows,
//! ordinary-income tax and deterministic housing financing. This is a separate
//! approximation, never a replacement receipt for `finplan score`.
use anyhow::{Context, Result, ensure};
use cashflow::{CashflowEvent, CashflowState, CashflowView, CurrencyFacet, YearMonth};
use clap::{Args, Subcommand};
use domain::time::Date;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
    path::PathBuf,
    time::Instant,
};
use strategy::conditional_plan::{Assumptions, Forecast, ForecastPolicy};

#[path = "tpaw_compare_policies.rs"]
mod compare_policies;
#[path = "tpaw_goals.rs"]
mod goals;
#[path = "tpaw_housing.rs"]
mod housing;
#[path = "tpaw_native.rs"]
mod native_export;
#[path = "tpaw_opening.rs"]
mod opening_valuation;
#[path = "tpaw_tax.rs"]
mod ordinary_tax;
#[path = "tpaw_tax_audit.rs"]
mod tax_audit;

#[derive(Args)]
pub struct PreviewArgs {
    #[command(subcommand)]
    command: PreviewCommand,
}
#[derive(Subcommand)]
enum PreviewCommand {
    /// Compare scheduled 90/10 and 80/20 with adaptive TPAW on supplied paired observations.
    ComparePolicies {
        #[arg(long)]
        request: PathBuf,
    },
    /// Materialize plans once, including child costs and ordinary-income tax.
    Prepare {
        #[arg(long)]
        request: PathBuf,
    },
    /// Replay identical decisions through native-basis realization and annual tax.
    TaxAudit {
        #[arg(long)]
        bundle: PathBuf,
        #[arg(long)]
        request: PathBuf,
    },
    /// Export input-bound conditional policies for native accounting; no MC.
    NativePolicy {
        #[arg(long)]
        bundle: PathBuf,
        #[arg(long)]
        request: PathBuf,
    },
    /// Describe independent scheduled forecasts for fork preparation; no MC.
    PlanningInputs {
        #[arg(long)]
        bundle: PathBuf,
        #[arg(long)]
        request: PathBuf,
    },
    /// Evaluate a selected life set; all choices are life/risk inputs.
    Simulate {
        #[arg(long)]
        bundle: PathBuf,
        #[arg(long)]
        request: PathBuf,
    },
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct LifeSpec {
    id: String,
    title: String,
    plan: PathBuf,
    child_count: u8,
    salary_end_year: i32,
    home: String,
    housing_description: String,
    #[serde(default)]
    input_limitations: Vec<String>,
    #[serde(default)]
    shared_gift_year: Option<i32>,
    #[serde(default)]
    family_spending_assumptions: Vec<String>,
    #[serde(default)]
    recurring_line_prefixes: Vec<String>,
    #[serde(default)]
    housing_outcomes: Option<String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrepareRequest {
    lives: Vec<LifeSpec>,
    #[serde(default)]
    account_valuation: Option<AccountValuation>,
    /// Use the exact native opening request's marks for an offline study.
    #[serde(default)]
    opening_request: Option<PathBuf>,
    /// Report identity for native broker cash; not currency tax-cost evidence.
    #[serde(default)]
    opening_cash_report: Option<opening_valuation::CashReport>,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct AccountValuation {
    account: String,
    equity_usd: f64,
    bond_usd: f64,
    cash_usd: f64,
}
#[derive(Clone, Deserialize, Serialize)]
struct OrdinaryTaxYear {
    year: i32,
    remaining_gross_income_usd: f64,
    assessed_tax_usd: f64,
    reserved_from_opening_assets: bool,
}
#[derive(Clone, Deserialize, Serialize)]
struct Life {
    spec: LifeSpec,
    fingerprint: String,
    income: Vec<f64>,
    essential: Vec<f64>,
    flexible: Vec<f64>,
    regular_budget_usd: f64,
    goals: Vec<goals::GoalInput>,
    ordinary_tax_schedule: Vec<OrdinaryTaxYear>,
    /// Saved facts retained alongside the approved continuation assumptions.
    /// Missing from old frozen studies means unknown, never implicitly filed.
    #[serde(default)]
    retirement_facts: BTreeMap<String, plan_loader::retirement::RetirementFacts>,
    /// Stable named account/access/growth contracts shared with native binding.
    /// Absent from older bundles; never infer unsupported account capabilities.
    #[serde(default)]
    account_continuation: Option<Vec<plan_loader::retirement::AccountContinuation>>,
    #[serde(default)]
    housing_schedule: Vec<serde_json::Value>,
    #[serde(default)]
    housing_inputs: Vec<housing::Phase>,
    #[serde(default)]
    native_housing: Option<strategy::conditional_plan::native::NativeHousingSpec>,
}
impl Life {
    /// Presentation compatibility is derived from the single account contract;
    /// never retain a second mutable copy of retirement access dates.
    fn retirement_continuation(
        &self,
    ) -> BTreeMap<String, plan_loader::retirement::ContinuationAccess> {
        plan_loader::retirement::named_access(
            self.account_continuation.as_deref().unwrap_or_default(),
        )
    }
}
// These are the priced INPUT homes, not simulated bedroom/quality outcomes.
fn housing_schedule(
    phases: &[plan_loader::schema::HousingNeedPhase],
    home: &str,
    start: i32,
) -> Vec<serde_json::Value> {
    let describe = |s: &plan_loader::schema::HousingSpec| {
        serde_json::json!({
            "neighbourhood": s.neighbourhood, "beds": s.beds,
            "property_type": s.property_type.map(|t|t.to_string()), "price_percentile": s.niceness_percentile,
        })
    };
    phases.iter().map(|phase| {
        let owned = home != "rent" && !phase.rent_only && !phase.flex_tiers.is_empty();
        let selected = &phase.spec;
        serde_json::json!({"phase":phase.phase,"start_year":phase.start_year.unwrap_or(start),
            "end_year":phase.end_year,"tenure":"rent", "purchase_planned":owned,
            "home":describe(selected), "monthly_rent_cad":phase.known_rent.as_ref().map(|r|r.monthly_cad),
            "optional_upgrades":phase.flex_tiers.iter().map(|t|describe(if owned {&t.buy_spec}else{&t.rent_spec})).collect::<Vec<_>>()})
    }).collect()
}

#[derive(Deserialize, Serialize)]
struct Bundle {
    #[serde(default)]
    opening_valuation: Option<serde_json::Value>,
    #[serde(default)]
    native_accounting: Option<strategy::conditional_plan::native::NativeAccounting>,
    #[serde(default)]
    accounts: serde_json::Value,
    schema_version: u32,
    as_of: String,
    start_year: i32,
    start_month: u32,
    cad_usd: f64,
    liquid_wealth_usd: f64,
    reserved_accounts_usd: f64,
    reserved_equity_usd: f64,
    total_wealth_usd: f64,
    current_equity_usd: f64,
    expected_stock_annual: f64,
    expected_bond_annual: f64,
    stocks: Vec<f64>,
    bonds: Vec<f64>,
    lives: Vec<Life>,
    limitations: Vec<String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    selected: Vec<String>,
    #[serde(default = "default_paths")]
    paths: u32,
    relative_risk_aversion: f64,
    #[serde(default = "default_seed")]
    seed: u64,
    /// Shared stretches, in date order (ADR 0134). Lives that a later
    /// decision will split have one history until it does: before January of
    /// each stretch's year the selected life spends by that stretch's source
    /// life and holds its stock share, then continues under its own plan.
    #[serde(default)]
    chain: Vec<SharedStretch>,
    /// Emit only each life's current-trajectory essentials and goal outcomes.
    #[serde(default)]
    summary: bool,
    /// With `summary`: also each life's gifts and housing outcomes under both
    /// spending trajectories.
    #[serde(default)]
    detail: bool,
}
#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SharedStretch {
    /// Whose plan decides spending and housing. It must be indistinguishable
    /// from the selected life until `until_year`.
    life: String,
    until_year: i32,
    /// Stock fraction of the spendable portfolio held over the stretch.
    held_stock: f64,
}
#[derive(Clone, Copy)]
struct Stretch<'a> {
    until: usize,
    policy: &'a Policy,
    /// The source's housing engine: before the split the shared history makes
    /// the source's housing decisions, not the life's own.
    engine: Option<&'a housing::Engine>,
    /// `None` keeps the source's own allocation.
    held: Option<f32>,
}
fn default_paths() -> u32 {
    1_000
}
fn default_seed() -> u64 {
    7_000_001
}
fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn usd(flow: &cashflow::schedule::RealizedCashflow, fx: f64) -> f64 {
    flow.amount.to_f64_lossy()
        * if flow.facets.currency == CurrencyFacet::Cad {
            fx
        } else {
            1.0
        }
}
fn offset(start: YearMonth, date: YearMonth) -> i32 {
    (date.year() - start.year()) * 12 + date.month() as i32 - start.month() as i32
}

use strategy::conditional_plan::housing::{payment, remaining};

fn apply_valuation(accounts: &mut [read_model::AccountView], mark: AccountValuation) -> Result<()> {
    ensure!(
        [mark.equity_usd, mark.bond_usd, mark.cash_usd]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.0),
        "invalid account marks"
    );
    let account = accounts
        .iter_mut()
        .find(|a| a.name == mark.account)
        .context("marked account missing from household")?;
    ensure!(
        account.account_type == "Taxable",
        "only a taxable account can receive brokerage marks"
    );
    account.equity_usd = mark.equity_usd;
    account.bond_usd = mark.bond_usd;
    account.cash_usd = mark.cash_usd;
    account.balance_usd = mark.equity_usd + mark.bond_usd + mark.cash_usd;
    Ok(())
}

fn prepare(mut request: PrepareRequest) -> Result<Bundle> {
    ensure!(
        !request.lives.is_empty() && request.lives.len() <= 30,
        "expected 1–30 life plans"
    );
    let mut seen = BTreeSet::new();
    ensure!(
        request.lives.iter().all(|l| seen.insert(l.id.clone())),
        "duplicate life id"
    );
    let first = &request.lives[0];
    let valuation = opening_valuation::read(&request)?;
    let opening_valuation = valuation.as_ref().map(|v| v.receipt.clone());
    let opening_fx = valuation.as_ref().map(|v| v.cad_to_usd);
    if let Some(valuation) = valuation {
        request.account_valuation = Some(valuation.mark);
    }
    let mut pv = read_model::build_plan_view(&first.plan, None, None, Default::default())?;
    if let Some(mark) = request.account_valuation {
        apply_valuation(&mut pv.accounts, mark)?;
    }
    let fx = match opening_fx {
        Some(fx) => fx,
        None => tax::fx::pinned_cad_usd()
            .rate()
            .to_f64()
            .context("FX conversion")?,
    };
    let total_wealth_usd = pv.accounts.iter().map(|a| a.balance_usd).sum::<f64>();
    let liquid_wealth_usd = pv
        .accounts
        .iter()
        .filter(|a| a.unrestricted_funding)
        .map(|a| a.balance_usd)
        .sum::<f64>();
    let reserved_accounts_usd = total_wealth_usd - liquid_wealth_usd;
    let reserved_equity_usd = pv
        .accounts
        .iter()
        .filter(|a| !a.unrestricted_funding)
        .map(|a| a.equity_usd)
        .sum();
    let current_equity_usd = pv.accounts.iter().map(|a| a.equity_usd).sum();
    ensure!(
        liquid_wealth_usd.is_finite() && liquid_wealth_usd > 0.0,
        "no positive liquid account balance"
    );
    let mut lives = Vec::new();
    let mut common_start = None;
    let mut common_len = None;
    let mut opening_reserve = 0.0_f64;
    let mut as_of = None;
    for spec in request.lives {
        let loaded = plan_loader::load_for_scoring(&spec.plan, spec.plan.parent(), None, 0, None)?;
        let date = loaded
            .authored
            .evaluation_date
            .context("preview requires an evaluation date")?
            .to_string();
        ensure!(
            as_of.as_ref().is_none_or(|d| d == &date),
            "life evaluation dates differ"
        );
        as_of = Some(date);
        let log = &loaded.compiled.log;
        let horizon = sim::horizon::horizon_from_log(log);
        let start = YearMonth::from_date(horizon.start_at.date());
        ensure!(
            common_start.is_none_or(|s| s == start),
            "life evaluation dates differ"
        );
        ensure!(
            common_len.is_none_or(|n| n == horizon.len_months),
            "life horizons differ"
        );
        common_start = Some(start);
        common_len = Some(horizon.len_months);
        let n = horizon.len_months as usize;
        ensure!(
            (13..=1440).contains(&n),
            "preview horizon must be 13–1440 months"
        );
        let state = CashflowState::from_log(log);
        let view = CashflowView::new(&state);
        let mut income = vec![0.0; n];
        let mut essential = vec![0.0; n];
        let mut flexible = vec![0.0; n];
        let mut sources = BTreeMap::new();
        for env in log.iter() {
            if let Ok(CashflowEvent::RecurringExpenseStarted { category, .. }) =
                cashflow::codec::decode(env)
            {
                sources.insert(env.id, category.to_string());
            }
        }
        let one_time = loaded
            .authored
            .expenses
            .essential
            .iter()
            .chain(&loaded.authored.expenses.flexible)
            // Year-sized pieces of an ongoing family budget are still
            // recurring spending. Only genuine one-time costs stay separate.
            .filter(|line| {
                line.start_year == Some(line.end_year)
                    && !spec
                        .recurring_line_prefixes
                        .iter()
                        .any(|prefix| line.name.starts_with(prefix))
            })
            .map(|line| line.name.as_str())
            .collect::<BTreeSet<_>>();
        let mut regular_budget_usd = 0.0;
        let mut housing = BTreeMap::<String, Vec<f64>>::new();
        let mut flex_by_line = BTreeMap::<String, Vec<f64>>::new();
        for (ym, flows) in &view.schedule().by_month {
            let m = offset(start, *ym);
            if m < 0 || m >= n as i32 {
                continue;
            }
            let m = m as usize;
            for f in flows {
                let amount = usd(f, fx);
                if f.is_income_not_savings() {
                    income[m] += amount;
                } else if f.is_essential() {
                    essential[m] += amount;
                } else if f.is_flex() {
                    flexible[m] += amount;
                    if let Some(category) = sources.get(&f.source_event) {
                        flex_by_line
                            .entry(category.clone())
                            .or_insert_with(|| vec![0.0; n])[m] += amount;
                    }
                }
                if m == 1
                    && (f.is_essential() || f.is_flex())
                    && sources
                        .get(&f.source_event)
                        .is_none_or(|c| !one_time.contains(c.as_str()))
                {
                    regular_budget_usd += amount;
                }
                if let Some(category) = sources
                    .get(&f.source_event)
                    .filter(|c| c.starts_with("housing_"))
                {
                    housing
                        .entry(category.clone())
                        .or_insert_with(|| vec![0.0; n])[m] += amount;
                }
            }
        }
        let final_month = start.month() as usize - 1 + n;
        let end = Date::from_ymd(
            start.year() + (final_month / 12) as i32,
            (final_month % 12 + 1) as u32,
            1,
        )?;
        let (ca_banks, us_carryover) =
            crate::tax_inputs::seed_loss_carryovers(&loaded.authored, &loaded.compiled.members)?;
        let (ordinary_tax_schedule, reserve) = ordinary_tax::bridge(
            log,
            start,
            end,
            ca_banks,
            us_carryover,
            &mut income,
            &mut essential,
        )?;
        opening_reserve = opening_reserve.max(reserve);
        // For a current run-rate use the next full month, before the staged
        // 2027 family changes. The detailed goal UI separately retains annual
        // and lump expenses; this number is never labeled an all-in budget.
        // Annual reserves are already monthly cashflows in the compiled log.
        // One-year commitments (e.g. the move) are excluded from this comparison
        // only; they remain in the simulated cashflow schedules.
        let housing_inputs = if spec.housing_outcomes.is_some() {
            let inputs = housing::prepare(
                &loaded.authored.housing_needs,
                log,
                &housing,
                start,
                n,
                fx,
                spec.home != "rent",
            )?;
            // Actual selected rent/ownership costs are committed separately.
            // Remove their premiums from the flexible waterfall exactly once.
            for (category, amounts) in &housing {
                if category.contains("_flex_rent_r") {
                    for (f, a) in flexible.iter_mut().zip(amounts) {
                        *f = (*f - *a).max(0.0);
                    }
                    if let Some(demand) = flex_by_line.get_mut(category) {
                        demand.fill(0.0);
                    }
                }
            }
            inputs
        } else {
            vec![]
        };
        if spec.home != "rent" && housing_inputs.is_empty() {
            let mut engaged = BTreeSet::new();
            for env in log.iter() {
                if let Ok(CashflowEvent::HousingPurchaseConfigured {
                    phase,
                    rung: 1,
                    tier: cashflow::event::HousingTier::Floor,
                    flex_buy_window: Some((buy, _)),
                    sale_month_offset,
                    price,
                    carrying_cost_monthly,
                    down_payment_fraction,
                    amortization_months,
                    transaction_cost_fraction,
                    selling_cost_fraction,
                    ..
                }) = cashflow::codec::decode(env)
                {
                    ensure!(
                        engaged.insert(phase.to_string()),
                        "duplicate selected housing purchase"
                    );
                    let buy = buy as usize;
                    let sale = sale_month_offset.map(|m| m as usize).unwrap_or(n).min(n);
                    ensure!(buy < sale && sale <= n, "invalid housing window");
                    let price = price.to_f64_lossy() * fx;
                    let down = price * down_payment_fraction;
                    let principal = price - down;
                    let pay = payment(principal, 0.045, amortization_months);
                    essential[buy] += down + price * transaction_cost_fraction;
                    for m in buy..sale {
                        for (category, amounts) in &housing {
                            if category == &format!("housing_{phase}") {
                                essential[m] = (essential[m] - amounts[m]).max(0.0);
                            } else if category.starts_with(&format!("housing_{phase}_")) {
                                flexible[m] = (flexible[m] - amounts[m]).max(0.0);
                                if let Some(demand) = flex_by_line.get_mut(category) {
                                    demand[m] = 0.0;
                                }
                            }
                        }
                        essential[m] += carrying_cost_monthly.to_f64_lossy() * fx;
                        if m > buy && m - buy <= amortization_months as usize {
                            essential[m] += pay;
                        }
                    }
                    if sale < n {
                        let paid_months = (sale - buy) as u32;
                        if paid_months <= amortization_months {
                            essential[sale] += pay;
                        }
                        income[sale] += (price * (1.0 - selling_cost_fraction)
                            - remaining(principal, 0.045, amortization_months, paid_months))
                        .max(0.0);
                    }
                }
            }
            ensure!(!engaged.is_empty(), "buy life has no priced purchase");
        }
        if let Some(year) = spec.shared_gift_year {
            let month = offset(start, YearMonth::new(year, 1)?);
            ensure!(
                month >= 0 && (month as usize) < n,
                "shared gift is outside the spending horizon"
            );
            goals::consolidate_shared_gift(
                &mut flexible,
                &mut flex_by_line,
                month as usize,
                spec.child_count as usize,
            )?;
        }
        let prepared_goals = goals::prepare_goals(&loaded.compiled.goals, &flex_by_line, n)?;
        let native_housing = housing::native_inputs(
            &loaded.authored,
            log,
            &housing_inputs,
            &prepared_goals,
            fx,
            n,
        )?;
        let account_continuation =
            plan_loader::retirement::continuation_accounts(&loaded.authored)?;
        lives.push(Life {
            native_housing,
            account_continuation: Some(account_continuation),
            retirement_facts: loaded
                .authored
                .accounts
                .iter()
                .flatten()
                .filter_map(|a| {
                    a.retirement_facts
                        .as_ref()
                        .map(|facts| (a.name.clone(), facts.clone()))
                })
                .collect(),
            housing_inputs,
            goals: prepared_goals,
            housing_schedule: housing_schedule(
                &loaded.authored.housing_needs,
                &spec.home,
                start.year(),
            ),
            fingerprint: plan_loader::plan_fingerprint(&spec.plan)?,
            spec,
            income,
            essential,
            flexible,
            regular_budget_usd,
            ordinary_tax_schedule,
        });
    }
    let start = common_start.context("missing plan start")?;
    let columns = sim::global_developed::global_developed_columns(
        sim::global_developed::GlobalEquity::CapWeight,
        sim::global_developed::GlobalSafeAsset::RealTips,
    );
    let series = |name: &str| -> Result<Vec<f64>> {
        columns
            .iter()
            .find_map(|c| match c {
                sim::block_bootstrap::Column::Sampled { symbol, series }
                    if symbol.as_str() == name =>
                {
                    Some(series.iter().map(|r| r.value().to_f64().unwrap()).collect())
                }
                _ => None,
            })
            .with_context(|| format!("missing market column {name}"))
    };
    let cal = market::calibration::Calibration::active();
    let native_accounting = native_export::accounting(start.year(), fx)?;
    Ok(Bundle {
        opening_valuation,
        native_accounting,
        accounts: serde_json::to_value(&pv.accounts)?,
        schema_version: 4, as_of: as_of.context("missing evaluation date")?, start_year: start.year(), start_month: start.month(), cad_usd: fx,
        liquid_wealth_usd: (liquid_wealth_usd - opening_reserve).max(0.0), reserved_accounts_usd, reserved_equity_usd, total_wealth_usd, current_equity_usd,
        expected_stock_annual: cal.expected_annual_stocks as f64, expected_bond_annual: cal.expected_annual_bonds as f64,
        stocks: series("SYNTH_STOCKS")?, bonds: series("SYNTH_BONDS")?, lives,
        limitations: vec![
            format!("Opening ordinary-income tax reserve: USD {opening_reserve:.0}; future ordinary-income tax uses Merrillfront's dual-country tax engine."),
            "Investment taxes are approximated by a declared 0.5% annual portfolio drag; this is a sensitivity assumption, not a fitted tax estimate.".into(),
            "Registered/retirement accounts are kept outside spendable wealth; their current holdings remain in the displayed household allocation. Their later withdrawals are not credited.".into(),
            "Income and lifespan follow the authored schedule; unemployment, disability, early death and exchange-rate shocks are not sampled.".into(),
            "Purchases retain sourced price, down payment, carrying costs and sale date; mortgages use the existing screen's fixed 4.5% real coupon and homes have zero real appreciation. Housing is chosen at the scheduled move using current wealth and a bond-discounted reserve for higher-priority goals. Unaffordable purchases fall back to rent; owners sell and fall back if current cash cannot fund essential costs. No repurchase is assumed.".into(),
            "Each plan runs TPAW independently using its own income and expenses. Comparing their spending allowances does not simulate a single policy across uncertain lives or produce a trade instruction.".into(),
        ],
    })
}

struct Policy {
    core: ForecastPolicy,
    allocation: f64,
    extra: f64,
    current_targets_funded: bool,
}
fn policy(life: &Life, wealth: f64, gamma: f32, stock: f64, bond: f64, variance: f64) -> Policy {
    let core = ForecastPolicy::new(
        Forecast {
            income: life.income.clone(),
            essential: life.essential.clone(),
            flexible: life.flexible.clone(),
        },
        wealth,
        Assumptions {
            gamma,
            stock_monthly: stock,
            bond_monthly: bond,
            stock_annual_log_variance: variance,
        },
    )
    .expect("validated preview forecast");
    policy_from_core(core, wealth)
}
fn policy_from_core(core: ForecastPolicy, wealth: f64) -> Policy {
    let opening = core.opening_budget(wealth);
    Policy {
        allocation: opening.equity_fraction,
        extra: opening.extra_monthly_usd,
        current_targets_funded: opening.scheduled_targets_funded,
        core,
    }
}

#[derive(Serialize)]
struct Quantiles {
    p10: f64,
    p50: f64,
    p90: f64,
}
fn quantiles(mut values: Vec<f64>) -> Quantiles {
    values.sort_by(f64::total_cmp);
    let at = |q: f64| values[((values.len() - 1) as f64 * q).round() as usize];
    Quantiles {
        p10: at(0.1),
        p50: at(0.5),
        p90: at(0.9),
    }
}
#[derive(Serialize)]
struct YearRow {
    year: i32,
    extra_monthly_usd: Quantiles,
    liquid_wealth_usd: Quantiles,
}
#[derive(Serialize)]
struct Case {
    life_id: String,
    model: String,
    essential_shortfall_probability: f64,
    worst_annual_flexible_cut: Quantiles,
    years: Vec<YearRow>,
    goals: Vec<goals::GoalOutcome>,
    gifts: Vec<goals::GiftOutcome>,
    expected_essential_years_funded: f64,
    essential_years: usize,
    essential_years_cost_vs_planned: Option<goals::Difference>,
    essential_years_histogram: Option<goals::Histogram>,
    housing: Vec<serde_json::Value>,
    essential_comparison: Option<goals::Impact>,
}
struct PathSummary {
    extras: Vec<f64>,
    balances: Vec<f64>,
    essential_failure: bool,
    worst_flexible_cut: f64,
    goals: goals::PathGoals,
    essential_years_funded: f64,
    housing: Option<housing::State>,
}
struct GoalContext<'a> {
    start_month: u32,
    demands: &'a [scoring::GoalDemand],
    years: &'a [i32],
    named_targets: &'a [f64],
    planned_spending: bool,
    housing: Option<&'a housing::Engine>,
    /// Shared stretches in date order; empty for a life on its own plan.
    shared: &'a [Stretch<'a>],
}

/// Same canonical TPAW recommendation and expected-run anchor in both cases.
/// The planned variant uses its ceiling primitive BEFORE asset allocation and
/// returns. Keep enough general spending to top up scheduled flexible costs;
/// a blanket zero-general ceiling would spuriously starve those goals.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn spending_month(
    life: &Life,
    p: &Policy,
    m: usize,
    balance: f64,
    stock: f32,
    bond: f32,
    planned: bool,
) -> strategy::withdrawal::result::SingleMonthOutcomePublic {
    debug_assert_eq!(p.core.forecast().income[m], life.income[m]);
    debug_assert_eq!(p.core.forecast().essential[m], life.essential[m]);
    debug_assert_eq!(p.core.forecast().flexible[m], life.flexible[m]);
    p.core.step(m, balance, stock, bond, planned)
}
fn shared_sources<'a>(
    bundle: &'a Bundle,
    chain: &[SharedStretch],
    gamma: f32,
    stock: f64,
    bond: f64,
    variance: f64,
) -> Result<Vec<PreparedSource<'a>>> {
    let n = bundle.lives.first().context("empty bundle")?.income.len();
    let sources = chain
        .iter()
        .map(|p| -> Result<_> {
            ensure!(
                (0.0..=1.0).contains(&p.held_stock),
                "held stock fraction must be within 0–1"
            );
            let source = bundle
                .lives
                .iter()
                .find(|l| l.spec.id == p.life)
                .context("unknown shared-stretch life")?;
            let until =
                (p.until_year - bundle.start_year) as i64 * 12 - (bundle.start_month as i64 - 1);
            ensure!(
                until > 0 && (until as usize) < n,
                "shared stretch ends outside the horizon"
            );
            let wealth = bundle.liquid_wealth_usd;
            let engine = housing::Engine::new(source, wealth, gamma, stock, bond, variance);
            let fallback = policy(source, wealth, gamma, stock, bond, variance);
            Ok((
                source,
                until as usize,
                engine,
                fallback,
                p.held_stock as f32,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        sources.windows(2).all(|w| w[0].1 < w[1].1),
        "shared stretches must be in date order"
    );
    Ok(sources)
}
type PreparedSource<'a> = (&'a Life, usize, Option<housing::Engine>, Policy, f32);
fn shared_stretches<'a>(sources: &'a [PreparedSource<'a>]) -> Vec<Stretch<'a>> {
    sources
        .iter()
        .map(|(_, until, engine, fallback, held)| Stretch {
            until: *until,
            held: Some(*held),
            engine: engine.as_ref(),
            policy: engine
                .as_ref()
                .map(|e| e.initial_policy())
                .unwrap_or(fallback),
        })
        .collect()
}

fn continuation<'a>(
    p: &'a Policy,
    housing: Option<&'a housing::Engine>,
    shared: &[Stretch<'a>],
) -> strategy::conditional_plan::schedule::Schedule<'a> {
    use strategy::conditional_plan::schedule::{Actor, Schedule, Stretch as Segment};
    Schedule::new(
        Actor {
            policy: &p.core,
            housing: housing.map(|e| &**e),
        },
        shared
            .iter()
            .map(|s| Segment {
                until: s.until,
                held: s.held,
                actor: Actor {
                    policy: &s.policy.core,
                    housing: s.engine.or(housing).map(|e| &**e),
                },
            })
            .collect(),
    )
    .expect("validated conditional schedule")
}

fn path(
    life: &Life,
    p: &Policy,
    wealth: f64,
    stocks: &[f64],
    bonds: &[f64],
    indices: &[u32],
    context: &GoalContext<'_>,
) -> PathSummary {
    let start_month = context.start_month;
    let years = (start_month as usize - 1 + indices.len()).div_ceil(12);
    let mut extra = vec![0.0; years];
    let mut balances = vec![0.0; years];
    let mut months = vec![0; years];
    let mut need_e = vec![0.0; years];
    let mut paid_e = vec![0.0; years];
    let mut need_f = vec![0.0; years];
    let mut paid_f = vec![0.0; years];
    let mut balance = wealth;
    let mut flexible_pool = vec![0.0; indices.len()];
    let schedule = continuation(p, context.housing, context.shared);
    let mut state = schedule.initial();
    for (m, &idx) in indices.iter().enumerate() {
        let step = schedule
            .step(
                &mut state,
                m,
                balance,
                stocks[idx as usize] as f32,
                bonds[idx as usize] as f32,
                context.planned_spending,
            )
            .expect("validated conditional policy and observed state");
        let budget_now = step.budget;
        let out = step.outcome;
        schedule.observe(&mut state, m, out.month_result.withdrawals_essential);
        balance = out.balance_ending;
        let y = (start_month as usize - 1 + m) / 12;
        let budget = goals::monthly_budget(
            budget_now.flexible,
            context.named_targets[m],
            out.month_result.withdrawals_flexible,
            out.month_result.withdrawals_discretionary,
        );
        debug_assert!(
            (budget.named_pool + budget.unscored_funded + budget.extra
                - out.month_result.withdrawals_flexible
                - out.month_result.withdrawals_discretionary)
                .abs()
                < 1e-5
        );
        extra[y] += budget.extra;
        balances[y] = balance;
        months[y] += 1;
        need_e[y] += budget_now.essential;
        paid_e[y] += out.month_result.withdrawals_essential;
        need_f[y] += budget_now.flexible;
        paid_f[y] += budget.flexible_funded;
        flexible_pool[m] = budget.named_pool;
    }
    for (e, n) in extra.iter_mut().zip(months) {
        *e /= n.max(1) as f64;
    }
    let essential_failure = need_e
        .iter()
        .zip(&paid_e)
        .any(|(n, p)| *n > 0.0 && p + 1.0 < n * 0.99);
    let worst_flexible_cut = need_f
        .iter()
        .zip(&paid_f)
        .filter(|(n, _)| **n > 1.0)
        .map(|(n, p)| (1.0 - p / n).clamp(0.0, 1.0))
        .fold(0.0_f64, f64::max);
    PathSummary {
        housing: state.housing,
        essential_years_funded: need_e
            .iter()
            .zip(&paid_e)
            .filter(|(n, p)| **n <= 0.0 || **p + 1.0 >= **n * 0.99)
            .count() as f64,
        goals: goals::score_path(
            &life.goals,
            context.demands,
            &flexible_pool,
            context.years,
            life.spec.child_count as usize,
        ),
        extras: extra,
        balances,
        essential_failure,
        worst_flexible_cut,
    }
}
#[allow(clippy::too_many_arguments)]
fn evaluate(
    life: &Life,
    p: &Policy,
    bundle: &Bundle,
    stocks: &[f64],
    bonds: &[f64],
    indices: &[Vec<u32>],
    model: &str,
    housing: Option<&housing::Engine>,
    shared: &[Stretch<'_>],
) -> (Case, Vec<PathSummary>) {
    let demands = goals::demands(&life.goals);
    let named_targets = named_targets(life);
    let year_of_month: Vec<i32> = (0..life.income.len())
        .map(|m| bundle.start_year + (bundle.start_month as usize - 1 + m) as i32 / 12)
        .collect();
    let paths = indices
        .iter()
        .map(|idx| {
            path(
                life,
                p,
                bundle.liquid_wealth_usd,
                stocks,
                bonds,
                idx,
                &GoalContext {
                    start_month: bundle.start_month,
                    demands: &demands,
                    years: &year_of_month,
                    named_targets: &named_targets,
                    planned_spending: model == "planned_spending",
                    housing,
                    shared,
                },
            )
        })
        .collect::<Vec<_>>();
    let years = (0..paths[0].extras.len())
        .map(|y| YearRow {
            year: bundle.start_year + y as i32,
            extra_monthly_usd: quantiles(paths.iter().map(|p| p.extras[y]).collect()),
            liquid_wealth_usd: quantiles(paths.iter().map(|p| p.balances[y]).collect()),
        })
        .collect();
    let (goals, gifts) = goals::reduce(
        &life.goals,
        &paths.iter().map(|p| &p.goals).collect::<Vec<_>>(),
        &year_of_month,
        life.spec.child_count as usize,
    );
    (
        Case {
            expected_essential_years_funded: paths
                .iter()
                .map(|p| p.essential_years_funded)
                .sum::<f64>()
                / paths.len() as f64,
            essential_years: paths[0].extras.len(),
            essential_years_cost_vs_planned: None,
            essential_years_histogram: None,
            housing: vec![],
            essential_comparison: None,
            goals,
            gifts,
            life_id: life.spec.id.clone(),
            model: model.into(),
            essential_shortfall_probability: paths.iter().filter(|p| p.essential_failure).count()
                as f64
                / paths.len() as f64,
            worst_annual_flexible_cut: quantiles(
                paths.iter().map(|p| p.worst_flexible_cut).collect(),
            ),
            years,
        },
        paths,
    )
}
/// Shift paired historical observations in log space. Same indices in every
/// life/model/policy; policy beliefs stay fixed when the lower-return model runs.
use sim::block_bootstrap::recentered_returns as shifted;

fn named_targets(life: &Life) -> Vec<f64> {
    let mut targets = vec![0.0; life.flexible.len()];
    for (_, demand) in life.goals.iter().flat_map(|g| &g.slices) {
        for (target, amount) in targets.iter_mut().zip(demand) {
            *target += amount;
        }
    }
    targets
}

/// Legacy preview beliefs, including its approximate investment tax drag.
/// Native policy export instead uses the bound native market calendar.
fn market_inputs(bundle: &Bundle, rra: f64) -> Result<(Assumptions, Vec<f64>, Vec<f64>)> {
    ensure!(
        rra.is_finite() && rra > 0. && rra <= 1000.,
        "invalid relative risk aversion"
    );
    ensure!(
        bundle.stocks.len() == bundle.bonds.len() && bundle.stocks.len() > 120,
        "invalid market series"
    );
    ensure!(
        bundle
            .stocks
            .iter()
            .chain(&bundle.bonds)
            .all(|x| x.is_finite() && *x > -1.),
        "invalid historical returns"
    );
    ensure!(
        [bundle.expected_stock_annual, bundle.expected_bond_annual]
            .iter()
            .all(|v| v.is_finite() && *v > -1.),
        "invalid expected returns"
    );
    let stocks = shifted(&bundle.stocks, bundle.expected_stock_annual, 0.005);
    let bonds = shifted(&bundle.bonds, bundle.expected_bond_annual, 0.005);
    let stock = stocks.iter().sum::<f64>() / stocks.len() as f64;
    let bond = bonds.iter().sum::<f64>() / bonds.len() as f64;
    let logs = stocks.iter().map(|r| r.ln_1p()).collect::<Vec<_>>();
    let mean = logs.iter().sum::<f64>() / logs.len() as f64;
    let variance = 12.0 * logs.iter().map(|r| (r - mean).powi(2)).sum::<f64>() / logs.len() as f64;
    Ok((
        Assumptions {
            gamma: rra as f32,
            stock_monthly: stock,
            bond_monthly: bond,
            stock_annual_log_variance: variance,
        },
        stocks,
        bonds,
    ))
}

fn simulate(bundle: &Bundle, request: Request, bundle_hash: String) -> Result<serde_json::Value> {
    let clock = Instant::now();
    ensure!(bundle.schema_version == 4, "unsupported preview bundle");
    ensure!(
        (32..=10_000).contains(&request.paths),
        "paths must be 32–10000"
    );
    ensure!(
        request.seed.checked_add(request.paths as u64).is_some(),
        "seed overflow"
    );
    ensure!(
        bundle.liquid_wealth_usd.is_finite()
            && bundle.liquid_wealth_usd > 0.0
            && bundle.total_wealth_usd.is_finite()
            && bundle.total_wealth_usd >= bundle.liquid_wealth_usd,
        "invalid wealth"
    );
    ensure!(
        bundle.cad_usd.is_finite()
            && bundle.cad_usd > 0.0
            && (1..=12).contains(&bundle.start_month),
        "invalid date or FX"
    );
    let wanted = request.selected.iter().collect::<BTreeSet<_>>();
    ensure!(
        !wanted.is_empty() && wanted.len() == request.selected.len(),
        "select distinct lives"
    );
    let lives = bundle
        .lives
        .iter()
        .filter(|l| wanted.contains(&l.spec.id))
        .collect::<Vec<_>>();
    ensure!(lives.len() == wanted.len(), "unknown selected life");
    ensure!(
        bundle.stocks.len() == bundle.bonds.len() && bundle.stocks.len() > 120,
        "invalid market series"
    );
    ensure!(
        bundle
            .stocks
            .iter()
            .chain(&bundle.bonds)
            .all(|x| x.is_finite() && *x > -1.0),
        "invalid historical returns"
    );
    let n = lives[0].income.len();
    ensure!(n > 12 && n <= 1440, "invalid horizon");
    for l in &lives {
        ensure!(
            l.goals
                .iter()
                .all(|g| g.slices.iter().all(|(c, d)| d.len() == n
                    && c.is_none_or(|child| child < l.spec.child_count as u32)
                    && d.iter().all(|x| x.is_finite() && *x >= 0.0))),
            "invalid goal schedule"
        );
        ensure!(
            l.income.len() == n && l.essential.len() == n && l.flexible.len() == n,
            "inconsistent schedules"
        );
        ensure!(
            l.income
                .iter()
                .chain(&l.essential)
                .chain(&l.flexible)
                .all(|x| x.is_finite() && *x >= 0.0),
            "invalid cashflow"
        );
        ensure!(
            l.goals.windows(2).all(|g| g[0].priority <= g[1].priority),
            "goals are not priority sorted"
        );
        ensure!(
            named_targets(l)
                .iter()
                .zip(&l.flexible)
                .all(|(named, total)| *named <= total + 1e-6),
            "named goals exceed the scheduled flexible budget"
        );
    }
    let (beliefs, stocks, bonds) = market_inputs(bundle, request.relative_risk_aversion)?;
    let stock = beliefs.stock_monthly;
    let bond = beliefs.bond_monthly;
    let variance = beliefs.stock_annual_log_variance;
    let indices = (0..request.paths)
        .map(|i| {
            sim::block_bootstrap::block_bootstrap_indices(
                request.seed + i as u64,
                120,
                0,
                n as u32,
                stocks.len() as u32,
            )
        })
        .collect::<Vec<_>>();
    ensure!(
        request.relative_risk_aversion.is_finite()
            && request.relative_risk_aversion > 0.0
            && request.relative_risk_aversion <= 1000.0,
        "invalid relative risk aversion"
    );
    let gamma = request.relative_risk_aversion as f32;
    let sources = shared_sources(bundle, &request.chain, gamma, stock, bond, variance)?;
    let mut summaries = Vec::new();
    let mut cases = Vec::new();
    let mut planned_cases = Vec::new();
    let mut individual = Vec::new();
    for life in &lives {
        // Regular TPAW: a plan supplies its OWN lifetime income/expense forecast.
        // Selection of another life must never change this plan's outputs.
        let housing =
            housing::Engine::new(life, bundle.liquid_wealth_usd, gamma, stock, bond, variance);
        let fallback = policy(life, bundle.liquid_wealth_usd, gamma, stock, bond, variance);
        let own = housing
            .as_ref()
            .map(|h| h.initial_policy())
            .unwrap_or(&fallback);
        let shared = shared_stretches(&sources);
        if request.summary {
            let (case, planned_paths) = evaluate(
                life,
                own,
                bundle,
                &stocks,
                &bonds,
                &indices,
                "planned_spending",
                housing.as_ref(),
                &shared,
            );
            let detail = request.detail.then(|| {
                let (full, full_paths) = evaluate(
                    life,
                    own,
                    bundle,
                    &stocks,
                    &bonds,
                    &indices,
                    "full_allowance",
                    housing.as_ref(),
                    &shared,
                );
                let (planned_homes, full_homes) =
                    housing::reports(life, &planned_paths, &full_paths);
                serde_json::json!({"gifts":{"planned_spending":case.gifts,"tpaw":full.gifts},
                    "housing":{"planned_spending":planned_homes,"tpaw":full_homes},
                    "housing_schedule":life.housing_schedule})
            });
            summaries.push(serde_json::json!({"life_id":life.spec.id,"detail":detail,
                "extra_now_usd":own.extra,
                "essential_shortfall_probability":case.essential_shortfall_probability,
                "goals":case.goals.iter().map(|g| {
                    let g = serde_json::to_value(g).unwrap_or_default();
                    serde_json::json!({"id":g["id"],"status":g["status"],
                        "expected_funded_fraction":g["expected_funded_fraction"],"planned_usd":g["planned_usd"]})
                }).collect::<Vec<_>>()}));
            continue;
        }
        let (mut full_case, full_paths) = evaluate(
            life,
            own,
            bundle,
            &stocks,
            &bonds,
            &indices,
            "full_allowance",
            housing.as_ref(),
            &shared,
        );
        let (mut planned_case, planned_paths) = evaluate(
            life,
            own,
            bundle,
            &stocks,
            &bonds,
            &indices,
            "planned_spending",
            housing.as_ref(),
            &shared,
        );
        (planned_case.housing, full_case.housing) =
            housing::reports(life, &planned_paths, &full_paths);
        goals::attach_differences(
            &life.goals,
            &planned_paths.iter().map(|p| &p.goals).collect::<Vec<_>>(),
            &full_paths.iter().map(|p| &p.goals).collect::<Vec<_>>(),
            &mut full_case.goals,
            &mut full_case.gifts,
            &mut planned_case.goals,
            &mut planned_case.gifts,
            bundle.cad_usd,
        );
        let (left, right) = goals::histograms(
            &planned_paths
                .iter()
                .map(|p| p.essential_years_funded)
                .collect::<Vec<_>>(),
            &full_paths
                .iter()
                .map(|p| p.essential_years_funded)
                .collect::<Vec<_>>(),
            planned_case.essential_years as f64,
            true,
        );
        planned_case.essential_years_histogram = Some(left);
        full_case.essential_years_histogram = Some(right);
        full_case.essential_comparison = Some(goals::impact(
            &planned_paths
                .iter()
                .map(|p| p.essential_years_funded)
                .collect::<Vec<_>>(),
            &full_paths
                .iter()
                .map(|p| p.essential_years_funded)
                .collect::<Vec<_>>(),
            "years",
            planned_case.essential_years as f64,
            bundle.cad_usd,
        ));
        full_case.essential_years_cost_vs_planned = Some(goals::difference(
            &planned_paths
                .iter()
                .map(|p| p.essential_years_funded)
                .collect::<Vec<_>>(),
            &full_paths
                .iter()
                .map(|p| p.essential_years_funded)
                .collect::<Vec<_>>(),
        ));
        cases.push(full_case);
        planned_cases.push(planned_case);
        let household_stock = (own.allocation * bundle.liquid_wealth_usd
            + bundle.reserved_equity_usd)
            / bundle.total_wealth_usd;
        individual.push(serde_json::json!({"life_id":life.spec.id,"extra_now_usd":own.extra,"current_targets_funded":own.current_targets_funded,"liquid_stock_percent":100.0*own.allocation,"household_stock_percent":100.0*household_stock}));
    }
    // Stocks as a share of the spendable accounts the planner allocates.
    let current_liquid_stock_percent =
        100.0 * (bundle.current_equity_usd - bundle.reserved_equity_usd) / bundle.liquid_wealth_usd;
    if request.summary {
        return Ok(
            serde_json::json!({"kind":"tpaw_planned_summary","paths_per_case":request.paths,
            "current_liquid_stock_percent":current_liquid_stock_percent,
            "seed":request.seed,"relative_risk_aversion":request.relative_risk_aversion,
            "chain":request.chain,"bundle_sha256":bundle_hash,"lives":summaries}),
        );
    }
    let alternatives = vec![
        serde_json::json!({"id":"tpaw","label":"TPAW","gamma":gamma,"cases":cases,"individual":individual}),
        serde_json::json!({"id":"planned_spending","label":"Current trajectory","gamma":gamma,"cases":planned_cases,"individual":individual}),
    ];
    Ok(
        serde_json::json!({"schema_version":9,"goal_reporting_version":7,"kind":"tpaw_plan_comparison","evaluation":"independent_plans","relative_risk_aversion":request.relative_risk_aversion,"chain":request.chain,"as_of":bundle.as_of,"bundle_sha256":bundle_hash,"runtime_ms":clock.elapsed().as_millis(),"paths_per_case":request.paths,"seed":request.seed,"selected":request.selected,"cad_usd":bundle.cad_usd,"liquid_wealth_usd":bundle.liquid_wealth_usd,"reserved_accounts_usd":bundle.reserved_accounts_usd,"total_wealth_usd":bundle.total_wealth_usd,"current_stock_percent":100.0*bundle.current_equity_usd/bundle.total_wealth_usd,"current_liquid_stock_percent":current_liquid_stock_percent,"expected_stock_annual":bundle.expected_stock_annual,"expected_bond_annual":bundle.expected_bond_annual,"investment_drag_annual":0.005,"lives":lives.iter().map(|l|serde_json::json!({"id":l.spec.id,"title":l.spec.title,"child_count":l.spec.child_count,"salary_end_year":l.spec.salary_end_year,"home":l.spec.home,"housing_description":l.spec.housing_description,"housing_schedule":l.housing_schedule,"input_limitations":l.spec.input_limitations,"fingerprint":l.fingerprint,"regular_budget_usd":l.regular_budget_usd,"shared_gift_year":l.spec.shared_gift_year,"family_spending_assumptions":l.spec.family_spending_assumptions,"ordinary_tax_schedule":l.ordinary_tax_schedule,"retirement_facts":l.retirement_facts,"retirement_continuation":l.retirement_continuation(),"future_home_assumption":l.native_housing.as_ref().and_then(|h|h.ownership_assumption).map(|a|a.label())})).collect::<Vec<_>>(),"alternatives":alternatives,"limitations":bundle.limitations,"interpretation":"Conditional TPAW exploration. Relative risk aversion (RRA), not the TPAW risk-tolerance slider score, is the stated household input, shared by all plans. Spending adapts over time; today's extra allowance is not a guaranteed lifelong increase. Probabilities are model-conditional frequencies, not validated household safety bounds."}),
    )
}

fn read_request(path: PathBuf) -> Result<Vec<u8>> {
    if path.as_os_str() == "-" {
        let mut bytes = Vec::new();
        std::io::stdin().take(65_537).read_to_end(&mut bytes)?;
        ensure!(bytes.len() <= 65_536, "request too large");
        Ok(bytes)
    } else {
        Ok(std::fs::read(path)?)
    }
}

pub fn run(args: PreviewArgs) -> Result<()> {
    let value = match args.command {
        PreviewCommand::ComparePolicies { request } => {
            let bytes = std::fs::read(request)?;
            let mut report = compare_policies::compare(serde_json::from_slice(&bytes)?)?;
            report["input_sha256"] = digest(&bytes).into();
            report
        }
        PreviewCommand::Prepare { request } => {
            serde_json::to_value(prepare(serde_json::from_slice(&read_request(request)?)?)?)?
        }
        PreviewCommand::TaxAudit { bundle, request } => {
            let bytes = std::fs::read(bundle)?;
            tax_audit::run(
                &serde_json::from_slice(&bytes)?,
                serde_json::from_slice(&read_request(request)?)?,
                digest(&bytes),
            )?
        }
        PreviewCommand::NativePolicy { bundle, request } => {
            let bytes = std::fs::read(bundle)?;
            native_export::run(
                &serde_json::from_slice(&bytes)?,
                serde_json::from_slice(&read_request(request)?)?,
                digest(&bytes),
            )?
        }
        PreviewCommand::PlanningInputs { bundle, request } => {
            let bytes = std::fs::read(bundle)?;
            native_export::planning_inputs(
                &serde_json::from_slice(&bytes)?,
                serde_json::from_slice(&read_request(request)?)?,
                digest(&bytes),
            )?
        }
        PreviewCommand::Simulate { bundle, request } => {
            let bytes = std::fs::read(bundle)?;
            simulate(
                &serde_json::from_slice(&bytes)?,
                serde_json::from_slice(&read_request(request)?)?,
                digest(&bytes),
            )?
        }
    };
    println!("{}", serde_json::to_string(&value)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_opening_budget_preserves_preview_allowance_and_funding() {
        let l = life("opening-budget", 1000.);
        for wealth in [0., 10_000., 1_000_000.] {
            let p = policy(&l, wealth, 0.79, 0.004, 0.001, 0.03);
            let outcome = p.core.step(0, wealth, 0., 0., false).month_result;
            let budget = goals::monthly_budget(
                l.flexible[0],
                l.flexible[0],
                outcome.withdrawals_flexible,
                outcome.withdrawals_discretionary,
            );
            assert_eq!(p.extra, budget.extra);
            assert_eq!(
                p.allocation,
                outcome.after_withdrawals_allocation_savings_portfolio as f64
            );
            assert_eq!(
                p.current_targets_funded,
                outcome.withdrawals_essential + 1e-6 >= l.essential[0]
                    && outcome.withdrawals_flexible + outcome.withdrawals_discretionary + 1e-6
                        >= l.flexible[0]
            );
            if wealth == 0. {
                assert!(!p.current_targets_funded);
                assert_eq!(p.extra, 0.);
            }
        }
    }

    pub(super) fn life(id: &str, later_cost: f64) -> Life {
        let mut essential = vec![1000.0; 120];
        essential[60] = later_cost;
        Life {
            spec: LifeSpec {
                id: id.into(),
                title: id.into(),
                plan: PathBuf::new(),
                child_count: 1,
                salary_end_year: 2030,
                home: "rent".into(),
                housing_description: String::new(),
                input_limitations: vec![],
                shared_gift_year: None,
                family_spending_assumptions: vec![],
                recurring_line_prefixes: vec![],
                housing_outcomes: None,
            },
            fingerprint: String::new(),
            income: vec![0.0; 120],
            essential,
            flexible: vec![500.0; 120],
            regular_budget_usd: 1500.0,
            goals: vec![],
            ordinary_tax_schedule: vec![],
            retirement_facts: BTreeMap::new(),
            account_continuation: None,
            housing_schedule: vec![],
            housing_inputs: vec![],
            native_housing: None,
        }
    }
    #[test]
    fn legacy_life_inputs_do_not_invent_retirement_confirmations() {
        let mut value = serde_json::to_value(life("test", 1000.0)).unwrap();
        value.as_object_mut().unwrap().remove("retirement_facts");
        let loaded: Life = serde_json::from_value(value).unwrap();
        assert!(loaded.retirement_facts.is_empty());
    }

    #[test]
    fn planned_spending_retains_surplus_before_returns_and_keeps_goal_topups() {
        let l = life("test", 1000.0);
        let p = policy(&l, 500_000.0, 0.79, 0.004, 0.001, 0.03);
        for wealth in [50_000.0, 200_000.0, 500_000.0, 2_000_000.0] {
            let full = spending_month(&l, &p, 0, wealth, 0.01, 0.01, false);
            let planned = spending_month(&l, &p, 0, wealth, 0.01, 0.01, true);
            let f = full.month_result;
            let c = planned.month_result;
            let available = f.withdrawals_flexible + f.withdrawals_discretionary;
            assert!(
                (c.withdrawals_flexible + c.withdrawals_discretionary
                    - available.min(l.flexible[0]))
                .abs()
                    < 1e-6
            );
            assert_eq!(c.withdrawals_essential, f.withdrawals_essential);
            let saved = f.withdrawals_total - c.withdrawals_total;
            assert!(saved >= -1e-6);
            assert!(
                (planned.balance_ending - full.balance_ending - saved * (1.0 + 0.01_f32 as f64))
                    .abs()
                    < 1e-5
            );
        }
    }

    #[test]
    fn a_stretch_holding_a_stock_share_earns_its_blended_return() {
        let l = life("test", 1000.0);
        let p = policy(&l, 500_000.0, 0.79, 0.004, 0.001, 0.03);
        let (rs, rb) = (0.05_f64, -0.01_f64);
        let stretch = [Stretch {
            until: 1,
            policy: &p,
            engine: None,
            held: Some(0.9),
        }];
        let context = GoalContext {
            start_month: 1,
            demands: &[],
            years: &[2026],
            named_targets: &[0.0],
            planned_spending: false,
            housing: None,
            shared: &stretch,
        };
        let held = path(&l, &p, 500_000.0, &[rs], &[rb], &[0], &context);
        let after_spending = spending_month(&l, &p, 0, 500_000.0, 0., 0., false).balance_ending;
        // Independent account-dollar check, without the old f32 rounded
        // blended-return shortcut or TPAW's unconstrained allocation.
        let stocks = after_spending * f64::from(0.9_f32);
        let bonds = after_spending - stocks;
        let expected = stocks * (1. + f64::from(rs as f32)) + bonds * (1. + f64::from(rb as f32));
        assert_eq!(held.balances[0], expected);
        // The life's own allocation that month earns something else.
        assert_ne!(
            spending_month(&l, &p, 0, 500_000.0, rs as f32, rb as f32, false).balance_ending,
            expected
        );
    }

    #[test]
    fn identical_cashflows_share_initial_path_history() {
        let a = life("a", 1000.0);
        let b = life("b", 200_000.0);
        let p = policy(&b, 500_000.0, 4.0, 0.004, 0.001, 0.03);
        let idx = vec![0; 24];
        let returns = vec![0.001];
        let context = GoalContext {
            start_month: 1,
            demands: &[],
            years: &[2026; 24],
            named_targets: &[0.0; 24],
            planned_spending: false,
            housing: None,
            shared: &[],
        };
        let x = path(&a, &p, 500_000.0, &returns, &returns, &idx, &context);
        let y = path(&b, &p, 500_000.0, &returns, &returns, &idx, &context);
        assert_eq!(x.extras, y.extras);
        assert_eq!(x.balances, y.balances);
    }
    #[test]
    fn a_shared_prefix_gives_indistinguishable_lives_one_history_until_the_split() {
        // `a` and `b` share cashflows until month 60, then b's cost lands.
        let a = life("a", 1000.0);
        let b = life("b", 200_000.0);
        let pa = policy(&a, 500_000.0, 4.0, 0.004, 0.001, 0.03);
        let pb = policy(&b, 500_000.0, 4.0, 0.004, 0.001, 0.03);
        let idx = (0..120).collect::<Vec<u32>>();
        let returns = (0..120)
            .map(|m| if m % 7 == 0 { -0.03 } else { 0.01 })
            .collect::<Vec<f64>>();
        let bonds = vec![0.001; 120];
        let years = (0..120).map(|m| 2026 + m / 12).collect::<Vec<i32>>();
        let run = |life: &Life, p: &Policy, shared: &[Stretch<'_>]| {
            path(
                life,
                p,
                500_000.0,
                &returns,
                &bonds,
                &idx,
                &GoalContext {
                    start_month: 1,
                    demands: &[],
                    years: &years,
                    named_targets: &[0.0; 120],
                    planned_spending: false,
                    housing: None,
                    shared,
                },
            )
        };
        let shared = [Stretch {
            until: 60,
            policy: &pb,
            engine: None,
            held: None,
        }];
        let own_a = run(&a, &pa, &[]);
        let own_b = run(&b, &pb, &[]);
        let held_a = run(&a, &pa, &shared);
        let held_b = run(&b, &pb, &shared);
        // A chain of two segments from the same source is that one segment.
        let chained = [
            Stretch {
                until: 24,
                ..shared[0]
            },
            Stretch {
                until: 60,
                ..shared[0]
            },
        ];
        assert_eq!(run(&a, &pa, &chained).balances, held_a.balances);
        // Own policies already differ before the split: each reads its future.
        assert_ne!(own_a.balances[..5], own_b.balances[..5]);
        // Under the shared prefix both lives have ONE history through year 5.
        assert_eq!(held_a.balances[..5], held_b.balances[..5]);
        assert_eq!(held_a.extras[..5], held_b.extras[..5]);
        // The source life under its own prefix is exactly its own run.
        assert_eq!(held_b.balances, own_b.balances);
        // After the split the other life follows its own policy again.
        assert_ne!(held_a.balances[5..], held_b.balances[5..]);
    }

    #[test]
    fn assigning_withdrawals_to_named_goals_does_not_change_portfolio_paths() {
        let baseline = life("baseline", 1000.0);
        let mut named = baseline.clone();
        named.goals = vec![goals::GoalInput {
            id: "lifestyle".into(),
            label: "Lifestyle".into(),
            priority: 1,
            unit: scoring::GoalUnit::FractionOfCostFunded,
            target_description: "Full cost".into(),
            unsupported: None,
            gift_tier: None,
            slices: vec![(None, named.flexible.clone())],
        }];
        let p = policy(&baseline, 500_000.0, 0.79, 0.004, 0.001, 0.03);
        let returns = vec![-0.6, 0.005];
        let mut indices = vec![1; 120];
        indices[12] = 0;
        let years: Vec<i32> = (0..120).map(|m| 2026 + m / 12).collect();
        let run = |l: &Life| {
            path(
                l,
                &p,
                500_000.0,
                &returns,
                &returns,
                &indices,
                &GoalContext {
                    start_month: 1,
                    demands: &goals::demands(&l.goals),
                    years: &years,
                    named_targets: &named_targets(l),
                    planned_spending: false,
                    housing: None,
                    shared: &[],
                },
            )
        };
        let a = run(&baseline);
        let b = run(&named);
        assert_eq!(a.balances, b.balances);
        assert_eq!(a.extras, b.extras);
        assert_eq!(a.essential_failure, b.essential_failure);
        assert_eq!(a.worst_flexible_cut, b.worst_flexible_cut);
    }

    #[test]
    fn a_plans_result_is_unchanged_by_other_selected_plans() {
        let bundle = Bundle {
            opening_valuation: None,
            native_accounting: None,
            accounts: serde_json::Value::Null,
            schema_version: 4,
            as_of: "2026-01-01".into(),
            start_year: 2026,
            start_month: 1,
            cad_usd: 0.73,
            liquid_wealth_usd: 500_000.0,
            total_wealth_usd: 500_000.0,
            reserved_accounts_usd: 0.0,
            reserved_equity_usd: 0.0,
            current_equity_usd: 300_000.0,
            expected_stock_annual: 0.04,
            expected_bond_annual: 0.01,
            stocks: (0..130)
                .map(|i| if i % 2 == 0 { 0.02 } else { -0.01 })
                .collect(),
            bonds: vec![0.001; 130],
            lives: vec![life("a", 1000.0), life("b", 200_000.0)],
            limitations: vec![],
        };
        let run = |selected| {
            simulate(
                &bundle,
                Request {
                    selected,
                    paths: 32,
                    seed: 7000001,
                    relative_risk_aversion: 0.79,
                    chain: vec![],
                    summary: false,
                    detail: false,
                },
                "test".into(),
            )
            .unwrap()
        };
        let brief = |detail| {
            simulate(
                &bundle,
                Request {
                    selected: vec!["a".into()],
                    paths: 32,
                    seed: 7000001,
                    relative_risk_aversion: 0.79,
                    chain: vec![],
                    summary: true,
                    detail,
                },
                "test".into(),
            )
            .unwrap()
        };
        // The summary is the current trajectory only; detail adds both
        // trajectories' gifts and homes for the same life.
        let (short, long) = (brief(false), brief(true));
        assert_eq!(short["kind"], "tpaw_planned_summary");
        assert!(short["lives"][0]["detail"].is_null());
        for key in ["gifts", "housing"] {
            assert!(long["lives"][0]["detail"][key]["planned_spending"].is_array());
            assert!(long["lives"][0]["detail"][key]["tpaw"].is_array());
        }
        assert_eq!(
            short["lives"][0]["essential_shortfall_probability"],
            long["lives"][0]["essential_shortfall_probability"]
        );
        let alone = run(vec!["a".into()]);
        let together = run(vec!["a".into(), "b".into()]);
        assert_eq!(
            alone["alternatives"][0]["cases"][0],
            together["alternatives"][0]["cases"][0]
        );
        assert_eq!(
            alone["alternatives"][0]["individual"][0],
            together["alternatives"][0]["individual"][0]
        );
        assert_eq!(
            alone["alternatives"][1]["cases"][0],
            together["alternatives"][1]["cases"][0]
        );
        assert!(
            alone["alternatives"][1]["cases"][0]["years"]
                .as_array()
                .unwrap()
                .iter()
                .all(|y| y["extra_monthly_usd"]["p90"].as_f64().unwrap().abs() < 1e-6)
        );
        assert_eq!(default_paths(), 1_000);
        // Fractional RRA must survive the JSON receipt exactly. Only the math
        // casts to f32; a rounded f32 input receipt fails an exact UI check.
        assert_eq!(alone["relative_risk_aversion"].as_f64(), Some(0.79));
        let parsed: serde_json::Value =
            serde_json::from_str(&serde_json::to_string(&alone).unwrap()).unwrap();
        assert_eq!(parsed["relative_risk_aversion"].as_f64(), Some(0.79));
    }
    #[test]
    fn more_commitment_reduces_initial_extra() {
        let a = policy(&life("a", 1000.0), 500_000.0, 4.0, 0.004, 0.001, 0.03);
        let b = policy(&life("b", 200_000.0), 500_000.0, 4.0, 0.004, 0.001, 0.03);
        assert!(b.extra < a.extra);
    }
    #[test]
    fn mortgage_principal_reconciles_to_payments() {
        let p = 400_000.0;
        let r = 0.045;
        let payment = payment(p, r, 300);
        let monthly = (1.0 + r).powf(1.0 / 12.0) - 1.0;
        let mut balance = p;
        for _ in 0..60 {
            balance = balance * (1.0 + monthly) - payment;
        }
        assert!((balance - remaining(p, r, 300, 60)).abs() < 1e-6);
        assert_eq!(remaining(p, r, 300, 300), 0.0);
        assert!((super::payment(120_000.0, 0.0, 120) - 1000.0).abs() < 1e-9);
    }
    #[test]
    fn drift_changes_mean_without_changing_crash_order() {
        let base = vec![-0.2, 0.1, 0.02, -0.03];
        let shifted = shifted(&base, 0.02, 0.005);
        let log_mean = shifted.iter().map(|r| r.ln_1p()).sum::<f64>() / 4.0;
        assert!((log_mean * 12.0 - ((1.02_f64).ln() + (0.995_f64).ln())).abs() < 1e-12);
        assert!(shifted[0] < shifted[3] && shifted[3] < shifted[2] && shifted[2] < shifted[1]);
    }
}

#[cfg(test)]
mod valuation_tests {
    use super::*;
    #[test]
    fn quoted_account_marks_replace_all_sleeves_without_touching_other_accounts() {
        fn account(name: &str) -> read_model::AccountView {
            read_model::AccountView {
                name: name.into(),
                owner: "owner".into(),
                account_type: "Taxable".into(),
                unrestricted_funding: true,
                balance_usd: 100.0,
                equity_usd: 80.0,
                bond_usd: 10.0,
                cash_usd: 10.0,
                lot_backed: true,
                security_classes: None,
                currency: "usd".into(),
                native_balance: None,
                rebalance: None,
            }
        }
        let mut accounts = vec![account("broker"), account("other")];
        apply_valuation(
            &mut accounts,
            AccountValuation {
                account: "broker".into(),
                equity_usd: 90.0,
                bond_usd: 20.0,
                cash_usd: 5.0,
            },
        )
        .unwrap();
        assert_eq!(accounts[0].balance_usd, 115.0);
        assert_eq!(accounts[0].equity_usd, 90.0);
        assert_eq!(accounts[1].balance_usd, 100.0);
        assert!(
            apply_valuation(
                &mut accounts,
                AccountValuation {
                    account: "broker".into(),
                    equity_usd: f64::NAN,
                    bond_usd: 20.0,
                    cash_usd: 5.0
                }
            )
            .is_err()
        );
        assert_eq!(accounts[0].balance_usd, 115.0);
    }
}
