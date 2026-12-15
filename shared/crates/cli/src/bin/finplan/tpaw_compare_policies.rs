//! Paired policy comparison over explicitly supplied, real monthly total returns
//! and dated cash needs. No embedded market or housing observations.
//!
//! Without `accounts` every policy holds one pooled balance and only payouts
//! are taxed. With `accounts` the same months are paid from the household's
//! accounts through the shared account runner, which taxes each sale by lot.
use super::{goals::monthly_budget, quantiles};
use anyhow::{Result, anyhow, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use sim::account_ledger::{
    IncomeTax, Ledger, Opening, OwnerOpening, Ownership, Paid, Rules, Wages,
};
use sim::block_bootstrap::block_bootstrap_indices;
use sim::runner::accounts::{self, Allocation, Market, Receipt, Spending};
use std::ops::{ControlFlow, Range};
use std::thread;
use strategy::conditional_plan::{Assumptions, CurrentBudget, Forecast, ForecastPolicy};
use strategy::withdrawal::{common::TargetWithdrawals, pooled};

#[derive(Deserialize, Clone, Copy)]
#[serde(deny_unknown_fields)]
struct Month {
    income: f64,
    core: f64,
    flexible: f64,
    gift: f64,
    tax_bill: f64,
    // Parts of `core` and `income` denominated in the household's local
    // currency, valued at the opening exchange rate.
    #[serde(default)]
    local_currency_spending: f64,
    #[serde(default)]
    local_currency_income: f64,
}
/// A sampled real exchange rate for local-currency cash flows. The log
/// deviation follows `x' = persistence * x + shock`, with one shock per row of
/// `returns` drawn by the same block indices. Flows scale by `exp(x - opening)`.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExchangeRate {
    shocks: Vec<f64>,
    persistence: f64,
    opening_log_deviation: f64,
}
impl Month {
    fn essential(&self) -> f64 {
        self.tax_bill + self.core + self.gift
    }

    fn current_budget(&self) -> CurrentBudget {
        CurrentBudget {
            income: self.income,
            essential: self.essential(),
            flexible: self.flexible,
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AnnualTax {
    governmental_owners: Vec<Option<domain::id::MemberId>>,
    months: Vec<[IncomeTax; 2]>,
}

/// The household's accounts on the first month. When present, spending is
/// drawn from them and sales are taxed; `opening_wealth` must equal their sum.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Accounts {
    opening: Opening,
    ownership: Option<Ownership>,
    owner_opening: Option<OwnerOpening>,
    // Real gross USD and CAD wages, in explicit opening filer order.
    wages: Option<Vec<[Wages; 2]>>,
    annual_tax: Option<AnnualTax>,
    rules: Rules,
    // Tax rate on the taxable account's payouts, one per month. The per-dollar
    // distribution charges then inform the planning forecast only.
    payout_tax_rate_by_month: Vec<f64>,
    // TPAW plans with the accounts after the tax deferred on unrealized gains,
    // spread over the remaining years. False plans at face value: a control.
    #[serde(default = "yes")]
    reserve_unrealized_gain_tax: bool,
}
fn yes() -> bool {
    true
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    opening_wealth: f64,
    months: Vec<Month>,
    // Paired stock and safe-sleeve real total returns.
    returns: Vec<[f64; 2]>,
    annual_distribution_tax_per_dollar: [f64; 2],
    // Optional realized charge for each calendar month, one row per month.
    // Planning forecasts keep the constant above; empty means it applies throughout.
    #[serde(default)]
    annual_distribution_tax_per_dollar_by_month: Vec<[f64; 2]>,
    annual_drag: f64,
    #[serde(default)]
    exchange_rate: Option<ExchangeRate>,
    #[serde(default)]
    accounts: Option<Accounts>,
    // Also report the certainty equivalent of realized spending at `gamma`.
    #[serde(default)]
    report_certainty_equivalent: bool,
    gamma: f32,
    #[serde(default)]
    planned_spending: bool,
    paths: u32,
    block_months: u32,
    seed: u64,
}

struct AnnualTotals {
    assessment: f64,
    income_withheld: f64,
    settlement: f64,
}

#[derive(Default)]
struct Outcome {
    gift: f64,
    gift_gap: f64,
    cut: f64,
    cut_months: usize,
    max_monthly_cut: f64,
    core_gap: f64,
    streak: usize,
    longest: usize,
    extra: f64,
    tax: f64,
    terminal: f64,
    bill_gap: f64,
    // Sum of monthly CRRA utility of everything spent.
    utility: f64,
    // Account ledger only.
    unfunded: f64,
    gain_tax: f64,
    pretax_tax: f64,
    annual: Option<AnnualTotals>,
    trading_costs: f64,
    estate: f64,
}
#[derive(Clone, Copy)]
enum Policy {
    Fixed(f32),
    Tpaw { planned: bool },
}
struct Payment {
    paid: Paid,
    stock: f64,
    ending: f64,
}
impl Outcome {
    fn record(&mut self, budget: &Month, payment: &Payment, gamma: f32) -> Result<()> {
        ensure!(
            payment.ending.is_finite()
                && payment.ending >= 0.
                && (0.0..=1.).contains(&payment.stock),
            "invalid policy outcome"
        );
        let paid = payment.paid;
        // Obligations inside the essential bucket are paid in this order.
        let core_paid = (paid.essential - budget.tax_bill).clamp(0., budget.core);
        let gift_paid = (paid.essential - budget.tax_bill - budget.core).clamp(0., budget.gift);
        let flex = monthly_budget(budget.flexible, 0., paid.flexible, paid.extra);
        let cut = (budget.core - core_paid + budget.flexible - flex.flexible_funded).max(0.);
        self.cut += cut;
        self.core_gap += budget.core - core_paid;
        self.max_monthly_cut = self.max_monthly_cut.max(cut);
        if cut > 1. {
            self.cut_months += 1;
            self.streak += 1;
            self.longest = self.longest.max(self.streak);
        } else {
            self.streak = 0;
        }
        self.gift += gift_paid;
        self.bill_gap += (budget.tax_bill - paid.essential).max(0.);
        self.gift_gap += budget.gift - gift_paid;
        self.extra += flex.extra;
        // A month with nothing spent counts as one dollar, where utility is defined.
        let spent = core_paid + gift_paid + flex.flexible_funded + flex.extra;
        self.utility += scoring::utility::crra_utility(spent.max(1.), f64::from(gamma));
        self.unfunded += paid.unfunded;
        Ok(())
    }
}
impl Policy {
    /// Spending and allocation targets based on the opening resources.
    fn decision(
        self,
        engine: &ForecastPolicy,
        month: usize,
        budget: &Month,
        planning: impl FnOnce() -> f64,
    ) -> (f32, TargetWithdrawals) {
        match self {
            Self::Fixed(weight) => (
                weight,
                TargetWithdrawals {
                    essential: budget.essential(),
                    flexible: budget.flexible,
                    discretionary: 0.,
                },
            ),
            Self::Tpaw { planned } => {
                // ForecastPolicy computes affordable withdrawals and the resulting
                // allocation before the runner applies the sampled returns.
                let w = engine
                    .step_observed(month, planning(), 0., 0., planned, budget.current_budget())
                    .month_result;
                (
                    w.after_withdrawals_allocation_savings_portfolio,
                    TargetWithdrawals {
                        essential: w.withdrawals_essential,
                        flexible: w.withdrawals_flexible,
                        discretionary: w.withdrawals_discretionary,
                    },
                )
            }
        }
    }
}

/// The level spending that gives the mean monthly utility, as dollars a year.
fn certainty_equivalent(paths: &[Outcome], months: usize, gamma: f64) -> f64 {
    let mean = paths.iter().map(|p| p.utility).sum::<f64>() / (paths.len() * months) as f64;
    12. * if (gamma - 1.).abs() < 1e-12 {
        mean.exp()
    } else {
        ((1. - gamma) * mean).powf(1. / (1. - gamma))
    }
}

fn summarize(
    paths: &[Outcome],
    name: &str,
    opening_stock: f64,
    years: f64,
    accounts: bool,
    certainty_gamma: Option<f64>,
) -> Value {
    let q = |field: fn(&Outcome) -> f64| quantiles(paths.iter().map(field).collect());
    let mut summary = json!({
        "policy":name,"opening_equity":opening_stock,
        "joint_funded":paths.iter().filter(|p|p.cut+p.gift_gap+p.bill_gap+p.unfunded<=1.).count(),
        "protected_funded":paths.iter().filter(|p|p.core_gap+p.gift_gap+p.bill_gap+p.unfunded<=1.).count(),
        "max_monthly_cut":q(|p|p.max_monthly_cut),
        "gift_funded":paths.iter().filter(|p|p.gift_gap<=1.).count(),
        "gift_delivered":q(|p|p.gift),"lifestyle_gap":q(|p|p.cut),
        "cut_months":q(|p|p.cut_months as f64),"longest_cut_months":q(|p|p.longest as f64),
        "extra_usd_per_year":quantiles(paths.iter().map(|p|p.extra/years).collect()),
        "distribution_tax":q(|p|p.tax),"terminal_wealth":q(|p|p.terminal),
    });
    if accounts {
        summary["realized_gain_tax"] = json!(q(|p| p.gain_tax));
        if paths[0].annual.is_some() {
            summary.as_object_mut().unwrap().remove("distribution_tax");
            summary["payout_withheld"] = json!(q(|p| p.tax));
            summary["withdrawal_withheld"] = json!(q(|p| p.pretax_tax));
            summary["income_withheld"] = json!(q(|p| p.annual.as_ref().unwrap().income_withheld));
            summary["assessed_tax"] = json!(q(|p| p.annual.as_ref().unwrap().assessment));
            summary["tax_settlements"] = json!(q(|p| p.annual.as_ref().unwrap().settlement));
        } else {
            summary["pretax_withdrawal_tax"] = json!(q(|p| p.pretax_tax));
        }
        summary["trading_costs"] = json!(q(|p| p.trading_costs));
        summary["estate_after_final_tax"] = json!(q(|p| p.estate));
    }
    if let Some(gamma) = certainty_gamma {
        let months = (years * 12.).round() as usize;
        summary["spending_certainty_equivalent_usd_per_year"] =
            json!(certainty_equivalent(paths, months, gamma));
    }
    summary
}

pub(super) fn compare(r: Request, workers: usize) -> Result<Value> {
    let n = r.months.len();
    ensure!(
        (1..=1440).contains(&n)
            && (1..=8192).contains(&r.paths)
            && (2..=10000).contains(&r.returns.len())
            && r.block_months > 0
            && r.block_months as usize <= r.returns.len()
            && r.seed.checked_add(u64::from(r.paths) - 1).is_some(),
        "invalid calendar, path count or seed"
    );
    ensure!(
        r.opening_wealth.is_finite()
            && r.opening_wealth > 0.
            && (0.1..=20.).contains(&r.gamma)
            && (0.0..1.).contains(&r.annual_drag)
            && r.annual_distribution_tax_per_dollar
                .iter()
                .all(|x| (0.0..1.).contains(x))
            && (r.annual_distribution_tax_per_dollar_by_month.is_empty()
                || r.annual_distribution_tax_per_dollar_by_month.len() == n)
            && r.annual_distribution_tax_per_dollar_by_month
                .iter()
                .flatten()
                .all(|x| (0.0..1.).contains(x)),
        "invalid wealth, risk or charge"
    );
    ensure!(
        r.months.iter().all(|m| [
            m.income,
            m.core,
            m.flexible,
            m.gift,
            m.tax_bill,
            m.local_currency_spending,
            m.local_currency_income
        ]
        .iter()
        .all(|x| x.is_finite() && *x >= 0.)),
        "invalid cash flow"
    );
    ensure!(
        r.months
            .iter()
            .all(|m| m.local_currency_spending <= m.core && m.local_currency_income <= m.income),
        "local-currency portion exceeds cash flow"
    );
    if let Some(fx) = &r.exchange_rate {
        ensure!(
            fx.shocks.len() == r.returns.len()
                && fx.shocks.iter().all(|x| x.is_finite())
                && fx.persistence > 0.
                && fx.persistence <= 1.
                && fx.opening_log_deviation.is_finite(),
            "invalid exchange-rate model"
        );
    }
    let account_book = match &r.accounts {
        Some(accounts) => {
            ensure!(
                accounts.payout_tax_rate_by_month.len() == n
                    && accounts
                        .payout_tax_rate_by_month
                        .iter()
                        .all(|x| (0.0..1.).contains(x)),
                "invalid payout tax rate by month"
            );
            if let Some(tax) = &accounts.annual_tax {
                ensure!(
                    tax.months.len() == n && tax.months.iter().flatten().all(IncomeTax::valid),
                    "expected gross benefits and prepayments for each month"
                );
            }
            if let Some(wages) = &accounts.wages {
                let owners = accounts
                    .owner_opening
                    .as_ref()
                    .ok_or_else(|| anyhow!("monthly tax wages require explicit owners"))?;
                ensure!(
                    wages.len() == n && wages.iter().flatten().all(|wage| wage.valid()),
                    "monthly tax wages require one nonnegative row per month"
                );
                if let Some(event) = owners.first_death {
                    let filer = owners
                        .filers
                        .iter()
                        .position(|id| *id == event.died)
                        .ok_or_else(|| anyhow!("first death must name a joint filer"))?;
                    if let Some(tax) = &accounts.annual_tax {
                        ensure!(
                            tax.months
                                .iter()
                                .skip(event.month.saturating_add(1))
                                .all(|pair| pair[filer] == IncomeTax::default()),
                            "gross benefits and prepayments must stop after death"
                        );
                    }
                    ensure!(
                        wages
                            .iter()
                            .skip(event.month.saturating_add(1))
                            .all(|wages| wages[filer] == Wages::default()),
                        "monthly tax wages must stop after the filer's death"
                    );
                }
            }
            let mut ledger = match (&accounts.ownership, &accounts.owner_opening) {
                (Some(_), Some(_)) => anyhow::bail!("supply one ownership representation"),
                (Some(facts), None) => {
                    ensure!(
                        facts.first_death.is_none_or(|event| event.month < n),
                        "first death is outside the simulated months"
                    );
                    Ledger::open_attributed(&accounts.opening, &accounts.rules, facts)
                }
                (None, Some(facts)) => {
                    ensure!(
                        facts.first_death.is_none_or(|event| event.month < n),
                        "first death is outside the simulated months"
                    );
                    Ledger::open_with_owners(&accounts.opening, &accounts.rules, facts)
                }
                (None, None) => Ledger::open(&accounts.opening, &accounts.rules),
            }
            .map_err(|e| anyhow!(e))?;
            if accounts.wages.is_some() {
                ledger.use_monthly_wages().map_err(|e| anyhow!(e))?;
            }
            if let Some(tax) = &accounts.annual_tax {
                ledger
                    .use_annual_tax(&tax.governmental_owners)
                    .map_err(|e| anyhow!(e))?;
            }
            ensure!(
                (ledger.total() - r.opening_wealth).abs() <= 1.,
                "account positions do not sum to opening wealth"
            );
            Some((accounts, ledger))
        }
        None => None,
    };
    let drag = (1. - r.annual_drag).powf(1. / 12.);
    let monthly_tax = r.annual_distribution_tax_per_dollar.map(|x| x / 12.);
    let dated_tax: Vec<[f64; 2]> = r
        .annual_distribution_tax_per_dollar_by_month
        .iter()
        .map(|row| row.map(|x| x / 12.))
        .collect();
    // Any historical row can be drawn in any month. Check each asset at its
    // largest charge so validation is independent of the sampled paths.
    let max_tax: [f64; 2] = std::array::from_fn(|i| {
        dated_tax
            .iter()
            .map(|row| row[i])
            .fold(monthly_tax[i], f64::max)
    });
    let mut tape = Vec::with_capacity(r.returns.len());
    let mut gross = Vec::with_capacity(r.returns.len());
    for row in &r.returns {
        let before_tax: [f64; 2] = std::array::from_fn(|i| (1. + row[i]) * drag - 1.);
        gross.push(before_tax);
        let net: [f64; 2] = std::array::from_fn(|i| before_tax[i] - monthly_tax[i]);
        ensure!(
            (0..2).all(|i| (net[i] as f32).is_finite() && ((before_tax[i] - max_tax[i]) as f32) > -1.),
            "invalid net return"
        );
        tape.push(net);
    }
    let count = tape.len() as f64;
    let mean = |i: usize| tape.iter().map(|x| x[i]).sum::<f64>() / count;
    let logmean = tape.iter().map(|x| x[0].ln_1p()).sum::<f64>() / count;
    let variance = 12.
        * tape
            .iter()
            .map(|x| (x[0].ln_1p() - logmean).powi(2))
            .sum::<f64>()
        / count;
    let forecast = Forecast {
        income: r.months.iter().map(|m| m.income).collect(),
        essential: r.months.iter().map(Month::essential).collect(),
        flexible: r.months.iter().map(|m| m.flexible).collect(),
    };
    // The planning engine sees what the accounts are worth after tax: always
    // the flat tax on pretax balances, and by default the tax deferred on
    // unrealized gains spread over the remaining years.
    let reserve = r
        .accounts
        .as_ref()
        .is_some_and(|a| a.reserve_unrealized_gain_tax);
    let plannable = |ledger: &Ledger, month: usize, level: f64| {
        if reserve {
            ledger.planning_resources(month, level, (n - month).div_ceil(12))
        } else {
            ledger.resources()
        }
    };
    let planning_wealth = account_book
        .as_ref()
        .map_or(r.opening_wealth, |(_, ledger)| plannable(ledger, 0, 1.));
    let engine = ForecastPolicy::new(
        forecast,
        planning_wealth,
        Assumptions {
            gamma: r.gamma,
            stock_monthly: mean(0),
            bond_monthly: mean(1),
            stock_annual_log_variance: variance,
        },
    )?;
    let policies = [
        Policy::Fixed(0.90),
        Policy::Fixed(0.80),
        Policy::Tpaw {
            planned: r.planned_spending,
        },
    ];
    let run_paths = |paths: Range<u32>| -> Result<[Vec<Outcome>; 3]> {
        let mut histories = policies.map(|_| Vec::with_capacity(paths.len()));
        for path in paths {
            let indices = block_bootstrap_indices(
                r.seed + u64::from(path),
                r.block_months,
                0,
                n as u32,
                tape.len() as u32,
            );
            // Real value of the local currency against the opening rate, by month.
            let mut rate_levels = Vec::new();
            if let Some(fx) = &r.exchange_rate {
                let mut x = fx.opening_log_deviation;
                for &idx in &indices {
                    rate_levels.push((x - fx.opening_log_deviation).exp());
                    x = fx.persistence * x + fx.shocks[idx as usize];
                }
                // The level after the last month values the final tax year.
                rate_levels.push((x - fx.opening_log_deviation).exp());
            }
            let level = |m| rate_levels.get(m).copied().unwrap_or(1.);
            let observed_budget = |m: usize| -> Result<Month> {
                let mut budget = r.months[m];
                if let Some(&level) = rate_levels.get(m) {
                    budget.core += budget.local_currency_spending * (level - 1.);
                    budget.income += budget.local_currency_income * (level - 1.);
                    ensure!(
                        budget.core.is_finite() && budget.income.is_finite(),
                        "invalid revalued cash flow"
                    );
                }
                Ok(budget)
            };
            for (policy, history) in policies.iter().zip(&mut histories) {
                let mut p = Outcome::default();
                if let Some((a, opening)) = &account_book {
                    let mut ledger = opening.clone();
                    accounts::run(
                        &mut ledger,
                        &mut p,
                        0..n,
                        |_, ledger, m| {
                            let budget = observed_budget(m)?;
                            let level = level(m);
                            let (stock, withdrawals) = policy
                                .decision(&engine, m, &budget, || plannable(ledger, m, level));
                            // Fixed targets enter the account ledger at their declared decimal weights.
                            let target = match policy {
                                Policy::Fixed(_) => (f64::from(stock) * 1e4).round() / 1e4,
                                Policy::Tpaw { .. } => stock.into(),
                            };
                            Ok(Allocation {
                                target,
                                level,
                                decision: (budget, withdrawals),
                            })
                        },
                        |_, _, m, &(budget, withdrawals)| {
                            (
                                Spending {
                                    income_tax: a.annual_tax.as_ref().map(|y| y.months[m]),
                                    income: budget.income,
                                    essential: withdrawals.essential,
                                    flexible: withdrawals.flexible,
                                    extra: withdrawals.discretionary,
                                    payout_rate: a.payout_tax_rate_by_month[m],
                                    wages: a.wages.as_ref().map(|wages| wages[m]),
                                },
                                budget,
                            )
                        },
                        |_, m| Market {
                            returns: gross[indices[m] as usize],
                            closing_level: level(m + 1),
                        },
                        |p, _, receipt: Receipt, budget| -> Result<_> {
                            let payment = Payment {
                                paid: receipt.paid,
                                stock: receipt.stock,
                                ending: receipt.resources,
                            };
                            p.record(&budget, &payment, r.gamma)?;
                            if let Some(estate) = receipt.estate {
                                p.estate = estate;
                            }
                            Ok(ControlFlow::Continue(()))
                        },
                    )?;
                    p.terminal = ledger.resources();
                    p.annual = a.annual_tax.as_ref().map(|_| AnnualTotals {
                        assessment: ledger.assessed_tax,
                        income_withheld: ledger.income_withheld,
                        settlement: ledger.tax_settlements,
                    });
                    p.tax = ledger.payout_tax;
                    p.gain_tax = ledger.realized_gain_tax;
                    p.pretax_tax = ledger.pretax_withdrawal_tax;
                    p.trading_costs = ledger.trading_costs;
                } else {
                    let mut balance = r.opening_wealth;
                    let charge = |m| dated_tax.get(m).copied().unwrap_or(monthly_tax);
                    pooled::run(
                        &mut balance,
                        &mut p,
                        0..n,
                        |_, balance, m| {
                            let budget = observed_budget(m)?;
                            let (stock, withdrawals) =
                                policy.decision(&engine, m, &budget, || balance);
                            Ok(pooled::Decision {
                                income: budget.income,
                                withdrawals,
                                stock,
                                record: budget,
                            })
                        },
                        |_, m| {
                            let before_tax = gross[indices[m] as usize];
                            let charge = charge(m);
                            std::array::from_fn(|i| (before_tax[i] - charge[i]) as f32)
                        },
                        |p, m, receipt, budget| -> Result<_> {
                            let payment = Payment {
                                paid: Paid {
                                    essential: receipt.withdrawals.essential,
                                    flexible: receipt.withdrawals.flexible,
                                    extra: receipt.withdrawals.discretionary,
                                    unfunded: 0.,
                                },
                                stock: receipt.stock.into(),
                                ending: receipt.ending,
                            };
                            p.record(&budget, &payment, r.gamma)?;
                            let [stock_charge, bond_charge] = charge(m);
                            p.tax += receipt.invested
                                * (payment.stock * stock_charge
                                    + (1. - payment.stock) * bond_charge);
                            Ok(ControlFlow::Continue(()))
                        },
                    )?;
                    p.terminal = balance;
                }
                history.push(p);
            }
        }
        Ok(histories)
    };
    let histories = if workers <= 1 || r.paths == 1 {
        run_paths(0..r.paths)?
    } else {
        let chunk = r.paths.div_ceil(workers as u32);
        thread::scope(|scope| {
            let handles: Vec<_> = (0..r.paths)
                .step_by(chunk as usize)
                .map(|first| scope.spawn(move || run_paths(first..(first + chunk).min(r.paths))))
                .collect();
            let mut histories = policies.map(|_| Vec::with_capacity(r.paths as usize));
            // Merge in path order, including for the floating-point aggregates.
            for handle in handles {
                let part = handle
                    .join()
                    .map_err(|_| anyhow!("policy comparison worker panicked"))??;
                for (all, part) in histories.iter_mut().zip(part) {
                    all.extend(part);
                }
            }
            Ok::<_, anyhow::Error>(histories)
        })?
    };
    let names = ["90/10", "80/20", "TPAW"];
    let weights = [
        0.9,
        0.8,
        engine
            .step(0, planning_wealth, 0., 0., r.planned_spending)
            .month_result
            .after_withdrawals_allocation_savings_portfolio
            .into(),
    ];
    let by_account = account_book.is_some();
    let mut report = json!({"paths":r.paths,"block_months":r.block_months,"gamma":r.gamma,"planned_spending":r.planned_spending,"seed":r.seed,
        "gift_target":r.months.iter().map(|m|m.gift).sum::<f64>(),
        "scheduled_tax":r.months.iter().map(|m|m.tax_bill).sum::<f64>(),
        "policies":(0..3).map(|i|summarize(&histories[i],names[i],weights[i],n as f64/12.,by_account,
            r.report_certainty_equivalent.then_some(f64::from(r.gamma)))).collect::<Vec<_>>()});
    if let Some((_, ledger)) = &account_book {
        report["sale_taxes"] = json!("lots");
        // What TPAW may not count as its own on the first month.
        report["deferred_gain_tax_at_opening"] =
            json!(ledger.deferred_gain_tax(0, 1., n.div_ceil(12)));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn compare(r: Request) -> Result<Value> {
        super::compare(r, 1)
    }

    #[test]
    fn worker_count_preserves_paired_outcomes() {
        assert_eq!(
            super::compare(in_accounts(), 1).unwrap(),
            super::compare(in_accounts(), 2).unwrap()
        );
    }
    fn inputs(planned: bool) -> Request {
        Request {
            opening_wealth: 200.,
            months: (0..24)
                .map(|_| Month {
                    income: 10.,
                    core: 5.,
                    flexible: 2.,
                    gift: 1.,
                    tax_bill: 0.,
                    local_currency_spending: 4.,
                    local_currency_income: 0.,
                })
                .collect(),
            returns: vec![[0.012, 0.002], [-0.004, 0.002]],
            annual_distribution_tax_per_dollar: [0.012, 0.012],
            annual_distribution_tax_per_dollar_by_month: vec![],
            annual_drag: 0.,
            exchange_rate: None,
            accounts: None,
            report_certainty_equivalent: false,
            gamma: 2.,
            planned_spending: planned,
            paths: 3,
            block_months: 1,
            seed: 123,
        }
    }
    #[test]
    fn funding_modes_and_charges_use_the_same_fixed_paths() {
        let adaptive = compare(inputs(false)).unwrap();
        let planned = compare(inputs(true)).unwrap();
        for i in 0..2 {
            let fixed = &planned["policies"][i];
            assert_eq!(fixed, &adaptive["policies"][i]);
            assert_eq!(fixed["joint_funded"], 3);
            assert_eq!(fixed["gift_delivered"]["p10"], 24.);
            assert!(fixed["distribution_tax"]["p50"].as_f64().unwrap() > 0.);
        }
        assert_eq!(planned["policies"][2]["extra_usd_per_year"]["p50"], 0.);
        assert!(
            adaptive["policies"][2]["extra_usd_per_year"]["p50"]
                .as_f64()
                .unwrap()
                > 0.
        );
    }

    #[test]
    fn pooled_tpaw_matches_the_forecast_step_with_realized_returns() {
        let opening = 23.125;
        let forecast = Forecast {
            income: vec![7.25, 59., 1.125],
            essential: vec![31.5, 5., 4.5],
            flexible: vec![2.5, 3., 4.],
        };
        let engine = ForecastPolicy::new(
            forecast,
            opening,
            Assumptions {
                gamma: 2.,
                stock_monthly: 0.01,
                bond_monthly: 0.001,
                stock_annual_log_variance: 0.04,
            },
        )
        .unwrap();
        let budgets = [(7.25, 31.5), (67.25, 5.125), (1.125, 4.875)].map(|(income, core)| Month {
            income,
            core,
            flexible: 2.25,
            gift: 0.,
            tax_bill: 0.,
            local_currency_spending: 0.,
            local_currency_income: 0.,
        });
        let returns = [[0.0625, 0.], [0.0625, -0.015625], [-0.125, 0.03125]];
        for planned in [false, true] {
            let policy = Policy::Tpaw { planned };
            let mut actual = opening;
            let mut expected = opening;
            let completed = pooled::run(
                &mut actual,
                &mut expected,
                0..budgets.len(),
                |_, balance, month| {
                    let budget = budgets[month];
                    let (stock, withdrawals) = policy.decision(&engine, month, &budget, || balance);
                    Ok(pooled::Decision {
                        income: budget.income,
                        withdrawals,
                        stock,
                        record: budget,
                    })
                },
                |_, month| returns[month],
                |expected, month, receipt, budget| -> Result<_> {
                    let [stock, bond] = returns[month];
                    let outcome = engine.step_observed(
                        month,
                        *expected,
                        stock,
                        bond,
                        planned,
                        budget.current_budget(),
                    );
                    let w = outcome.month_result;
                    assert_eq!(
                        receipt.stock.to_bits(),
                        w.after_withdrawals_allocation_savings_portfolio.to_bits()
                    );
                    let paid = receipt.withdrawals;
                    assert_eq!(
                        [
                            paid.essential,
                            paid.flexible,
                            paid.discretionary,
                            receipt.ending
                        ]
                        .map(f64::to_bits),
                        [
                            w.withdrawals_essential,
                            w.withdrawals_flexible,
                            w.withdrawals_discretionary,
                            outcome.balance_ending
                        ]
                        .map(f64::to_bits),
                    );
                    *expected = outcome.balance_ending;
                    Ok(ControlFlow::Continue(()))
                },
            )
            .unwrap();
            assert_eq!(completed, budgets.len());
            assert_eq!(actual.to_bits(), expected.to_bits());
        }
    }

    #[test]
    fn dated_distribution_tax_replaces_the_constant_in_realized_returns() {
        let constant = compare(inputs(true)).unwrap();
        let mut same = inputs(true);
        same.annual_distribution_tax_per_dollar_by_month = vec![[0.012, 0.012]; 24];
        assert_eq!(compare(same).unwrap()["policies"], constant["policies"]);

        let mut higher = inputs(true);
        higher.annual_distribution_tax_per_dollar_by_month = (0..24)
            .map(|m| {
                if m < 12 {
                    [0.024, 0.024]
                } else {
                    [0.012, 0.012]
                }
            })
            .collect();
        let dated = compare(higher).unwrap();
        for i in 0..2 {
            let (a, b) = (&dated["policies"][i], &constant["policies"][i]);
            assert!(a["distribution_tax"]["p50"].as_f64() > b["distribution_tax"]["p50"].as_f64());
            assert!(a["terminal_wealth"]["p50"].as_f64() < b["terminal_wealth"]["p50"].as_f64());
        }

        let mut short = inputs(true);
        short.annual_distribution_tax_per_dollar_by_month = vec![[0.012, 0.012]; 23];
        assert!(compare(short).is_err());
    }
    #[test]
    fn sampled_exchange_rate_revalues_local_currency_flows() {
        let fixed = compare(inputs(true)).unwrap();
        let model = |shocks: Vec<f64>, persistence| ExchangeRate {
            shocks,
            persistence,
            opening_log_deviation: 0.,
        };
        // No shocks: the rate never moves and every policy is unchanged.
        let mut flat = inputs(true);
        flat.exchange_rate = Some(model(vec![0., 0.], 1.));
        assert_eq!(compare(flat).unwrap()["policies"], fixed["policies"]);

        // A local currency that only strengthens raises the cost of local spending.
        let mut stronger = inputs(true);
        stronger.exchange_rate = Some(model(vec![0.01, 0.01], 1.));
        let dearer = compare(stronger).unwrap();
        for i in 0..3 {
            let (a, b) = (&dearer["policies"][i], &fixed["policies"][i]);
            assert!(a["terminal_wealth"]["p50"].as_f64() < b["terminal_wealth"]["p50"].as_f64());
        }

        // Mean reversion from a weak opening rate also raises the cost, with no shocks at all.
        let mut reverting = inputs(true);
        reverting.exchange_rate = Some(ExchangeRate {
            shocks: vec![0., 0.],
            persistence: 0.9,
            opening_log_deviation: -0.2,
        });
        let reverted = compare(reverting).unwrap();
        assert!(
            reverted["policies"][1]["terminal_wealth"]["p50"].as_f64()
                < fixed["policies"][1]["terminal_wealth"]["p50"].as_f64()
        );

        let mut short = inputs(true);
        short.exchange_rate = Some(model(vec![0.], 1.));
        assert!(compare(short).is_err());
    }
    #[test]
    fn current_income_pays_revalued_core_spending() {
        let mut r = inputs(true);
        r.opening_wealth = 1.;
        let first = Month {
            income: 0.,
            core: 1.,
            flexible: 0.,
            gift: 0.,
            tax_bill: 0.,
            local_currency_spending: 0.,
            local_currency_income: 0.,
        };
        r.months = vec![
            first,
            Month {
                income: 100.,
                core: 10.,
                local_currency_spending: 10.,
                ..first
            },
        ];
        r.returns = vec![[0., 0.], [0.000001, 0.]];
        r.annual_distribution_tax_per_dollar = [0.; 2];
        r.exchange_rate = Some(ExchangeRate {
            shocks: vec![2_f64.ln(); 2],
            persistence: 1.,
            opening_log_deviation: 0.,
        });
        for policy in compare(r).unwrap()["policies"].as_array().unwrap() {
            assert_eq!(policy["lifestyle_gap"]["p50"], 0.);
            assert!((policy["terminal_wealth"]["p50"].as_f64().unwrap() - 80.).abs() < 0.0001);
        }
    }

    #[test]
    fn dated_charge_cannot_wipe_out_either_asset() {
        for asset in 0..2 {
            let mut r = inputs(true);
            r.returns[0][asset] = -0.99;
            r.annual_distribution_tax_per_dollar_by_month = vec![[0.; 2]; r.months.len()];
            r.annual_distribution_tax_per_dollar_by_month[1][asset] = 0.6;
            assert_eq!(compare(r).unwrap_err().to_string(), "invalid net return");
        }
    }

    #[test]
    fn local_currency_amounts_are_bounded_by_their_totals() {
        let mut spending = inputs(true);
        spending.months[0].local_currency_spending = spending.months[0].core + 1.;
        assert!(compare(spending).is_err());
        let mut income = inputs(true);
        income.months[0].local_currency_income = income.months[0].income + 1.;
        assert!(compare(income).is_err());
    }

    fn ledger_rules(tax_realized_gains: bool) -> Value {
        json!({"pretax_withdrawal_tax_rate": 0.25, "trade_cost_rate": 0.0001, "cash_floor": 0.,
               "tax_realized_gains": tax_realized_gains, "stock_payout_yield": 0.012,
               "bond_payout_yield": 0.012, "cash_interest": 0., "inflation": 0.02,
               "band": 0.02, "band_inside": 0.01, "review_months": [1, 7]})
    }
    fn household(accounts: Value, order: Value, positions: Value) -> Value {
        json!({"start": "2030-01", "accounts": accounts, "spending_order": order,
               "buy_stock_order": order, "sell_stock_order": order, "positions": positions,
               "stock_purchase_pool": "STOCKS", "bond_purchase_pool": "BONDS",
               "us_short_term_loss_carryforward": 0., "us_long_term_loss_carryforward": 0.,
               "canadian_net_capital_loss": 0., "usd_per_cad": 1., "tax_year": 2026,
               "us_filing_status": "MarriedJoint", "dates_of_birth": ["1970-03-01", "1972-03-01"],
               "wage_usd": 0., "wage_cad": 0., "working_months": 0})
    }
    fn lot(asset: &str, value: f64, cost: f64) -> Value {
        json!({"account": 0, "asset": asset, "value": value, "us_cost": cost, "ca_cost": cost,
               "pool": if asset == "stock" { "STOCKS" } else { "BONDS" }, "acquired": "2015-06-01"})
    }
    /// The small invented budget held in a taxable, a pretax and a Roth account.
    fn in_accounts() -> Request {
        let mut r = inputs(true);
        r.accounts = Some(
            serde_json::from_value(json!({
                "opening": household(
                    json!(["taxable", "pretax", "roth"]),
                    json!([0, 1, 2]),
                    json!([{"account": 0, "asset": "cash", "value": 10.}, lot("stock", 110., 40.),
                           lot("bond", 30., 30.), {"account": 1, "asset": "stock", "value": 30.},
                           {"account": 2, "asset": "stock", "value": 20.}]),
                ),
                "rules": ledger_rules(true),
                "payout_tax_rate_by_month": vec![0.3; 24],
            }))
            .unwrap(),
        );
        r
    }
    /// Two years of heavy spending from appreciated taxable stock, with no income.
    fn drawdown(tax_realized_gains: bool) -> Request {
        let mut r = inputs(true);
        r.opening_wealth = 1_000_000.;
        for m in &mut r.months {
            *m = Month {
                income: 0.,
                core: 20_000.,
                flexible: 0.,
                gift: 0.,
                tax_bill: 0.,
                local_currency_spending: 0.,
                local_currency_income: 0.,
            };
        }
        r.accounts = Some(
            serde_json::from_value(json!({
                "opening": household(
                    json!(["taxable"]),
                    json!([0]),
                    json!([lot("stock", 800_000., 200_000.), lot("bond", 200_000., 200_000.)]),
                ),
                "rules": ledger_rules(tax_realized_gains),
                "payout_tax_rate_by_month": vec![0.3; 24],
            }))
            .unwrap(),
        );
        r
    }
    #[test]
    fn first_death_changes_the_close_but_never_the_opening_quote() {
        let run = |month| {
            let mut r = drawdown(true);
            let a = "00000000-0000-0000-0000-000000000001";
            let b = "00000000-0000-0000-0000-000000000002";
            r.accounts.as_mut().unwrap().ownership = Some(serde_json::from_value(json!({
                "filers":[a,b], "taxable":{"SoleOwner":a}, "wage_earner":a, "opening_loss_owner":a,
                "first_death":{"month":month,"died":a,"elects_out_of_rollover":true}
            })).unwrap());
            compare(r)
        };
        let early = run(0).unwrap();
        let late = run(23).unwrap();
        assert_eq!(
            early["deferred_gain_tax_at_opening"],
            late["deferred_gain_tax_at_opening"]
        );
        assert_ne!(
            early["policies"][1]["realized_gain_tax"],
            late["policies"][1]["realized_gain_tax"]
        );
        assert!(run(24).is_err());
    }

    #[test]
    fn prepayments_and_the_annual_bill_are_reported_separately() {
        let run = |n, missing: bool| {
            let mut r = drawdown(true);
            let a = "00000000-0000-0000-0000-000000000001";
            let b = "00000000-0000-0000-0000-000000000002";
            let accounts = r.accounts.as_mut().unwrap();
            accounts.owner_opening = Some(
                serde_json::from_value(json!({
                    "filers": [a,b], "positions": [a,b], "purchase_owner":{"SoleOwner":a},
                    "cash_interest_owner":{"SoleOwner":a}, "wages_usd":[0.,0.],
                    "opening_loss_owner":a
                }))
                .unwrap(),
            );
            if !missing {
                accounts.wages = Some(vec![[Wages::default(); 2]; 24]);
            }
            let monthly = IncomeTax {
                governmental_usd: 4_000.,
                withheld: Wages {
                    usd: 1_000.,
                    cad: 0.,
                },
                ..IncomeTax::default()
            };
            for m in &mut r.months {
                m.income = 3_000.;
            }
            accounts.annual_tax = Some(AnnualTax {
                governmental_owners: vec![None],
                months: vec![[monthly, IncomeTax::default()]; n],
            });
            compare(r)
        };
        let report = run(24, false).unwrap();
        for policy in report["policies"].as_array().unwrap() {
            assert_eq!(policy["income_withheld"]["p50"], 24_000.);
            assert!(policy.get("distribution_tax").is_none());
            assert!(policy["assessed_tax"]["p50"].as_f64().unwrap() > 0.);
            assert!(policy["tax_settlements"]["p50"].is_number());
        }
        assert!(run(23, false).is_err());
        assert!(run(24, true).is_err());
    }

    #[test]
    fn separate_opening_owners_support_an_explicit_wage_schedule() {
        let run = |wages: Option<Vec<[Wages; 2]>>, first_death: Option<usize>| {
            let mut r = drawdown(true);
            let a = "00000000-0000-0000-0000-000000000001";
            let b = "00000000-0000-0000-0000-000000000002";
            let accounts = r.accounts.as_mut().unwrap();
            accounts.owner_opening = Some(
                serde_json::from_value(json!({
                    "filers": [a, b],
                    "positions": [a, b],
                    "purchase_owner": {"SoleOwner": a},
                    "cash_interest_owner": {"SoleOwner": a},
                    "wages_usd": [0., 0.],
                    "opening_loss_owner": a,
                    "first_death": first_death.map(|month| json!({
                        "month": month, "died": a, "elects_out_of_rollover": false
                    }))
                }))
                .unwrap(),
            );
            accounts.wages = wages;
            compare(r)
        };
        let baseline = run(None, None).unwrap();
        let zero = Wages { usd: 0., cad: 0. };
        assert_eq!(baseline, run(Some(vec![[zero; 2]; 24]), None).unwrap());
        let mut wages = vec![[zero; 2]; 24];
        wages[..12].fill([
            Wages {
                usd: 0.,
                cad: 18_000.,
            },
            zero,
        ]);
        let employed = run(Some(wages.clone()), None).unwrap();
        assert_ne!(
            baseline["policies"][1]["realized_gain_tax"],
            employed["policies"][1]["realized_gain_tax"]
        );
        assert!(run(Some(wages.clone()), Some(11)).is_ok());
        assert!(run(Some(wages.clone()), Some(10)).is_err());
        wages.pop();
        assert!(run(Some(wages.clone()), None).is_err());
        let mut missing_owners = drawdown(true);
        wages.push([zero; 2]);
        missing_owners.accounts.as_mut().unwrap().wages = Some(wages);
        assert!(compare(missing_owners).is_err());
    }

    #[test]
    fn accounts_add_the_tax_lines_and_leave_the_pooled_report_alone() {
        let pooled = compare(inputs(true)).unwrap();
        assert!(pooled.get("sale_taxes").is_none());
        assert!(pooled["policies"][1].get("realized_gain_tax").is_none());
        let by_account = compare(in_accounts()).unwrap();
        assert_eq!(by_account["sale_taxes"], "lots");
        assert!(by_account["deferred_gain_tax_at_opening"].as_f64().unwrap() >= 0.);
        assert!(pooled.get("deferred_gain_tax_at_opening").is_none());
        for policy in by_account["policies"].as_array().unwrap() {
            for line in [
                "realized_gain_tax",
                "pretax_withdrawal_tax",
                "trading_costs",
                "estate_after_final_tax",
            ] {
                assert!(policy[line]["p50"].as_f64().unwrap() >= 0., "{line}");
            }
            // Income covers this budget, so every path is funded either way.
            assert_eq!(policy["joint_funded"], 3);
            assert!(policy["distribution_tax"]["p50"].as_f64().unwrap() > 0.);
        }
        assert_eq!(by_account["policies"][1]["opening_equity"], 0.8);
    }
    #[test]
    fn account_paths_use_gross_returns_and_ledger_payout_tax() {
        let report = compare(in_accounts()).unwrap();
        let mut charged = in_accounts();
        charged.annual_distribution_tax_per_dollar_by_month =
            vec![[0.08, 0.12]; charged.months.len()];
        assert_eq!(compare(charged).unwrap(), report);
    }
    #[test]
    fn a_sale_that_funds_spending_is_taxed_by_lot() {
        let taxed = compare(drawdown(true)).unwrap();
        let untaxed = compare(drawdown(false)).unwrap();
        for i in 0..3 {
            let (a, b) = (&taxed["policies"][i], &untaxed["policies"][i]);
            assert!(a["realized_gain_tax"]["p50"].as_f64().unwrap() > 10_000.);
            assert_eq!(b["realized_gain_tax"]["p90"], 0.);
            assert!(a["terminal_wealth"]["p50"].as_f64() < b["terminal_wealth"]["p50"].as_f64());
            assert!(
                a["estate_after_final_tax"]["p50"].as_f64() <= a["terminal_wealth"]["p50"].as_f64()
            );
            assert!(a["trading_costs"]["p50"].as_f64().unwrap() > 0.);
        }
    }
    #[test]
    fn a_pretax_dollar_pays_for_less_than_a_roth_dollar() {
        let all_in = |account: usize| {
            let mut r = inputs(true);
            r.opening_wealth = 100.;
            for m in &mut r.months {
                m.income = 0.;
                m.core = 4.;
                m.flexible = 0.;
                m.gift = 0.;
                m.local_currency_spending = 0.;
            }
            r.returns = vec![[0., 0.], [0.000001, 0.]];
            r.annual_distribution_tax_per_dollar = [0.; 2];
            let mut rules = ledger_rules(true);
            rules["stock_payout_yield"] = json!(0.);
            rules["bond_payout_yield"] = json!(0.);
            rules["inflation"] = json!(0.);
            r.accounts = Some(
                serde_json::from_value(json!({
                    "opening": household(
                        json!(["taxable", "pretax", "roth"]),
                        json!([0, 1, 2]),
                        json!([{"account": account, "asset": "bond", "value": 100.}]),
                    ),
                    "rules": rules,
                    "payout_tax_rate_by_month": vec![0.; 24],
                }))
                .unwrap(),
            );
            compare(r).unwrap()
        };
        // 24 months of 4 cost 96: a Roth pays it, a pretax account taxed at 25% cannot.
        let (roth, pretax) = (all_in(2), all_in(1));
        for i in 0..2 {
            assert_eq!(roth["policies"][i]["joint_funded"], 3);
            assert_eq!(pretax["policies"][i]["joint_funded"], 0);
            assert!(
                pretax["policies"][i]["pretax_withdrawal_tax"]["p50"]
                    .as_f64()
                    .unwrap()
                    > 24.
            );
        }
    }
    #[test]
    fn tpaw_plans_on_what_the_accounts_are_worth_after_deferred_tax() {
        let at_face = |reserve: bool| {
            let mut r = drawdown(true);
            r.planned_spending = false;
            r.accounts.as_mut().unwrap().reserve_unrealized_gain_tax = reserve;
            compare(r).unwrap()
        };
        let (reserved, face) = (at_face(true), at_face(false));
        // The fixed policies never consult the planning balance.
        for i in 0..2 {
            assert_eq!(reserved["policies"][i], face["policies"][i]);
        }
        // Counting the deferred tax as wealth lets TPAW spend what it will owe.
        assert!(reserved["deferred_gain_tax_at_opening"].as_f64().unwrap() > 50_000.);
        let (a, b) = (&reserved["policies"][2], &face["policies"][2]);
        assert_ne!(a, b);
        assert!(a["extra_usd_per_year"]["p50"].as_f64() <= b["extra_usd_per_year"]["p50"].as_f64());
        assert!(a["lifestyle_gap"]["p90"].as_f64() <= b["lifestyle_gap"]["p90"].as_f64());
    }
    #[test]
    fn the_certainty_equivalent_is_reported_only_when_asked() {
        let mut asked = inputs(true);
        asked.report_certainty_equivalent = true;
        let (with, without) = (compare(asked).unwrap(), compare(inputs(true)).unwrap());
        for i in 0..3 {
            assert!(
                without["policies"][i]
                    .get("spending_certainty_equivalent_usd_per_year")
                    .is_none()
            );
            // Every path pays 5 + 2 + 1 a month, so the level equivalent is 96 a year.
            let ce = with["policies"][i]["spending_certainty_equivalent_usd_per_year"]
                .as_f64()
                .unwrap();
            assert!(ce >= 96. - 1e-9, "{ce}");
        }
        assert!(
            (with["policies"][0]["spending_certainty_equivalent_usd_per_year"]
                .as_f64()
                .unwrap()
                - 96.)
                .abs()
                < 1e-9
        );
    }
    #[test]
    fn accounts_must_reconcile_to_the_request() {
        let mut wealth = in_accounts();
        wealth.opening_wealth += 1.5;
        assert_eq!(
            compare(wealth).err().unwrap().to_string(),
            "account positions do not sum to opening wealth"
        );
        let mut rates = in_accounts();
        rates
            .accounts
            .as_mut()
            .unwrap()
            .payout_tax_rate_by_month
            .pop();
        assert!(compare(rates).is_err());
        let mut two = in_accounts();
        two.accounts.as_mut().unwrap().opening.accounts[1] =
            sim::account_ledger::Treatment::Taxable;
        assert_eq!(
            compare(two).err().unwrap().to_string(),
            "declare exactly one taxable account"
        );
    }

    #[test]
    fn unpaid_essential_spending_is_attributed_in_priority_order() {
        let mut r = inputs(false);
        r.opening_wealth = 1.;
        for m in &mut r.months {
            m.income = 10.;
            m.tax_bill = 3.;
            m.core = 6.;
            m.gift = 3.;
        }
        let result = compare(r).unwrap();
        let fixed = &result["policies"][0];
        assert_eq!(fixed["gift_delivered"]["p50"], 25.);
        assert_eq!(fixed["cut_months"]["p50"], 24.);
        assert_eq!(fixed["max_monthly_cut"]["p50"], 2.);
        assert_eq!(fixed["gift_funded"], 0);
        assert_eq!(fixed["distribution_tax"]["p50"], 0.);
    }
}
