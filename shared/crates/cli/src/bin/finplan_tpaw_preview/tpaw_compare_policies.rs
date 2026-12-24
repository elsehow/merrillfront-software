//! Paired policy comparison over explicitly supplied, real monthly total returns
//! and dated cash needs. No embedded market or housing observations.
//!
//! The months are paid from the household's `accounts` through the shared
//! account runner, which taxes each sale by lot. A request without `accounts`
//! is refused.
use super::{goals::monthly_budget, quantiles};
use anyhow::{Result, anyhow, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use sim::account_ledger::{IncomeTax, Ledger, Opening, OwnerOpening, Paid, Rules, Wages};
use sim::block_bootstrap::block_bootstrap_indices;
use sim::runner::accounts::{self, Allocation, Market, Receipt, Spending};
use std::ops::{ControlFlow, Range};
use std::thread;
use strategy::conditional_plan::{Assumptions, CurrentBudget, Forecast, ForecastPolicy};
use strategy::withdrawal::common::TargetWithdrawals;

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

/// The household's accounts on the first month. Spending is drawn from them
/// and sales are taxed; `opening_wealth` must equal their sum, within a
/// dollar, with each taxable lot worth its shares at its pool's one price.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Accounts {
    opening: Opening,
    owner_opening: OwnerOpening,
    // Real gross USD and CAD wages, in explicit opening filer order.
    wages: Vec<[Wages; 2]>,
    annual_tax: AnnualTax,
    rules: Rules,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    opening_wealth: f64,
    months: Vec<Month>,
    // Paired stock and safe-sleeve real total returns.
    returns: Vec<[f64; 2]>,
    #[serde(default)]
    exchange_rate: Option<ExchangeRate>,
    accounts: Accounts,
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

#[derive(Default)]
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
    terminal: f64,
    bill_gap: f64,
    // Sum of monthly CRRA utility of everything spent.
    utility: f64,
    unfunded: f64,
    gain_tax: f64,
    pretax_tax: f64,
    annual: AnnualTotals,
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
}
impl Outcome {
    fn record(&mut self, budget: &Month, payment: &Payment, gamma: f32) -> Result<()> {
        ensure!(
            (0.0..=1.).contains(&payment.stock),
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
        "terminal_wealth":q(|p|p.terminal),
        "realized_gain_tax":q(|p|p.gain_tax),
    });
    summary["withdrawal_withheld"] = json!(q(|p| p.pretax_tax));
    summary["income_withheld"] = json!(q(|p| p.annual.income_withheld));
    summary["assessed_tax"] = json!(q(|p| p.annual.assessment));
    summary["tax_settlements"] = json!(q(|p| p.annual.settlement));
    summary["trading_costs"] = json!(q(|p| p.trading_costs));
    summary["estate_after_final_tax"] = json!(q(|p| p.estate));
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
        r.opening_wealth.is_finite() && r.opening_wealth > 0. && (0.1..=20.).contains(&r.gamma),
        "invalid wealth or risk"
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
    let account_book = {
        let accounts = &r.accounts;
        let tax = &accounts.annual_tax;
        ensure!(
            tax.months.len() == n && tax.months.iter().flatten().all(IncomeTax::valid),
            "expected gross benefits and prepayments for each month"
        );
        let wages = &accounts.wages;
        let owners = &accounts.owner_opening;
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
            ensure!(
                tax.months
                    .iter()
                    .skip(event.month.saturating_add(1))
                    .all(|pair| pair[filer] == IncomeTax::default()),
                "gross benefits and prepayments must stop after death"
            );
            ensure!(
                wages
                    .iter()
                    .skip(event.month.saturating_add(1))
                    .all(|wages| wages[filer] == Wages::default()),
                "monthly tax wages must stop after the filer's death"
            );
        }
        ensure!(
            owners.first_death.is_none_or(|event| event.month < n),
            "first death is outside the simulated months"
        );
        ensure!(
            owners.last_death.is_none_or(|event| event.month < n),
            "last death is outside the simulated months"
        );
        let ledger = Ledger::open_with_owners(
            &accounts.opening,
            &accounts.rules,
            owners,
            &tax.governmental_owners,
        )
        .map_err(|e| anyhow!(e))?;
        ensure!(
            (ledger.total() - r.opening_wealth).abs() <= 1.,
            "account positions do not sum to opening wealth"
        );
        (accounts, ledger)
    };
    // The run ends with the month of the last death; no month after it is
    // modeled or measured.
    let end = account_book.1.end_of_run(n);
    for row in &r.returns {
        ensure!(
            row.iter()
                .all(|x| (*x as f32).is_finite() && (*x as f32) > -1.),
            "invalid return"
        );
    }
    let tape = &r.returns;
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
    // The planning engine sees what the accounts are worth after tax: the
    // flat tax on pretax balances and the tax deferred on unrealized gains,
    // spread over the remaining years.
    let plannable = |ledger: &Ledger, month: usize, level: f64| {
        ledger.planning_resources(month, level, (n - month).div_ceil(12))
    };
    let planning_wealth = plannable(&account_book.1, 0, 1.);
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
            // The income the plan expects in month `m`, at the last level known
            // before it: the opening's in the first month.
            let expected_income = |m: usize| {
                let known = m.checked_sub(1).map_or(1., level);
                r.months[m].income + r.months[m].local_currency_income * (known - 1.)
            };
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
                let (a, opening) = &account_book;
                let mut ledger = opening.clone();
                accounts::run(
                    &mut ledger,
                    &mut p,
                    0..end,
                    |_, ledger, m| {
                        let budget = observed_budget(m)?;
                        let level = level(m);
                        let (stock, withdrawals) =
                            policy.decision(&engine, m, &budget, || plannable(ledger, m, level));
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
                                income_tax: Some(a.annual_tax.months[m]),
                                income: budget.income,
                                expected_income: expected_income(m),
                                essential: withdrawals.essential,
                                flexible: withdrawals.flexible,
                                extra: withdrawals.discretionary,
                                wages: Some(a.wages[m]),
                            },
                            budget,
                        )
                    },
                    |_, m| Market {
                        returns: tape[indices[m] as usize],
                        closing_level: level(m + 1),
                    },
                    |p, _, _, receipt: Receipt, budget| -> Result<_> {
                        let payment = Payment {
                            paid: receipt.paid,
                            stock: receipt.stock,
                        };
                        p.record(&budget, &payment, r.gamma)?;
                        if let Some(estate) = receipt.estate {
                            p.estate = estate;
                        }
                        Ok(ControlFlow::Continue(()))
                    },
                )?;
                p.terminal = ledger.resources();
                p.annual = AnnualTotals {
                    assessment: ledger.assessed_tax,
                    income_withheld: ledger.income_withheld,
                    settlement: ledger.tax_settlements,
                };
                p.gain_tax = ledger.realized_gain_tax;
                p.pretax_tax = ledger.pretax_withdrawal_tax;
                p.trading_costs = ledger.trading_costs;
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
    let mut report = json!({"paths":r.paths,"block_months":r.block_months,"gamma":r.gamma,"planned_spending":r.planned_spending,"seed":r.seed,
        "gift_target":r.months[..end].iter().map(|m|m.gift).sum::<f64>(),
        "scheduled_tax":r.months[..end].iter().map(|m|m.tax_bill).sum::<f64>(),
        "policies":(0..3).map(|i|summarize(&histories[i],names[i],weights[i],end as f64/12.,
            r.report_certainty_equivalent.then_some(f64::from(r.gamma)))).collect::<Vec<_>>()});
    report["sale_taxes"] = json!("lots");
    // What TPAW may not count as its own on the first month.
    report["deferred_gain_tax_at_opening"] =
        json!(account_book.1.deferred_gain_tax(0, 1., n.div_ceil(12)));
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
            super::compare(inputs(true), 1).unwrap(),
            super::compare(inputs(true), 2).unwrap()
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
            exchange_rate: None,
            accounts: accounts_in(
                household(
                    json!(["taxable", "pretax", "roth"]),
                    json!([0, 1, 2]),
                    json!([{"account": 0, "asset": "cash", "value": 10.}, lot("stock", 110., 40.),
                           lot("bond", 30., 30.), {"account": 1, "asset": "stock", "value": 30.},
                           {"account": 2, "asset": "stock", "value": 20.}]),
                ),
                ledger_rules(),
                24,
            ),
            report_certainty_equivalent: false,
            gamma: 2.,
            planned_spending: planned,
            paths: 3,
            block_months: 1,
            seed: 123,
        }
    }
    #[test]
    fn funding_modes_use_the_same_fixed_paths() {
        let adaptive = compare(inputs(false)).unwrap();
        let planned = compare(inputs(true)).unwrap();
        for i in 0..2 {
            let fixed = &planned["policies"][i];
            assert_eq!(fixed, &adaptive["policies"][i]);
            assert_eq!(fixed["joint_funded"], 3);
            // Payments are whole nominal cents, so a real total is a cent or two short.
            let gift = fixed["gift_delivered"]["p10"].as_f64().unwrap();
            assert!((gift - 24.).abs() < 0.05, "{gift}");
        }
        // A cent left over by whole-cent payments may be spent as extra.
        let extra = planned["policies"][2]["extra_usd_per_year"]["p50"]
            .as_f64()
            .unwrap();
        assert!(extra.abs() < 0.05, "{extra}");
        assert!(
            adaptive["policies"][2]["extra_usd_per_year"]["p50"]
                .as_f64()
                .unwrap()
                > 0.
        );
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
        r.accounts = alone_in(2, 1., 2);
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
    fn a_return_that_wipes_out_either_asset_is_refused() {
        for asset in 0..2 {
            let mut r = inputs(true);
            r.returns[0][asset] = -1.;
            assert_eq!(compare(r).unwrap_err().to_string(), "invalid return");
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

    /// An invented section: 60 percent stock, traded below 53 percent to 57 and above 67
    /// percent to 63, reviewed in January and July, buying STOCKS and BONDS.
    fn ledger_rules() -> Value {
        json!({"pretax_withdrawal_tax_rate": 0.25, "tax_realized_gains": true,
               "stock_payout_yield": 0.012, "bond_payout_yield": 0.012, "cash_interest": 0.,
               "inflation": 0.02,
               "rebalancing_rule": {
                   "schema_version": 1, "target": "0.6",
                   "band": {"lower_trigger": "0.53", "lower_destination": "0.57",
                            "upper_destination": "0.63", "upper_trigger": "0.67"},
                   "review_months": [1, 7], "min_cash_reserve": "0",
                   "stock_fund": "STOCKS", "bond_fund": "BONDS",
                   "fees": {"commission_per_share": "0.004", "min_commission": "0.7",
                            "spread_rate": "0.0003", "limit_buffer": "0.003"},
                   "max_gain_per_excess": "0.3", "min_excess_share": "0.2",
                   "trading_cost": "0.0011", "min_order_usd": "120", "invest_cash": false,
                   "sheltered": {"buy_stock_order": [], "sell_stock_order": []},
                   "cash_order": [], "replacements": {}}})
    }
    /// The accounts of the kinds `accounts`, each named by its kind, the sheltered ones each
    /// holding its own two funds; `order` is the cash order and every exchange order. Each
    /// position is a [`lot`] of the taxable account, or what an account holds of its stock (0),
    /// bonds (1) or cash (2) in whole dollars.
    fn household(accounts: Value, order: Value, positions: Value) -> Value {
        let mut balances =
            vec![json!({"cash": 0, "units": [0, 0]}); accounts.as_array().unwrap().len()];
        let mut lots = vec![];
        for p in positions.as_array().unwrap() {
            let Some((account, asset, dollars)) = p["account"].as_u64().map(|account| {
                (
                    account as usize,
                    p["asset"].as_str().unwrap(),
                    p["value"].as_f64().unwrap(),
                )
            }) else {
                lots.push(p.clone());
                continue;
            };
            match asset {
                "cash" => balances[account]["cash"] = json!((dollars * 100.) as u64),
                _ => {
                    balances[account]["units"][usize::from(asset == "bond")] =
                        json!((dollars * 1e8) as u64)
                }
            }
        }
        let kinds = accounts.as_array().unwrap();
        let funds: Vec<Value> = kinds
            .iter()
            .map(|k| {
                if k == "taxable" {
                    Value::Null
                } else {
                    json!([
                        format!("{}-STOCK", k.as_str().unwrap()),
                        format!("{}-BOND", k.as_str().unwrap())
                    ])
                }
            })
            .collect();
        let plans: Vec<Value> = kinds
            .iter()
            .map(|k| {
                if k == "pretax" {
                    json!("elective")
                } else {
                    Value::Null
                }
            })
            .collect();
        json!({"start": "2030-01", "accounts": accounts, "account_names": accounts,
               "account_funds": funds, "account_plans": plans, "balances": balances,
               "pools": {"STOCKS": {"asset": "stock", "ticks": 500_000},
                         "BONDS": {"asset": "bond", "ticks": 200_000}},
               "lots": lots, "carried_losses": [[0, 0, 0], [0, 0, 0]],
               "order": order,
               "usd_per_cad": 1., "tax_year": 2026,
               "us_filing_status": "MarriedJoint", "dates_of_birth": ["1970-03-01", "1972-03-01"],
               // A year before with no tax, nothing paid toward either year.
               "tax_position": {"tax": [0, 0], "withheld": [0, 0], "paid": [0, 0],
                                "next": [0, 0], "base": [0, 0], "paid_this_year": [0, 0],
                                "canada_owing": [0, 0]},
               // Nothing of the opening year before the opening.
               "year_to_date": {"pay": [[0, 0], [0, 0]], "benefits": [[0, 0, 0, 0], [0, 0, 0, 0]],
                                "leave": [[0, 0], [0, 0]], "withheld": [[0, 0], [0, 0]],
                                "payouts": [[0, 0], [0, 0]], "gains": [[0, 0, 0], [0, 0, 0]],
                                "rows": [[[], []], [[], []]]}})
    }
    const ADA: &str = "00000000-0000-0000-0000-000000000001";
    /// Ada's lot of the fund the rule buys, at its share price of 50 or 20 dollars.
    fn lot(asset: &str, value: f64, cost: f64) -> Value {
        let price = if asset == "stock" { 50. } else { 20. };
        let cents = (cost * 100.) as u64;
        json!({"pool": if asset == "stock" { "STOCKS" } else { "BONDS" }, "owner": ADA,
               "share_parts": (value / price * 1e4) as u64, "us_cost": cents, "ca_cost": cents,
               "acquired": "2015-06-01"})
    }
    /// The accounts as the household's request writes them: the first filer owns every
    /// taxable stock and bond lot and every pretax plan, and `months` months of pay and
    /// income are all zero.
    fn accounts_in(opening: Value, rules: Value, months: usize) -> Accounts {
        serde_json::from_value(accounts_value(opening, rules, months)).unwrap()
    }
    fn accounts_value(mut opening: Value, mut rules: Value, months: usize) -> Value {
        // The household's orders are the section's, by account name.
        let order = opening.as_object_mut().unwrap().remove("order").unwrap();
        let named = |taxable: bool| -> Vec<Value> {
            order
                .as_array()
                .unwrap()
                .iter()
                .map(|a| opening["account_names"][a.as_u64().unwrap() as usize].clone())
                .filter(|name| taxable || name != "taxable")
                .collect()
        };
        let section = &mut rules["rebalancing_rule"];
        section["cash_order"] = json!(named(true));
        section["sheltered"] = json!({"buy_stock_order": named(false),
                                      "sell_stock_order": named(false)});
        let ada = "00000000-0000-0000-0000-000000000001";
        let ben = "00000000-0000-0000-0000-000000000002";
        let kinds = opening["accounts"].as_array().unwrap().clone();
        let plans: Vec<Value> = kinds
            .iter()
            .map(|k| {
                if k == "pretax" {
                    json!(ada)
                } else {
                    Value::Null
                }
            })
            .collect();
        let pay = json!({"usd": 0., "cad": 0.});
        let none = json!({"withheld": {"us": pay, "canada": pay}, "cpp_cad": 0., "oas_cad": 0.,
                          "social_security_usd": 0., "governmental_usd": 0.});
        json!({
            "opening": opening,
            "rules": rules,
            "owner_opening": {
                "filers": [ada, ben],
                "purchase_owner": {"SoleOwner": ada}, "cash_interest_owner": {"SoleOwner": ada}
            },
            "wages": vec![json!([pay, pay]); months],
            "annual_tax": {"governmental_owners": plans, "months": vec![json!([none, none]); months]},
        })
    }
    /// `value` held as one bond position in an account, with no yields, inflation or trading cost,
    /// for `months` months.
    fn alone_in(account: usize, value: f64, months: usize) -> Accounts {
        let mut rules = ledger_rules();
        rules["stock_payout_yield"] = json!(0.);
        rules["bond_payout_yield"] = json!(0.);
        rules["inflation"] = json!(0.);
        rules["rebalancing_rule"]["fees"] = json!({"commission_per_share": "0", "min_commission": "0",
                                                  "spread_rate": "0", "limit_buffer": "0"});
        rules["rebalancing_rule"]["trading_cost"] = json!("0");
        accounts_in(
            household(
                json!(["taxable", "pretax", "roth"]),
                json!([0, 1, 2]),
                json!([{"account": account, "asset": "bond", "value": value}]),
            ),
            rules,
            months,
        )
    }
    /// Two years of heavy spending from appreciated taxable stock, with no income.
    fn drawdown() -> Request {
        drawdown_with_basis(200_000.)
    }
    /// The same, with the stock lot bought for `basis`.
    fn drawdown_with_basis(basis: f64) -> Request {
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
        r.accounts = accounts_in(
            household(
                json!(["taxable"]),
                json!([0]),
                json!([
                    lot("stock", 800_000., basis),
                    lot("bond", 200_000., 200_000.)
                ]),
            ),
            ledger_rules(),
            24,
        );
        r
    }
    #[test]
    fn first_death_changes_the_close_but_never_the_opening_quote() {
        let run = |month| {
            let mut r = drawdown();
            let a = "00000000-0000-0000-0000-000000000001";
            let b = "00000000-0000-0000-0000-000000000002";
            r.accounts.owner_opening = serde_json::from_value(json!({
                "filers": [a, b], "purchase_owner": {"SoleOwner": a},
                "cash_interest_owner": {"SoleOwner": a},
                "first_death": {"month": month, "died": a, "elects_out_of_rollover": true}
            }))
            .unwrap();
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
    fn the_last_death_ends_the_run_with_its_month() {
        let a = "00000000-0000-0000-0000-000000000001";
        let b = "00000000-0000-0000-0000-000000000002";
        // A request over `months` months with Ada's death in `first` and Ben's
        // in `last`.
        let request = |months: usize, first: Option<usize>, last: Option<usize>| {
            let mut r = drawdown();
            r.months.truncate(months);
            r.accounts.wages.truncate(months);
            r.accounts.annual_tax.months.truncate(months);
            r.accounts.owner_opening = serde_json::from_value(json!({
                "filers": [a, b], "purchase_owner": {"SoleOwner": a},
                "cash_interest_owner": {"SoleOwner": a},
                "first_death": first.map(|month| json!({
                    "month": month, "died": a, "elects_out_of_rollover": false
                })),
                "last_death": last.map(|month| json!({"month": month}))
            }))
            .unwrap();
            r
        };
        // In the opening month, both deaths in one month; in a December, where
        // the year's close is the run's; in a January, whose run closes the
        // year before and the month; in the horizon's last month.
        for (first, last) in [(0, 0), (3, 11), (3, 12), (12, 12), (3, 23)] {
            let ended = compare(request(24, Some(first), Some(last))).unwrap();
            let cut = compare(request(last + 1, Some(first), None)).unwrap();
            // A fixed target lives the months to the death as a run that ends
            // there does, and is measured over them alone; the run's last
            // return is the death's, so only its tax and what it leaves move.
            for i in [0, 1] {
                let [ended, cut] = [&ended, &cut].map(|r| &r["policies"][i]);
                for line in [
                    "joint_funded",
                    "gift_delivered",
                    "lifestyle_gap",
                    "cut_months",
                    "extra_usd_per_year",
                    "withdrawal_withheld",
                    "income_withheld",
                    "trading_costs",
                ] {
                    assert_eq!(ended[line], cut[line], "{first} {last} {line}");
                }
                let p50 = |r: &Value, line: &str| r[line]["p50"].as_f64().unwrap();
                let estate = p50(ended, "estate_after_final_tax");
                assert!(estate > 0.);
                assert!((estate - p50(cut, "estate_after_final_tax")).abs() < 0.05);
                assert!(p50(ended, "assessed_tax") > p50(cut, "assessed_tax"));
            }
            assert_eq!(ended["gift_target"], cut["gift_target"]);
        }
        assert!(compare(request(24, Some(3), Some(24))).is_err());
        assert!(compare(request(24, None, Some(5))).is_err());
        assert!(compare(request(24, Some(6), Some(5))).is_err());
    }

    #[test]
    fn prepayments_and_the_annual_bill_are_reported_separately() {
        let run = |n| {
            let mut r = drawdown();
            let a = "00000000-0000-0000-0000-000000000001";
            let b = "00000000-0000-0000-0000-000000000002";
            let accounts = &mut r.accounts;
            accounts.opening.lots[1].owner = serde_json::from_value(json!(b)).unwrap();
            accounts.owner_opening = serde_json::from_value(json!({
                "filers": [a,b], "purchase_owner":{"SoleOwner":a},
                "cash_interest_owner":{"SoleOwner":a}
            }))
            .unwrap();
            let monthly = IncomeTax {
                governmental_usd: 4_000.,
                withheld: sim::account_ledger::Withheld {
                    us: Wages {
                        usd: 1_000.,
                        cad: 0.,
                    },
                    ..Default::default()
                },
                ..IncomeTax::default()
            };
            for m in &mut r.months {
                m.income = 3_000.;
            }
            accounts.annual_tax = AnnualTax {
                governmental_owners: vec![None],
                months: vec![[monthly, IncomeTax::default()]; n],
            };
            compare(r)
        };
        let report = run(24).unwrap();
        for policy in report["policies"].as_array().unwrap() {
            // Withholding is kept in nominal cents and reported in real dollars.
            let withheld = policy["income_withheld"]["p50"].as_f64().unwrap();
            assert!((withheld - 24_000.).abs() < 0.01);
            assert!(policy["assessed_tax"]["p50"].as_f64().unwrap() > 0.);
            assert!(policy["tax_settlements"]["p50"].is_number());
        }
        assert!(run(23).is_err());
    }

    #[test]
    fn separate_opening_owners_support_an_explicit_wage_schedule() {
        let run = |wages: Vec<[Wages; 2]>, first_death: Option<usize>| {
            let mut r = drawdown();
            let a = "00000000-0000-0000-0000-000000000001";
            let b = "00000000-0000-0000-0000-000000000002";
            let accounts = &mut r.accounts;
            accounts.opening.lots[1].owner = serde_json::from_value(json!(b)).unwrap();
            accounts.owner_opening = serde_json::from_value(json!({
                "filers": [a, b],
                "purchase_owner": {"SoleOwner": a},
                "cash_interest_owner": {"SoleOwner": a},
                "first_death": first_death.map(|month| json!({
                    "month": month, "died": a, "elects_out_of_rollover": false
                }))
            }))
            .unwrap();
            accounts.wages = wages;
            compare(r)
        };
        let zero = Wages { usd: 0., cad: 0. };
        let baseline = run(vec![[zero; 2]; 24], None).unwrap();
        let mut wages = vec![[zero; 2]; 24];
        wages[..12].fill([
            Wages {
                usd: 0.,
                cad: 18_000.,
            },
            zero,
        ]);
        let employed = run(wages.clone(), None).unwrap();
        assert_ne!(
            baseline["policies"][1]["realized_gain_tax"],
            employed["policies"][1]["realized_gain_tax"]
        );
        assert!(run(wages.clone(), Some(11)).is_ok());
        assert!(run(wages.clone(), Some(10)).is_err());
        wages.pop();
        assert!(run(wages.clone(), None).is_err());
    }

    #[test]
    fn the_report_carries_the_tax_lines() {
        let report = compare(inputs(true)).unwrap();
        assert_eq!(report["sale_taxes"], "lots");
        assert!(report["deferred_gain_tax_at_opening"].as_f64().unwrap() >= 0.);
        for policy in report["policies"].as_array().unwrap() {
            for line in [
                "realized_gain_tax",
                "withdrawal_withheld",
                "trading_costs",
                "estate_after_final_tax",
            ] {
                assert!(policy[line]["p50"].as_f64().unwrap() >= 0., "{line}");
            }
            // Income covers this budget, so every path is funded.
            assert_eq!(policy["joint_funded"], 3);
        }
        assert_eq!(report["policies"][1]["opening_equity"], 0.8);
    }
    /// A request as a client writes it.
    fn request_json() -> Value {
        json!({
            "opening_wealth": 100., "months": [{"income": 0., "core": 1., "flexible": 0., "gift": 0.,
            "tax_bill": 0.}], "returns": [[0., 0.], [0., 0.]], "gamma": 2., "paths": 1,
            "block_months": 1, "seed": 1,
            "accounts": accounts_value(household(json!(["taxable"]), json!([0]),
                json!([lot("bond", 100., 100.)])), ledger_rules(), 1)
        })
    }
    #[test]
    fn a_request_needs_accounts_and_refuses_removed_fields() {
        assert!(serde_json::from_value::<Request>(request_json()).is_ok());
        let mut bare = request_json();
        bare.as_object_mut().unwrap().remove("accounts");
        assert_eq!(
            serde_json::from_value::<Request>(bare)
                .err()
                .unwrap()
                .to_string(),
            "missing field `accounts`"
        );
        for (field, value) in [
            ("annual_drag", json!(0.)),
            ("annual_distribution_tax_per_dollar", json!([0., 0.])),
            ("annual_distribution_tax_per_dollar_by_month", json!([])),
        ] {
            let mut r = request_json();
            r[field] = value;
            assert!(
                serde_json::from_value::<Request>(r)
                    .err()
                    .unwrap()
                    .to_string()
                    .starts_with(&format!("unknown field `{field}`")),
                "{field}"
            );
        }
        // The household's accounts are all required, and only one representation exists.
        for field in ["owner_opening", "wages", "annual_tax"] {
            let mut r = request_json();
            r["accounts"].as_object_mut().unwrap().remove(field);
            assert_eq!(
                serde_json::from_value::<Request>(r)
                    .err()
                    .unwrap()
                    .to_string(),
                format!("missing field `{field}`")
            );
        }
        let mut owned = request_json();
        owned["accounts"]["ownership"] = json!({});
        assert!(
            serde_json::from_value::<Request>(owned)
                .err()
                .unwrap()
                .to_string()
                .starts_with("unknown field `ownership`")
        );
        let mut reserved = request_json();
        reserved["accounts"]["reserve_unrealized_gain_tax"] = json!(false);
        assert!(
            serde_json::from_value::<Request>(reserved)
                .err()
                .unwrap()
                .to_string()
                .starts_with("unknown field `reserve_unrealized_gain_tax`")
        );
        let mut rate = request_json();
        rate["accounts"]["payout_tax_rate_by_month"] = json!([0.]);
        assert!(
            serde_json::from_value::<Request>(rate)
                .err()
                .unwrap()
                .to_string()
                .starts_with("unknown field `payout_tax_rate_by_month`")
        );
    }
    #[test]
    fn a_sale_that_funds_spending_is_taxed_by_lot() {
        let taxed = compare(drawdown()).unwrap();
        // The same stock bought at its present value has no gain to tax.
        let at_cost = compare(drawdown_with_basis(800_000.)).unwrap();
        for i in 0..3 {
            let (a, b) = (&taxed["policies"][i], &at_cost["policies"][i]);
            assert!(a["realized_gain_tax"]["p50"].as_f64().unwrap() > 10_000.);
            assert!(
                b["realized_gain_tax"]["p50"].as_f64().unwrap()
                    < a["realized_gain_tax"]["p50"].as_f64().unwrap() / 10.
            );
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
            r.accounts = alone_in(account, 100., 24);
            compare(r).unwrap()
        };
        // 24 months of 4 cost 96: a Roth pays it, a 401(k), which withholds a
        // fifth of every withdrawal, cannot.
        let (roth, pretax) = (all_in(2), all_in(1));
        for i in 0..2 {
            assert_eq!(roth["policies"][i]["joint_funded"], 3);
            assert_eq!(pretax["policies"][i]["joint_funded"], 0);
            assert!(
                pretax["policies"][i]["withdrawal_withheld"]["p50"]
                    .as_f64()
                    .unwrap()
                    > 19.
            );
        }
    }
    #[test]
    fn the_opening_quote_reserves_the_tax_deferred_on_unrealized_gains() {
        let report = compare(drawdown()).unwrap();
        assert!(report["deferred_gain_tax_at_opening"].as_f64().unwrap() > 50_000.);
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
            assert!(ce >= 96. - 0.05, "{ce}");
        }
        assert!(
            (with["policies"][0]["spending_certainty_equivalent_usd_per_year"]
                .as_f64()
                .unwrap()
                - 96.)
                .abs()
                < 0.05
        );
    }
    #[test]
    fn accounts_must_reconcile_to_the_request() {
        let mut wealth = inputs(true);
        wealth.opening_wealth += 1.5;
        assert_eq!(
            compare(wealth).err().unwrap().to_string(),
            "account positions do not sum to opening wealth"
        );
        let mut two = inputs(true);
        two.accounts.opening.accounts[1] = sim::account_ledger::Treatment::Taxable;
        assert_eq!(
            compare(two).err().unwrap().to_string(),
            "declare exactly one taxable account"
        );
    }

    #[test]
    fn unpaid_essential_spending_is_attributed_in_priority_order() {
        let mut r = inputs(false);
        r.opening_wealth = 1.;
        r.accounts = alone_in(2, 1., 24);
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
    }
}
