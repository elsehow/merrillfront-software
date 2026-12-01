//! Paired pooled-wealth policy comparison over explicitly supplied, real monthly
//! total returns and dated cash needs. No embedded market or housing observations.
use super::{goals::monthly_budget, quantiles};
use anyhow::{Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use sim::block_bootstrap::block_bootstrap_indices;
use strategy::conditional_plan::{Assumptions, CurrentBudget, Forecast, ForecastPolicy};
use strategy::withdrawal::common::{
    TargetWithdrawals, apply_allocation, apply_contributions_and_withdrawals,
};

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
    gamma: f32,
    #[serde(default)]
    planned_spending: bool,
    paths: u32,
    block_months: u32,
    seed: u64,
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
}
#[derive(Clone, Copy)]
enum Policy {
    Fixed(f32),
    Tpaw { planned: bool },
}
struct Payment {
    essential: f64,
    flexible: f64,
    extra: f64,
    stock: f64,
    ending: f64,
}
impl Policy {
    fn step(
        self,
        engine: &ForecastPolicy,
        month: usize,
        budget: &Month,
        balance: f64,
        returns: [f32; 2],
    ) -> Payment {
        match self {
            Self::Tpaw { planned } => {
                let step = engine.step_observed(
                    month,
                    balance,
                    returns[0],
                    returns[1],
                    planned,
                    CurrentBudget {
                        income: budget.income,
                        essential: budget.essential(),
                        flexible: budget.flexible,
                    },
                );
                let w = step.month_result;
                Payment {
                    essential: w.withdrawals_essential,
                    flexible: w.withdrawals_flexible,
                    extra: w.withdrawals_discretionary,
                    stock: w.after_withdrawals_allocation_savings_portfolio.into(),
                    ending: step.balance_ending,
                }
            }
            Self::Fixed(weight) => {
                let flow = apply_contributions_and_withdrawals(
                    balance,
                    budget.income,
                    TargetWithdrawals {
                        essential: budget.essential(),
                        flexible: budget.flexible,
                        discretionary: 0.,
                    },
                );
                let alloc = apply_allocation(weight, returns[0], returns[1], flow.balance, 0.);
                Payment {
                    essential: flow.withdrawals.essential,
                    flexible: flow.withdrawals.flexible,
                    extra: 0.,
                    stock: weight.into(),
                    ending: alloc.balance,
                }
            }
        }
    }
}

fn summarize(paths: &[Outcome], name: &str, opening_stock: f64, years: f64) -> Value {
    let q = |field: fn(&Outcome) -> f64| quantiles(paths.iter().map(field).collect());
    json!({
        "policy":name,"opening_equity":opening_stock,
        "joint_funded":paths.iter().filter(|p|p.cut+p.gift_gap+p.bill_gap<=1.).count(),
        "protected_funded":paths.iter().filter(|p|p.core_gap+p.gift_gap+p.bill_gap<=1.).count(),
        "max_monthly_cut":q(|p|p.max_monthly_cut),
        "gift_funded":paths.iter().filter(|p|p.gift_gap<=1.).count(),
        "gift_delivered":q(|p|p.gift),"lifestyle_gap":q(|p|p.cut),
        "cut_months":q(|p|p.cut_months as f64),"longest_cut_months":q(|p|p.longest as f64),
        "extra_usd_per_year":quantiles(paths.iter().map(|p|p.extra/years).collect()),
        "distribution_tax":q(|p|p.tax),"terminal_wealth":q(|p|p.terminal),
    })
}

pub(super) fn compare(r: Request) -> Result<Value> {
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
        let net = std::array::from_fn(|i| before_tax[i] - monthly_tax[i]);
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
    let engine = ForecastPolicy::new(
        forecast,
        r.opening_wealth,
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
    let mut histories = policies.map(|_| Vec::with_capacity(r.paths as usize));
    for path in 0..r.paths {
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
        }
        for (policy, history) in policies.iter().zip(&mut histories) {
            let mut p = Outcome::default();
            let mut balance = r.opening_wealth;
            for (m, (&idx, planned)) in indices.iter().zip(&r.months).enumerate() {
                let mut budget = *planned;
                if let Some(&level) = rate_levels.get(m) {
                    budget.core += planned.local_currency_spending * (level - 1.);
                    budget.income += planned.local_currency_income * (level - 1.);
                    ensure!(
                        budget.core.is_finite() && budget.income.is_finite(),
                        "invalid revalued cash flow"
                    );
                }
                let charge = dated_tax.get(m).copied().unwrap_or(monthly_tax);
                let realized: [f64; 2] = if dated_tax.is_empty() {
                    tape[idx as usize]
                } else {
                    std::array::from_fn(|i| gross[idx as usize][i] - charge[i])
                };
                let w = policy.step(&engine, m, &budget, balance, realized.map(|x| x as f32));
                ensure!(
                    w.ending.is_finite() && w.ending >= 0. && (0.0..=1.).contains(&w.stock),
                    "invalid policy outcome"
                );
                let invested =
                    (balance + budget.income - w.essential - w.flexible - w.extra).max(0.);
                p.tax += invested * (w.stock * charge[0] + (1. - w.stock) * charge[1]);
                // Obligations inside the essential bucket are paid in this order.
                let core_paid = (w.essential - budget.tax_bill).clamp(0., budget.core);
                let gift_paid =
                    (w.essential - budget.tax_bill - budget.core).clamp(0., budget.gift);
                let flex = monthly_budget(budget.flexible, 0., w.flexible, w.extra);
                let cut =
                    (budget.core - core_paid + budget.flexible - flex.flexible_funded).max(0.);
                p.cut += cut;
                p.core_gap += budget.core - core_paid;
                p.max_monthly_cut = p.max_monthly_cut.max(cut);
                if cut > 1. {
                    p.cut_months += 1;
                    p.streak += 1;
                    p.longest = p.longest.max(p.streak);
                } else {
                    p.streak = 0;
                }
                p.gift += gift_paid;
                p.bill_gap += (budget.tax_bill - w.essential).max(0.);
                p.gift_gap += budget.gift - gift_paid;
                p.extra += flex.extra;
                balance = w.ending;
            }
            p.terminal = balance;
            history.push(p);
        }
    }
    let names = ["90/10", "80/20", "TPAW"];
    let weights = [
        0.9,
        0.8,
        engine
            .step(0, r.opening_wealth, 0., 0., r.planned_spending)
            .month_result
            .after_withdrawals_allocation_savings_portfolio
            .into(),
    ];
    Ok(
        json!({"paths":r.paths,"block_months":r.block_months,"gamma":r.gamma,"planned_spending":r.planned_spending,"seed":r.seed,
        "gift_target":r.months.iter().map(|m|m.gift).sum::<f64>(),
        "scheduled_tax":r.months.iter().map(|m|m.tax_bill).sum::<f64>(),
        "policies":(0..3).map(|i|summarize(&histories[i],names[i],weights[i],n as f64/12.)).collect::<Vec<_>>()}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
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
