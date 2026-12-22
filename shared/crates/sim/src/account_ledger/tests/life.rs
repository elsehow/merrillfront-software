//! An invented thirty-year life through the crate's own runner, for what the
//! shell's tax views do to a whole path and what a month of it costs: a
//! taxable account with gains, a US plan and an RRSP, reviews in January and
//! July, and a household that spends from its resources. Every figure is
//! invented. Run with `--ignored --nocapture`; it prints its figures and the
//! time each of three runs of [`LIVES`] lives took.

use super::*;
use crate::runner::accounts::{Allocation, Market, run};
use std::ops::ControlFlow;
use std::time::Instant;

/// The lives a timed run lives, one after another.
const LIVES: usize = 20;

/// What the life came to.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Life {
    assessed: f64,
    on_gains: f64,
    withheld: f64,
    unpaid_months: usize,
    terminal: f64,
    estate: f64,
    rule_calls: u32,
    refusals: u32,
}

fn invented_life() -> Life {
    let o = Opening {
        start: YearMonth::new(2030, 1).unwrap(),
        accounts: vec![Treatment::Taxable, Treatment::Pretax, Treatment::Pretax],
        account_names: ["taxable", "plan", "rrsp"].map(String::from).to_vec(),
        account_funds: vec![
            None,
            Some(["PLAN-STOCK".into(), "PLAN-BOND".into()]),
            Some(["RRSP-STOCK".into(), "RRSP-BOND".into()]),
        ],
        account_plans: vec![None, Some(Plan::Ira), Some(Plan::RrspOtherProvince)],
        positions: vec![
            held(0, Asset::Cash, 20_000.),
            lot(Asset::Stock, 600_000., 250_000., 230_000.),
            lot(Asset::Stock, 200_000., 180_000., 170_000.),
            lot(Asset::Bond, 150_000., 150_000., 150_000.),
            held(1, Asset::Stock, 300_000.),
            held(1, Asset::Bond, 200_000.),
            held(2, Asset::Stock, 150_000.),
            held(2, Asset::Bond, 250_000.),
        ],
        ..opening(vec![])
    };
    let mut section = section();
    section.sheltered.buy_stock_order = vec!["plan".into(), "rrsp".into()];
    section.sheltered.sell_stock_order = vec!["rrsp".into(), "plan".into()];
    section.cash_order = vec!["taxable".into(), "plan".into(), "rrsp".into()];
    let rules = Rules {
        pretax_withdrawal_tax_rate: 0.3,
        tax_realized_gains: true,
        stock_payout_yield: 0.02,
        bond_payout_yield: 0.03,
        cash_interest: 0.02,
        inflation: 0.02,
        rebalancing_rule: section,
    };
    let mut book = household(&o, &rules).unwrap();
    let months = 360;
    let (mut unpaid_months, mut estate) = (0, 0.);
    let level = |m: usize| 1. + 0.05 * (m as f64 / 10.).sin();
    run(
        &mut book,
        &mut (),
        0..months,
        |_, _, m| {
            Ok::<_, ()>(Allocation {
                level: level(m),
                target: 0.6,
                decision: (),
            })
        },
        |_, book, _, _| {
            // Spend a twentieth of the resources a year, at least the
            // essentials.
            let essential = 2_500.;
            let flexible = (book.resources() * 0.05 / 12. - essential).max(0.);
            let mut spending = quiet_spending(0., essential, flexible, 0.);
            spending.expected_income = 0.;
            (spending, essential + flexible)
        },
        |_, m| Market {
            returns: [
                0.005 + 0.04 * (m as f64 * 0.7).sin(),
                0.001 + 0.01 * (m as f64 * 1.3).cos(),
            ],
            closing_level: level(m + 1),
        },
        |_, _, receipt, asked| {
            let paid = receipt.paid.essential + receipt.paid.flexible + receipt.paid.extra;
            if receipt.paid.unfunded > 0. || paid < asked - 0.005 {
                unpaid_months += 1;
            }
            if let Some(at) = receipt.estate {
                estate = at;
            }
            Ok(ControlFlow::Continue(()))
        },
    )
    .unwrap();
    Life {
        assessed: book.assessed_tax,
        on_gains: book.realized_gain_tax,
        withheld: book.pretax_withdrawal_tax,
        unpaid_months,
        terminal: book.resources(),
        estate,
        rule_calls: book.rule.calls,
        refusals: book.rule.refusals.values().sum(),
    }
}

#[test]
#[ignore = "a thirty-year life, timed; run on its own"]
fn an_invented_thirty_year_life() {
    let mut lives = vec![];
    for _ in 0..3 {
        let started = Instant::now();
        for _ in 0..LIVES {
            lives.push(invented_life());
        }
        println!("run: {:.3} s", started.elapsed().as_secs_f64());
    }
    println!("{:#?}", lives[0]);
    assert!(lives.iter().all(|life| *life == lives[0]));
    assert!(lives[0].terminal.is_finite() && lives[0].assessed > 0.);
}
