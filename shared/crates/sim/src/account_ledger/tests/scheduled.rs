use super::*;
use crate::runner::accounts::{Allocation, Market, RunError, Spending, run};
use std::ops::ControlFlow;

fn choose(target: f64) -> Result<Allocation<()>, &'static str> {
    Ok(Allocation {
        level: 1.,
        target,
        decision: (),
    })
}

fn spend(income: f64, essential: f64, flexible: f64, extra: f64) -> Spending {
    quiet_spending(income, essential, flexible, extra)
}

fn market(stock_return: f64) -> Market {
    Market {
        returns: [stock_return, 0.],
        closing_level: 1.,
    }
}

#[test]
fn scheduled_next_month_opens_from_the_spent_and_marked_lots() {
    let mut b = ledger(vec![
        held(0, Asset::Cash, 10.),
        lot(Asset::Stock, 40., 24., 16.),
    ]);
    let mut observed = Vec::new();
    // The January budget reads the book before the month's trades. The
    // review then sweeps $10 cash into bonds. Spending sells those bonds and
    // 16 stock shares at $1. February can spend only the $30 that the 24
    // remaining shares grew to in January.
    let months = run(
        &mut b,
        &mut observed,
        0..3,
        |rows, book, month| {
            assert_eq!(rows.len(), month);
            match month {
                0 => {
                    assert_eq!(book.balances()[0], [40., 0., 10.]);
                    assert_eq!(book.ledger.held.pair[STOCK].lot(0), (40., 24.));
                }
                1 => {
                    assert_eq!(book.resources(), 30.);
                    assert_eq!(book.balances()[0], [30., 0., 0.]);
                    assert_eq!(book.ledger.held.pair[STOCK].lot(0), (24., 14.40));
                    assert_eq!(book.ledger.held.pair[STOCK].canadian_cost(0), 9.60);
                }
                _ => panic!("the observer stopped after February"),
            }
            choose(0.8)
        },
        |_, book, month, _| {
            let spending = if month == 0 {
                assert_eq!(book.balances()[0], [40., 0., 10.]);
                assert!(book.ledger.held.pair[BOND].index.lots.is_empty());
                spend(0., 20., 4., 2.)
            } else {
                spend(0., 45., 7., 3.)
            };
            (spending, month)
        },
        |_, month| market(if month == 0 { 0.25 } else { -0.5 }),
        |rows, _, month, receipt, record| {
            assert_eq!(record, month);
            assert_eq!(receipt.estate, None);
            rows.push(receipt.paid);
            Ok(if month == 1 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            })
        },
    );
    assert_eq!(months, Ok(2));
    assert_eq!(
        observed,
        [
            Paid {
                essential: 20.,
                flexible: 4.,
                extra: 2.,
                unfunded: 0.
            },
            Paid {
                essential: 30.,
                flexible: 0.,
                extra: 0.,
                unfunded: 0.
            },
        ]
    );
    assert_eq!(b.resources(), 0.);
    assert_eq!(b.balances()[0], [0.; 3]);
    assert_eq!(b.ledger.held.pair[STOCK].units(), 0.);
    assert_eq!(b.ledger.held.pair[STOCK].canadian_cost(0), 0.);
}

#[test]
fn scheduled_unpaid_assessment_carries_forward_and_is_reported_once() {
    let mut b = resumed(ledger(vec![held(0, Asset::Cash, 6.)]), 1);
    // Start from an already assessed bill so this exercises funding only.
    b.set_pending(18.);
    let mut observed = Vec::new();
    assert_eq!(
        run(
            &mut b,
            &mut observed,
            1..4,
            |_, book, month| {
                assert_eq!(book.pending(), [18., 12., 5.][month - 1]);
                assert_eq!(book.resources(), 0.);
                choose(0.)
            },
            |_, _, month, _| (spend([0., 7., 11.][month - 1], 4., 0., 0.), ()),
            |_, _| market(0.),
            |rows, _, _, receipt, _| {
                rows.push((
                    receipt.paid.essential,
                    receipt.paid.unfunded,
                    receipt.estate,
                ));
                Ok(ControlFlow::Continue(()))
            },
        ),
        Ok(3)
    );
    assert_eq!(
        observed,
        [(0., 12., None), (0., 0., None), (4., 0., Some(2.))]
    );
    assert_eq!(b.resources(), 2.);
    assert_eq!(b.pending(), 0.);
    assert_eq!(b.overdue(), 0.);
    assert_eq!(b.balances()[0], [0., 0., 2.]);
}

#[test]
fn a_scheduled_fault_of_the_rule_ends_the_path_before_the_month_is_paid() {
    let mut b = household(
        &opening(vec![
            held(0, Asset::Cash, 100_000.),
            lot(Asset::Stock, 100., 80., 60.),
        ]),
        &rules(),
    )
    .unwrap();
    b.price[BOND] = 0.0000005;
    // The budget and the market are drawn before the month's trades, once.
    let mut drawn = Vec::new();
    let months = run(
        &mut b,
        &mut drawn,
        0..1,
        |_, _, month| {
            assert_eq!(month, 0);
            choose(0.)
        },
        |drawn, _, month, _| -> (Spending, ()) {
            drawn.push(("budget", month));
            (spend(0., 0., 0., 0.), ())
        },
        |drawn, month| {
            drawn.push(("market", month));
            market(0.)
        },
        |drawn, _, month, _, _| {
            drawn.push(("observer", month));
            Ok(ControlFlow::Continue(()))
        },
    );
    // The rule would buy more bond units than the books count: a fault, which
    // names the month and ends the path; nothing trades and no month is
    // observed.
    let Err(RunError::Accounting(fault)) = months else {
        panic!("{months:?}")
    };
    assert!(
        fault.starts_with("the rebalancing rule failed in "),
        "{fault}"
    );
    assert_eq!(drawn, [("budget", 0), ("market", 0)]);
    assert_eq!(b.rule_month.refusal, None);
    assert_eq!(b.ledger.held.pair[STOCK].index.lots.len(), 1);
    assert!(b.ledger.held.pair[BOND].index.lots.is_empty());
    assert_eq!(b.gains()[0], [0.; 3]);
}

#[test]
fn scheduled_observer_refusal_keeps_the_closed_year_without_starting_january() {
    let mut b = resumed(ledger(vec![held(0, Asset::Cash, 10.)]), 11);
    let result = run(
        &mut b,
        &mut (),
        11..13,
        |_, _, month| {
            assert_eq!(month, 11);
            choose(0.)
        },
        |_, _, _, _| (spend(0., 4., 0., 0.), ()),
        |_, _| market(0.),
        |_, _, _, receipt, _| {
            assert_eq!(receipt.paid.essential, 4.);
            assert_eq!(receipt.estate, Some(0.));
            Err("observer refusal")
        },
    );
    assert_eq!(result, Err(RunError::Policy("observer refusal")));
    assert_eq!(b.ledger.state.who.tax_month, 12);
    assert_eq!(b.resources(), 6.);
    assert_eq!(b.balances()[0], [0., 0., 6.]);
}

#[test]
fn scheduled_budget_updates_the_state_before_market_sampling() {
    let mut b = resumed(ledger(vec![held(0, Asset::Cash, 10.)]), 3);
    let mut calls = Vec::new();
    assert_eq!(
        run(
            &mut b,
            &mut calls,
            3..5,
            |calls, _, month| {
                assert_eq!(month, 3);
                assert!(calls.is_empty());
                calls.push("allocation");
                Ok::<_, &'static str>(Allocation {
                    target: 0.,
                    level: 1.,
                    decision: Box::new(4.),
                })
            },
            |calls, _, month, payment| {
                assert_eq!(month, 3);
                assert_eq!(calls, &["allocation"]);
                calls.push("budget");
                (spend(0., **payment, 0., 0.), String::from("essential"))
            },
            |calls, month| {
                assert_eq!(month, 3);
                assert_eq!(calls, &["allocation", "budget"]);
                calls.push("market");
                market(0.)
            },
            |calls, _, month, receipt, record| {
                assert_eq!(month, 3);
                assert_eq!(record, "essential");
                assert_eq!(receipt.paid.essential, 4.);
                assert_eq!(receipt.estate, None);
                calls.push("observer");
                Ok(ControlFlow::Break(()))
            },
        ),
        Ok(1)
    );
    assert_eq!(calls, ["allocation", "budget", "market", "observer"]);
}
