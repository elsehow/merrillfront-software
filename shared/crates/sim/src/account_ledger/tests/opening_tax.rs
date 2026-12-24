//! The tax position the opening states: the year before, closed, falls due
//! in the run as it would have if the run had closed it, and what was paid
//! toward either year counts. Every figure is invented; nothing grows,
//! inflates, pays out or is spent, so only the tax moves the cash.

use super::*;

/// No tax in either year, nothing paid.
fn nothing() -> TaxPosition {
    TaxPosition {
        tax: [0; 2],
        withheld: [0; 2],
        paid: [0; 2],
        next: [0; 2],
        base: [0; 2],
        paid_this_year: [0; 2],
        canada_owing: [0; 2],
    }
}

/// A household of $8,000 cash opening in `month` of 2030 with `position`.
fn opened(month: u32, position: TaxPosition) -> Result<Ledger, String> {
    let o = Opening {
        start: YearMonth::new(2030, month).unwrap(),
        tax_position: position,
        ..opening(vec![held(0, Asset::Cash, 8_000.)])
    };
    household(&o, &rules())
}

/// A quiet month: its dues fall and are paid from the cash.
fn quiet_month(l: &mut Ledger, month: usize) {
    l.at(month).begin_month([0; 3], 0.).unwrap();
    l.pay(month, 0., 0., 0., 0.).unwrap();
    l.grow([0.; 2]);
}

fn cash(l: &Ledger) -> i64 {
    l.ledger.state.cash.accounts[0].cash as i64
}

#[test]
fn an_april_opening_pays_one_countrys_balance_and_receives_the_others_refund() {
    // The US's tax was $3,000, $1,000 of it withheld and $500 paid in
    // instalments: $1,500 is left to pay. Canada's was $500, $900 of it
    // withheld: $400 comes back.
    let position = TaxPosition {
        tax: [3_000 * 100, 500 * 100],
        withheld: [1_000 * 100, 900 * 100],
        paid: [500 * 100, 0],
        next: [1_900 * 100, 800 * 100],
        ..nothing()
    };
    let mut l = opened(4, position).unwrap();
    let before = l.ledger.state.owing.before;
    assert!(before.assessed && before.settled == [false; 2]);
    assert_eq!(l.ledger.state.owing.this.base, [1_900 * 100, 800 * 100]);
    // The balances are pending from the opening.
    assert!((l.pending() - 1_100.).abs() < 1e-9);
    let opening_cash = cash(&l);
    quiet_month(&mut l, 0);
    assert_eq!(cash(&l), opening_cash - 1_100 * 100);
    assert_eq!(l.ledger.state.owing.before.settled, [true; 2]);
    assert!(l.pending().abs() < 1e-9);
    // The year's base asks an instalment of the US in April, but the year has
    // no tax so far, so the household's estimate holds it to nothing.
    assert_eq!(l.ledger.state.owing.this.demanded, [0, 0]);
}

#[test]
fn the_opening_refuses_a_position_the_ledger_cannot_hold() {
    let refused = |month: u32, position: TaxPosition| opened(month, position).is_err();
    assert!(!refused(1, nothing()));
    // A tax no close can make: the least `i64`.
    assert!(refused(
        6,
        TaxPosition {
            tax: [i64::MIN, 0],
            ..nothing()
        }
    ));
    assert!(!refused(
        6,
        TaxPosition {
            tax: [i64::MIN + 1, 0],
            ..nothing()
        }
    ));
    // The year before's tax less its withholding does not fit.
    assert!(refused(
        6,
        TaxPosition {
            tax: [i64::MIN + 1, 0],
            withheld: [2, 0],
            ..nothing()
        }
    ));
    // Nor does it less what was paid toward it.
    assert!(refused(
        6,
        TaxPosition {
            tax: [0, i64::MIN + 1],
            paid: [0, 2],
            ..nothing()
        }
    ));
    // A base that does not fit as a close would make it.
    assert!(refused(
        6,
        TaxPosition {
            next: [0, u64::MAX],
            ..nothing()
        }
    ));
    // Nothing can have been paid toward a year that has not begun.
    let paid = TaxPosition {
        paid_this_year: [1, 0],
        ..nothing()
    };
    assert!(refused(1, paid));
    assert!(!refused(2, paid));
}
