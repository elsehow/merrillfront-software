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
    l.begin_month(month, [0; 3], 0.).unwrap();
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
fn a_february_opening_assesses_the_year_before_and_pays_its_balance_in_april() {
    let position = TaxPosition {
        tax: [0, 300 * 100],
        next: [0, 300 * 100],
        ..nothing()
    };
    let mut l = opened(2, position).unwrap();
    assert!(!l.ledger.state.owing.before.assessed);
    assert_eq!(l.ledger.state.owing.this.base, [0, 0]);
    let opening_cash = cash(&l);
    quiet_month(&mut l, 0);
    // February assesses it: its base becomes this year's.
    assert!(l.ledger.state.owing.before.assessed);
    assert_eq!(l.ledger.state.owing.this.base, [0, 300 * 100]);
    quiet_month(&mut l, 1);
    assert_eq!(cash(&l), opening_cash);
    quiet_month(&mut l, 2);
    assert_eq!(cash(&l), opening_cash - 300 * 100);
    assert_eq!(l.ledger.state.owing.before.settled, [true; 2]);
}

#[test]
fn a_january_opening_pays_the_last_us_instalment_toward_the_year_before() {
    // The year before's US tax was $400, on a base of $400 of which $300 was
    // paid: January's instalment, the year's last, asks the other $100, and
    // April has nothing left to ask.
    let position = TaxPosition {
        tax: [400 * 100, 0],
        paid: [300 * 100, 0],
        base: [400 * 100, 0],
        ..nothing()
    };
    let mut l = opened(1, position).unwrap();
    assert!((l.pending() - 100.).abs() < 1e-9);
    let opening_cash = cash(&l);
    quiet_month(&mut l, 0);
    assert_eq!(cash(&l), opening_cash - 100 * 100);
    assert_eq!(l.ledger.state.owing.before.demanded, [400 * 100, 0]);
    for month in 1..4 {
        quiet_month(&mut l, month);
    }
    assert_eq!(cash(&l), opening_cash - 100 * 100);
    assert_eq!(l.ledger.state.owing.before.settled, [true; 2]);
}

#[test]
fn after_april_the_year_befores_balance_is_settled_before_the_opening() {
    let position = TaxPosition {
        tax: [500 * 100, 0],
        ..nothing()
    };
    let mut l = opened(5, position).unwrap();
    assert_eq!(l.ledger.state.owing.before.settled, [true; 2]);
    assert!(l.pending().abs() < 1e-9);
    let opening_cash = cash(&l);
    quiet_month(&mut l, 0);
    assert_eq!(cash(&l), opening_cash);
}

#[test]
fn what_was_paid_toward_the_opening_year_counts_toward_its_instalments() {
    let position = TaxPosition {
        paid_this_year: [100 * 100, 200 * 100],
        canada_owing: [5 * 100, 0],
        ..nothing()
    };
    let l = opened(7, position).unwrap();
    assert_eq!(l.ledger.state.owing.this.demanded, [100 * 100, 200 * 100]);
    assert_eq!(l.ledger.state.tallies.canada_owing, [5 * 100, 0]);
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
