//! What one pretax withdrawal (`ledger::withdraw`) skips or refuses, on
//! invented books.

#![allow(clippy::inconsistent_digit_grouping, clippy::useless_vec)]

use books::ledger::{withdraw, Annual, Cash, Failure};
use books::postings::{Account, Fault, RATE};

fn cash_of(accounts: &[u64], bill: i64, overdue: u64) -> Cash {
    Cash {
        accounts: accounts
            .iter()
            .map(|&cash| Account {
                cash,
                units: [0, 0],
            })
            .collect(),
        bill,
        overdue,
    }
}

fn same_annual(a: &Annual, b: &Annual) -> bool {
    a.benefits == b.benefits && a.leave == b.leave && a.withheld == b.withheld
}

fn figures() -> Annual {
    Annual {
        benefits: [[0; 4], [7, 0, 0, 100]],
        leave: [[0; 2]; 2],
        withheld: [[0; 2], [50, 0]],
    }
}

/// A withdrawal into the first of `accounts` from the second, no one dead.
fn take(
    cash: &mut Cash,
    annual: &mut Annual,
    [taxable, plan]: [usize; 2],
    gross: u64,
    pretax: &Vec<bool>,
    rate: u64,
    plans: &Vec<Option<usize>>,
    toward: usize,
) -> Result<Option<u64>, Failure> {
    withdraw(
        cash, annual, taxable, plan, gross, pretax, rate, plans, &[None; 2], toward,
    )
}

#[test]
fn a_withdrawal_is_skipped_or_refused() {
    let people = vec![None, Some(0)];
    let pretax = vec![false, true];
    // Short of cash: skipped, nothing changes.
    let mut cash = cash_of(&[5_00, 99_99], 0, 0);
    let mut annual = figures();
    let got = take(
        &mut cash,
        &mut annual,
        [0, 1],
        100_00,
        &pretax,
        0,
        &people,
        0,
    );
    assert_eq!(got, Ok(None));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (5_00, 99_99)
    );
    assert!(same_annual(&annual, &figures()));
    // Not a pretax account and short of cash: skipped too.
    let got = take(&mut cash, &mut annual, [1, 0], 5_01, &pretax, 0, &people, 0);
    assert_eq!(got, Ok(None));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (5_00, 99_99)
    );
    // Withholding more than the gross: refused before anything moves.
    let got = take(
        &mut cash,
        &mut annual,
        [0, 1],
        10_00,
        &pretax,
        2 * RATE as u64,
        &people,
        0,
    );
    assert_eq!(got, Err(Failure::Refused(Fault::Range)));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (5_00, 99_99)
    );
    // A net that does not fit the taxable account: refused after the gross left the plan.
    let mut cash = cash_of(&[u64::MAX, 10_00], 0, 0);
    let got = take(
        &mut cash,
        &mut annual,
        [0, 1],
        10_00,
        &pretax,
        0,
        &people,
        0,
    );
    assert_eq!(got, Err(Failure::Refused(Fault::Range)));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (u64::MAX, 0)
    );
    // No owner named for the plan: the figures refuse it.
    let mut cash = cash_of(&[0, 10_00], 0, 0);
    let got = take(
        &mut cash,
        &mut annual,
        [0, 1],
        10_00,
        &pretax,
        0,
        &[None, None].to_vec(),
        0,
    );
    assert_eq!(got, Err(Failure::Unfit));
    // Withholding toward no country: the figures refuse it.
    let mut cash = cash_of(&[0, 10_00], 0, 0);
    let got = take(
        &mut cash,
        &mut annual,
        [0, 1],
        10_00,
        &pretax,
        0,
        &people,
        2,
    );
    assert_eq!(got, Err(Failure::Unfit));
}
