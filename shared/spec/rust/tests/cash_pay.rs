//! The month's payment from cash (`ledger::pay_cash`) and one pretax
//! withdrawal (`ledger::withdraw`), on invented books.

#![allow(clippy::inconsistent_digit_grouping, clippy::useless_vec)]

use books::ledger::{pay_cash, withdraw, Annual, Cash, Failure, Who};
use books::postings::{gross_for, Account, Fault, RATE};

/// A small deterministic generator of invented amounts.
struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 11
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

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

/// One invented book through both payments; panics where they differ.
/// Pay from cash on invented books: what it paid and left unpaid, then each
/// account's cash, the bill and what is overdue; or why it refused.
fn paid(
    accounts: &[u64],
    bill: i64,
    overdue: u64,
    income: i64,
    asked: [u64; 3],
    order: &[usize],
) -> Result<([u64; 4], Vec<u64>, i64, u64), Fault> {
    let pretax = vec![false; accounts.len()];
    let mut cash = cash_of(accounts, bill, overdue);
    let mut who = Who::default();
    let spent = pay_cash(
        &mut cash,
        &mut who,
        order[0],
        7,
        income,
        asked,
        &order.to_vec(),
        &pretax,
    )?;
    assert_eq!(who.tax_month, 7);
    Ok((
        [spent.essential, spent.flexible, spent.extra, spent.unfunded],
        cash.accounts.iter().map(|a| a.cash).collect(),
        cash.bill,
        cash.overdue,
    ))
}

#[test]
fn paying_from_cash_pays_in_priority_and_carries_the_unpaid_bill() {
    type Case<'a> = (&'a [u64], i64, u64, i64, [u64; 3], &'a [usize]);
    type Paid = Result<([u64; 4], Vec<u64>, i64, u64), Fault>;
    let cases: [(Case, Paid); 6] = [
        // Income covers it all; a surplus is banked in the taxable account.
        (
            (
                &[100_00, 50_00],
                20_00,
                0,
                500_00,
                [100_00, 50_00, 25_00],
                &[0, 1],
            ),
            Ok(([100_00, 50_00, 25_00, 0], vec![405_00, 50_00], 0, 0)),
        ),
        // The accounts make up what income does not, in the spending order.
        (
            (
                &[100_00, 50_00, 70_00],
                30_00,
                0,
                40_00,
                [60_00, 40_00, 0],
                &[2, 0, 1],
            ),
            Ok(([60_00, 40_00, 0, 0], vec![80_00, 50_00, 0], 0, 0)),
        ),
        // Not enough: the bill first, then essentials; the bill's unpaid part carried.
        (
            (
                &[10_00, 5_00],
                80_00,
                30_00,
                20_00,
                [50_00, 10_00, 5_00],
                &[1, 0],
            ),
            Ok(([0, 0, 0, 45_00], vec![0, 0], 45_00, 45_00)),
        ),
        // A refund (negative bill) is spendable.
        (
            (&[0, 0], -40_00, 0, 0, [30_00, 20_00, 0], &[0, 1]),
            Ok(([30_00, 10_00, 0, 0], vec![0, 0], 0, 0)),
        ),
        // Cash that does not add up is refused.
        (
            (&[u64::MAX, 1], 0, 0, 0, [1, 0, 0], &[0, 1]),
            Err(Fault::Range),
        ),
        // A surplus that does not fit the taxable account is refused.
        (
            (&[u64::MAX - 5, 0], 0, 0, 10, [0, 0, 0], &[0, 1]),
            Err(Fault::Range),
        ),
    ];
    for ((accounts, bill, overdue, income, asked, order), expected) in cases {
        let got = paid(accounts, bill, overdue, income, asked, order);
        assert_eq!(
            got, expected,
            "{accounts:?} bill {bill} overdue {overdue} income {income}"
        );
    }
}

#[test]
fn paying_from_cash_skips_pretax_accounts_and_those_outside_the_order() {
    // Account 1 is pretax and account 2 is not in the order: neither pays.
    let mut cash = cash_of(&[10_00, 1_000_00, 1_000_00], 0, 0);
    let mut who = Who::default();
    let spent = pay_cash(
        &mut cash,
        &mut who,
        0,
        4,
        5_00,
        [100_00, 0, 0],
        &vec![1, 0],
        &vec![false, true, false],
    )
    .unwrap();
    assert_eq!((spent.essential, spent.unfunded), (15_00, 0));
    assert_eq!(
        cash.accounts.iter().map(|a| a.cash).collect::<Vec<_>>(),
        [0, 1_000_00, 1_000_00]
    );
    assert_eq!(who.tax_month, 4);
}

/// `n / d` rounded to the nearest whole, ties to even.
fn nearest(n: u128, d: u128) -> u128 {
    let (q, r) = (n / d, n % d);
    if 2 * r > d || (2 * r == d && q % 2 == 1) {
        q + 1
    } else {
        q
    }
}

fn figures() -> Annual {
    Annual {
        benefits: [[0; 4], [7, 0, 0, 100]],
        leave: [[0; 2]; 2],
        withheld: [[0; 2], [50, 0]],
    }
}

#[test]
fn a_withdrawal_moves_the_gross_less_what_is_withheld() {
    let mut d = Draws(17);
    let people = vec![None, Some(1)];
    let pretax = vec![false, true];
    for _ in 0..5_000 {
        let plan_cash = d.below(10_000_00);
        let gross = d.below(plan_cash + 1);
        let rate = d.below(RATE as u64 / 2);
        let mut cash = cash_of(&[d.below(1_000_00), plan_cash], 3, 1);
        let before = cash.clone();
        let mut annual = figures();
        let toward = d.below(2) as usize;
        let withheld = withdraw(
            &mut cash,
            &mut annual,
            0,
            1,
            gross,
            &pretax,
            rate,
            &people,
            &[None; 2],
            toward,
        )
        .unwrap()
        .unwrap();
        let net = cash.accounts[0].cash - before.accounts[0].cash;
        assert_eq!(before.accounts[1].cash - cash.accounts[1].cash, gross);
        assert_eq!(net + withheld, gross);
        assert_eq!(
            withheld as u128,
            nearest(gross as u128 * rate as u128, RATE)
        );
        // The figures take the nominal cents as they are, the withholding
        // toward the country it is withheld for.
        assert_eq!(annual.benefits[1][3], 100 + gross);
        let mut expected = figures().withheld;
        expected[1][toward] += withheld;
        assert_eq!(annual.withheld, expected);
        assert_eq!(annual.benefits[0], [0; 4]);
        assert_eq!(annual.benefits[1][..3], [7, 0, 0]);
        assert_eq!((cash.bill, cash.overdue), (3, 1));
        // The gross the payment would ask for a net of `net` is at most this gross.
        assert!(gross_for(net, rate).unwrap() <= gross);
    }
}

/// Once the plan's owner has died the survivor draws from it: the income and
/// the withholding are the survivor's.
#[test]
fn a_dead_owners_plan_is_the_survivors_income() {
    let (plans, pretax) = (vec![None, Some(1)], vec![false, true]);
    let mut cash = cash_of(&[0, 100_00], 0, 0);
    let mut annual = figures();
    let rate = RATE as u64 / 10;
    let died = [None, Some(4)];
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        50_00,
        &pretax,
        rate,
        &plans,
        &died,
        0,
    );
    assert_eq!(got, Ok(Some(5_00)));
    assert_eq!(annual.benefits[0][3], 50_00);
    assert_eq!(annual.withheld[0], [5_00, 0]);
    assert_eq!(annual.benefits[1], figures().benefits[1]);
    assert_eq!(annual.withheld[1], figures().withheld[1]);
}

#[test]
fn a_withdrawal_from_an_account_not_pretax_is_a_plain_move() {
    let mut d = Draws(29);
    // No owner is named for either account: the figures are not consulted.
    let people = vec![None, None, None];
    let pretax = vec![false, false, true];
    for _ in 0..5_000 {
        let from_cash = d.below(10_000_00);
        let gross = d.below(from_cash + 1);
        let rate = d.below(2 * RATE as u64);
        let mut cash = cash_of(&[d.below(1_000_00), from_cash, d.below(1_000_00)], 3, 1);
        let before = cash.clone();
        let mut annual = figures();
        let got = withdraw(
            &mut cash,
            &mut annual,
            0,
            1,
            gross,
            &pretax,
            rate,
            &people,
            &[None; 2],
            0,
        );
        assert_eq!(got, Ok(Some(0)));
        assert_eq!(cash.accounts[0].cash, before.accounts[0].cash + gross);
        assert_eq!(cash.accounts[1].cash, before.accounts[1].cash - gross);
        assert_eq!(cash.accounts[2].cash, before.accounts[2].cash);
        assert!(same_annual(&annual, &figures()));
        assert_eq!((cash.bill, cash.overdue), (3, 1));
    }
    // Into a taxable account that cannot take it: refused after the gross left.
    let mut cash = cash_of(&[u64::MAX, 10_00, 0], 0, 0);
    let mut annual = figures();
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        10_00,
        &pretax,
        0,
        &people,
        &[None; 2],
        0,
    );
    assert_eq!(got, Err(Failure::Refused(Fault::Range)));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (u64::MAX, 0)
    );
    assert!(same_annual(&annual, &figures()));
}

#[test]
fn a_withdrawal_is_skipped_or_refused() {
    let people = vec![None, Some(0)];
    let pretax = vec![false, true];
    // Short of cash: skipped, nothing changes.
    let mut cash = cash_of(&[5_00, 99_99], 0, 0);
    let mut annual = figures();
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        100_00,
        &pretax,
        0,
        &people,
        &[None; 2],
        0,
    );
    assert_eq!(got, Ok(None));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (5_00, 99_99)
    );
    assert!(same_annual(&annual, &figures()));
    // Not a pretax account and short of cash: skipped too.
    let got = withdraw(
        &mut cash,
        &mut annual,
        1,
        0,
        5_01,
        &pretax,
        0,
        &people,
        &[None; 2],
        0,
    );
    assert_eq!(got, Ok(None));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (5_00, 99_99)
    );
    // Withholding more than the gross: refused before anything moves.
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        10_00,
        &pretax,
        2 * RATE as u64,
        &people,
        &[None; 2],
        0,
    );
    assert_eq!(got, Err(Failure::Refused(Fault::Range)));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (5_00, 99_99)
    );
    // A net that does not fit the taxable account: refused after the gross left the plan.
    let mut cash = cash_of(&[u64::MAX, 10_00], 0, 0);
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        10_00,
        &pretax,
        0,
        &people,
        &[None; 2],
        0,
    );
    assert_eq!(got, Err(Failure::Refused(Fault::Range)));
    assert_eq!(
        (cash.accounts[0].cash, cash.accounts[1].cash),
        (u64::MAX, 0)
    );
    // No owner named for the plan: the figures refuse it.
    let mut cash = cash_of(&[0, 10_00], 0, 0);
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        10_00,
        &pretax,
        0,
        &[None, None].to_vec(),
        &[None; 2],
        0,
    );
    assert_eq!(got, Err(Failure::Unfit));
    // Withholding toward no country: the figures refuse it.
    let mut cash = cash_of(&[0, 10_00], 0, 0);
    let got = withdraw(
        &mut cash,
        &mut annual,
        0,
        1,
        10_00,
        &pretax,
        0,
        &people,
        &[None; 2],
        2,
    );
    assert_eq!(got, Err(Failure::Unfit));
}
