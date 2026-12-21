//! The month's payment from cash (`ledger::pay_cash`) and one pretax
//! withdrawal (`ledger::withdraw`), on invented books. Where no account holds
//! units and none is pretax, and the spending order lists every account once,
//! the payment from cash returns and leaves what `ledger::pay` does.

#![allow(clippy::inconsistent_digit_grouping, clippy::useless_vec)]

use books::ledger::{pay, pay_cash, withdraw, Annual, Cash, Failure, Who};
use books::lots::Pick;
use books::postings::{gross_for, Account, Fault, Lots, RATE};

/// Taxable lots that hold nothing.
struct NoLots;

impl Lots for NoLots {
    fn worth(&self, _sleeve: usize, _quote: u64) -> u64 {
        0
    }
    fn sell(&mut self, _sleeve: usize, _cents: u64, _quote: u64, _full: bool) -> u64 {
        panic!("nothing to sell")
    }
    fn buy(&mut self, _sleeve: usize, _cents: u64, _quote: u64) -> Result<(), &'static str> {
        Err("no purchases")
    }
    fn sell_listed(&mut self, _sleeve: usize, _picks: &[Pick], _quote: u64) -> Option<u64> {
        None
    }
    fn buy_units(&mut self, _sleeve: usize, _units: u64, _quote: u64) -> Result<(), &'static str> {
        Err("no purchases")
    }
}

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
    /// Mostly small cents, now and then zero or near the top of the range.
    fn cents(&mut self) -> u64 {
        match self.below(10) {
            0 => 0,
            1 => u64::MAX - self.below(1_000),
            2 => i64::MAX as u64 - self.below(1_000),
            _ => self.below(5_000_00),
        }
    }
    fn signed(&mut self) -> i64 {
        match self.below(10) {
            0 => 0,
            1 => i64::MAX - self.below(1_000) as i64,
            2 => i64::MIN + self.below(1_000) as i64,
            3 => -(self.below(5_000_00) as i64),
            _ => self.below(5_000_00) as i64,
        }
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

fn same_cash(a: &Cash, b: &Cash) -> bool {
    a.bill == b.bill
        && a.overdue == b.overdue
        && a.accounts.len() == b.accounts.len()
        && a.accounts
            .iter()
            .zip(&b.accounts)
            .all(|(x, y)| x.cash == y.cash && x.units == y.units)
}

fn same_who(a: &Who, b: &Who) -> bool {
    a.tax_month == b.tax_month && a.last_closed == b.last_closed && a.cash_weights == b.cash_weights
}

fn same_annual(a: &Annual, b: &Annual) -> bool {
    a.benefits == b.benefits && a.leave == b.leave && a.withheld == b.withheld
}

/// One invented book through both payments; panics where they differ.
fn compare(
    accounts: &[u64],
    bill: i64,
    overdue: u64,
    income: i64,
    asked: [u64; 3],
    order: &[usize],
) {
    let n = accounts.len();
    let order = order.to_vec();
    let pretax = vec![false; n];
    let people = vec![None; n];
    let taxable = order[0];
    let who = Who {
        tax_month: 3,
        last_closed: Some(2),
        cash_weights: [60_000_000, 40_000_000],
    };
    let annual = Annual {
        benefits: [[1, 2, 3, 4], [5, 6, 7, 8]],
        leave: [[9, 10], [11, 12]],
        withheld: 13,
    };
    let mut cash1 = cash_of(accounts, bill, overdue);
    let mut who1 = who.clone();
    let mut annual1 = annual.clone();
    let paid = pay(
        &mut cash1,
        &mut who1,
        &mut annual1,
        &mut NoLots,
        taxable,
        7,
        income,
        asked,
        &order,
        &pretax,
        250_000_000_000,
        [100_000_000_000, 200_000_000_000],
        RATE as u64,
        &people,
        5_000_000_000,
    );
    let mut cash2 = cash_of(accounts, bill, overdue);
    let mut who2 = who.clone();
    let spent = pay_cash(
        &mut cash2, &mut who2, taxable, 7, income, asked, &order, &pretax,
    );
    let case = format!("{accounts:?} bill {bill} overdue {overdue} income {income} asked {asked:?} order {order:?}");
    match (paid, spent) {
        (Ok(p), Ok(s)) => {
            assert_eq!(
                (p.essential, p.flexible, p.extra, p.unfunded),
                (s.essential, s.flexible, s.extra, s.unfunded),
                "{case}"
            );
            assert_eq!(p.fee, 0, "{case}");
            assert!(p.withheld.iter().all(|&w| w == 0), "{case}");
        }
        (Err(Failure::Refused(f)), Err(g)) => assert_eq!(f, g, "{case}"),
        (p, s) => panic!("{case}: pay {p:?}, pay_cash {s:?}"),
    }
    assert!(same_cash(&cash1, &cash2), "{case}: {cash1:?} {cash2:?}");
    assert!(same_who(&who1, &who2), "{case}");
    assert!(same_annual(&annual1, &annual), "{case}");
}

#[test]
fn with_cash_alone_paying_from_cash_is_paying() {
    // Income covers it all; a surplus is banked in the taxable account.
    compare(
        &[100_00, 50_00],
        20_00,
        0,
        500_00,
        [100_00, 50_00, 25_00],
        &[0, 1],
    );
    // The accounts make up what income does not, in the spending order.
    compare(
        &[100_00, 50_00, 70_00],
        30_00,
        0,
        40_00,
        [60_00, 40_00, 0],
        &[2, 0, 1],
    );
    // Not enough: the bill first, then essentials; the bill's unpaid part carried.
    compare(
        &[10_00, 5_00],
        80_00,
        30_00,
        20_00,
        [50_00, 10_00, 5_00],
        &[1, 0],
    );
    // A refund (negative bill) is spendable.
    compare(&[0, 0], -40_00, 0, 0, [30_00, 20_00, 0], &[0, 1]);
    // Cash that does not add up is refused.
    compare(&[u64::MAX, 1], 0, 0, 0, [1, 0, 0], &[0, 1]);
    // A surplus that does not fit the taxable account is refused.
    compare(&[u64::MAX - 5, 0], 0, 0, 10, [0, 0, 0], &[0, 1]);
}

#[test]
fn on_invented_books_paying_from_cash_is_paying() {
    let mut d = Draws(2026_12_21);
    for _ in 0..20_000 {
        let n = 1 + d.below(4) as usize;
        let accounts: Vec<u64> = (0..n).map(|_| d.cents()).collect();
        let mut order: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            order.swap(i, d.below(i as u64 + 1) as usize);
        }
        let bill = d.signed();
        let overdue = if d.below(2) == 0 { 0 } else { d.cents() };
        let income = d.signed();
        let asked = [d.cents(), d.cents(), d.cents()];
        compare(&accounts, bill, overdue, income, asked, &order);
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
        withheld: 50,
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
        let withheld = withdraw(
            &mut cash,
            &mut annual,
            0,
            1,
            gross,
            &pretax,
            rate,
            RATE as u64,
            &people,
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
        // At the price level one the figures take the cents as they are.
        assert_eq!(annual.benefits[1][3], 100 + gross);
        assert_eq!(annual.withheld, 50 + withheld);
        assert_eq!(annual.benefits[0], [0; 4]);
        assert_eq!(annual.benefits[1][..3], [7, 0, 0]);
        assert_eq!((cash.bill, cash.overdue), (3, 1));
        // The gross the payment would ask for a net of `net` is at most this gross.
        assert!(gross_for(net, rate).unwrap() <= gross);
    }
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
            RATE as u64,
            &people,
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
        RATE as u64,
        &people,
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
        RATE as u64,
        &people,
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
        RATE as u64,
        &people,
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
        RATE as u64,
        &people,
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
        RATE as u64,
        &people,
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
        RATE as u64,
        &[None, None].to_vec(),
    );
    assert_eq!(got, Err(Failure::Unfit));
}
