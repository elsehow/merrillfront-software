//! The integer state of a simulated household's account ledger, and the
//! phases that change it.
//!
//! The state is grouped so that a phase takes only the groups it changes: the
//! cash a phase moves, the year's tallies it records into, the owner's month.
//! A phase is one function over those groups. The shell converts every float
//! to the integers the function reads, and reports what it gives back.
//!
//! Written in the plain style of [`crate::postings`]: explicit matches, no
//! closures and no iterator adapters.
#![allow(clippy::too_many_arguments)]

use crate::postings::{grow as pay_out, index_bill, Account, Fault, Rates};
use crate::year::{tally_payouts, Banks, Gains, Payouts, Rows, Weights};

/// The ledger's money: each account's cash and sheltered units, and the
/// assessed tax and costs not yet paid.
#[derive(Clone, Debug, Default)]
pub struct Cash {
    /// Each account's cash in nominal cents and, if sheltered, its stock and
    /// bond share units.
    pub accounts: Vec<Account>,
    /// Assessed tax and trading costs not yet paid, in nominal cents; a
    /// refund is negative.
    pub bill: i64,
    /// The already reported portion of `bill`, which no inflation indexes.
    pub overdue: u64,
}

/// This tax year's tallies and the losses carried into it.
#[derive(Clone, Debug, Default)]
pub struct Tallies {
    /// Realized gains in nominal cents.
    pub gains: Gains,
    /// Realized sales in nominal cents, one row for each.
    pub rows: Rows,
    /// Taxable payouts in real fine units.
    pub payouts: Payouts,
    /// Carried losses, nominal cents of their country.
    pub banks: Banks,
}

/// Where the ledger stands in the owners' tax year.
#[derive(Clone, Debug, Default)]
pub struct Who {
    /// Month of the open tax balances. A close starts a new period.
    pub tax_month: usize,
}

/// Everything the ledger keeps as integers.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub cash: Cash,
    pub tallies: Tallies,
    pub who: Who,
}

/// One month's growth: interest and payouts into the accounts, the bill
/// indexed, and the taxable account's payouts tallied for the year, deflated
/// at the level `after` the month's inflation (the cash interest at the level
/// `before`). `units` is what the taxable lots hold of each sleeve, `quote`
/// the price of a share before the month's return, and `weights` what divides
/// the payouts among the owners. The steps run in this order, and an earlier
/// step's changes stay when a later one gives out.
pub fn grow(
    cash: &mut Cash,
    tallies: &mut Tallies,
    taxable: usize,
    units: [u64; 2],
    quote: [u64; 2],
    rates: &Rates,
    weights: &Weights,
    before: u64,
    after: u64,
) -> Result<(), Fault> {
    let got = match pay_out(&mut cash.accounts, taxable, units, quote, rates) {
        Ok(g) => g,
        Err(f) => return Err(f),
    };
    match index_bill(cash.bill, cash.overdue, rates.inflation) {
        Ok(b) => {
            cash.bill = b;
        }
        Err(f) => return Err(f),
    }
    tally_payouts(&mut tallies.payouts, &got, weights, after, before)
}
