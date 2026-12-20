//! The integer state of a simulated household's account ledger, and the
//! phases that change it.
//!
//! The state is grouped so that a phase takes only the groups it changes: the
//! cash a phase moves, the year's tallies it records into, the owner's month.
//! A phase is one function over those groups. The shell converts every float
//! to the integers the function reads, and reports what it gives back.
//!
//! Written in the plain style of [`crate::postings`]: no closures and no
//! iterator adapters; a fault leaves a function by `?`, never from a loop.
#![allow(clippy::too_many_arguments)]

use crate::postings::{
    fee, grow as pay_out, index_bill, owe, review_plan, trade, Account, Fault, Lots, Rates, BOND,
    STOCK,
};
use crate::year::{
    accrue, add_pay, credit, tally_payouts, to_usd, Banks, Gains, Payouts, Rows, Weights,
};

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

/// The owners' gross pay this tax year, when the ledger records it month by
/// month.
#[derive(Clone, Debug, Default)]
pub struct Pay {
    /// Whether the ledger records pay: the one source of truth for it.
    pub on: bool,
    /// Each owner's pay, real cents: US, Canadian.
    pub total: [[u64; 2]; 2],
}

/// The year's income figures, when the ledger reconciles all income.
#[derive(Clone, Debug, Default)]
pub struct Annual {
    /// Whether the ledger records income: the one source of truth for it.
    pub on: bool,
    /// Each owner's benefits this tax year, real US cents: CPP, OAS, Social
    /// Security, governmental plan.
    pub benefits: [[u64; 4]; 2],
    /// Each owner's parental EI and qualifying top-up, real US cents.
    pub leave: [[u64; 2]; 2],
    /// The year's withholding, real US cents.
    pub withheld: u64,
}

/// What one owner's income facts come to in cents, each in its own currency.
#[derive(Clone, Copy, Debug, Default)]
pub struct Facts {
    pub withheld_usd: u64,
    pub withheld_cad: u64,
    pub parental_ei_cad: u64,
    pub top_up_cad: u64,
    pub cpp_cad: u64,
    pub oas_cad: u64,
    pub social_security_usd: u64,
    pub governmental_usd: u64,
}

/// Everything the ledger keeps as integers.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub cash: Cash,
    pub tallies: Tallies,
    pub who: Who,
    pub pay: Pay,
    pub annual: Annual,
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
    let got = pay_out(&mut cash.accounts, taxable, units, quote, rates)?;
    cash.bill = index_bill(cash.bill, cash.overdue, rates.inflation)?;
    tally_payouts(&mut tallies.payouts, &got, weights, after, before)
}

/// A month's gross pay into the owners' totals: each owner's `[US, Canadian]`
/// cents, each currency added to the other at the exchange rate `fx`, the
/// first owner's before the second's.
pub fn record_pay(pay: &mut Pay, cents: [[u64; 2]; 2], fx: u64) -> Result<(), Fault> {
    add_pay(&mut pay.total[0], cents[0][0], cents[0][1], fx)?;
    add_pay(&mut pay.total[1], cents[1][0], cents[1][1], fx)
}

/// One owner's month of income facts into the year's figures, in this order:
/// the withholding (gives what it comes to in US cents), the leave, then
/// the benefits, both Canadian ones converted before any is added.
fn record_facts(annual: &mut Annual, who: usize, facts: Facts, fx: u64) -> Result<u64, Fault> {
    let withheld = credit(facts.withheld_usd, facts.withheld_cad, fx)?;
    accrue(&mut annual.withheld, withheld)?;
    let parental = to_usd(facts.parental_ei_cad, fx)?;
    accrue(&mut annual.leave[who][0], parental)?;
    let top_up = to_usd(facts.top_up_cad, fx)?;
    accrue(&mut annual.leave[who][1], top_up)?;
    let cpp = to_usd(facts.cpp_cad, fx)?;
    let oas = to_usd(facts.oas_cad, fx)?;
    accrue(&mut annual.benefits[who][0], cpp)?;
    accrue(&mut annual.benefits[who][1], oas)?;
    accrue(&mut annual.benefits[who][2], facts.social_security_usd)?;
    accrue(&mut annual.benefits[who][3], facts.governmental_usd)?;
    Ok(withheld)
}

/// A month's income facts into the year's figures, the first owner's before
/// the second's, at the exchange rate `fx`. Gives what each owner's
/// withholding comes to in US cents.
pub fn record_income(annual: &mut Annual, facts: [Facts; 2], fx: u64) -> Result<[u64; 2], Fault> {
    let first = record_facts(annual, 0, facts[0], fx)?;
    let second = record_facts(annual, 1, facts[1], fx)?;
    Ok([first, second])
}

/// A month's review of the allocation, in this order: the month of the open
/// tax balances is `month`; the review's plan, from the accounts and what the
/// taxable lots would pay at `quote` (`shift` cents of exchange toward stocks,
/// the cash above `floor` swept into bonds, filled in `buy_order` or
/// `sell_order`); the plan's trades; and the trading fee at `fee_rate` on what
/// the lots traded, added to the bill. Gives the fee in cents. An earlier
/// step's changes stay when a later one gives out.
pub fn review<L: Lots>(
    cash: &mut Cash,
    who: &mut Who,
    lots: &mut L,
    taxable: usize,
    month: usize,
    quote: [u64; 2],
    floor: u64,
    shift: i64,
    buy_order: &Vec<usize>,
    sell_order: &Vec<usize>,
    fee_rate: u64,
) -> Result<u64, Fault> {
    who.tax_month = month;
    let worth = [
        lots.worth(STOCK, quote[STOCK]),
        lots.worth(BOND, quote[BOND]),
    ];
    let plan = review_plan(
        &cash.accounts,
        taxable,
        worth,
        quote,
        floor,
        shift,
        buy_order,
        sell_order,
    )?;
    let traded = trade(&mut cash.accounts, taxable, lots, quote, &plan)?;
    let cost = fee(traded, fee_rate)?;
    cash.bill = owe(cash.bill, cost as i128);
    Ok(cost)
}
