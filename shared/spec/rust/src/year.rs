//! The tax year in whole cents.
//!
//! The year's tallies are integers. The gains and the sale rows are nominal
//! cents, signed, as the proved books pay them: a US short-term and a US
//! long-term gain and a Canadian gain for each owner (the Canadian one in
//! nominal Canadian cents), and one row `[US, Canadian]` for each sale. The
//! carried losses are nominal cents, in the currency of their country. The
//! payouts, the wages, the benefits, the leave and the withholding are
//! tallied in nominal cents too. A tax year has one price level, the level at
//! its first month: the tax engine reads base-year ("real") cents, every
//! nominal amount of the year's return deflated once by that level, and what
//! it assesses is indexed back by it.
//!
//! The price level and the exchange rate are integers over `RATE`, like every
//! rate. A nominal amount is deflated, and a real one indexed, by the one rule
//! in [`deflate`] and [`inflate`]: the amount times the level (or over it)
//! rounded to the nearest cent, ties to even, through `books::rounding::nearest`.
//! A payout is divided among the owners by the proved `books::rounding::split`.
//! An amount that does not fit is refused, never wrapped.
//!
//! Written in the plain style of [`crate::postings`]: `while` loops with
//! indices, explicit matches, no closures, no iterator adapters, and a loop
//! never returns.
#![allow(
    clippy::question_mark,
    clippy::ptr_arg,
    clippy::too_many_arguments,
    clippy::implicit_saturating_sub
)]

use crate::postings::{convert, owe, part, worth, Fault, Got, RATE};
use crate::rounding::{nearest, split};
use taxes::returns::sales::Sale;

/// Each owner's gains, nominal cents: US short-term, US long-term, Canadian.
pub type Gains = [[i64; 3]; 2];
/// Each owner's sales of each term (0 short, 1 long), nominal cents: the US
/// gain and the Canadian gain of each.
pub type Rows = [[Vec<[i64; 2]>; 2]; 2];
/// Each owner's taxable payouts, in the fine unit `FINE` a cent: dividends,
/// interest.
pub type Payouts = [[u64; 2]; 2];

/// The fine units in a cent. A month's payout is divided among the owners in
/// these, so the cent a division leaves to its last owner is no more than
/// `1 / FINE` of one, and a year's tally is whole real cents once, when the
/// return is made, by [`deflate_u`] and [`whole`].
pub const FINE: u64 = 10_000;
/// Each owner's carried losses, nominal cents: US short-term, US long-term,
/// Canadian.
pub type Banks = [[u64; 3]; 2];

/// What divides a month's payouts: the units of each owner for the stock and
/// bond payouts, and the shares of the cash.
#[derive(Clone, Copy, Debug)]
pub struct Weights {
    pub stock: [u64; 2],
    pub bond: [u64; 2],
    pub cash: [u64; 2],
}

macro_rules! got {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return Err(Fault::Range),
        }
    };
}

fn to_u64(n: Option<u128>) -> Option<u64> {
    match n {
        Some(q) => {
            if q <= u64::MAX as u128 {
                Some(q as u64)
            } else {
                None
            }
        }
        None => None,
    }
}

/// `cents` times `num` over `den`, to the nearest cent.
fn scale_u(cents: u64, num: u64, den: u64) -> Option<u64> {
    match (cents as u128).checked_mul(num as u128) {
        Some(product) => to_u64(nearest(product, den as u128)),
        None => None,
    }
}

/// Signed `cents` times `num` over `den`, to the nearest cent, ties to even.
fn scaled(cents: i64, num: u64, den: u64) -> Option<i64> {
    let negative = cents < 0;
    let size = if negative {
        -(cents as i128)
    } else {
        cents as i128
    } as u64;
    match scale_u(size, num, den) {
        Some(q) => {
            if q > i64::MAX as u64 {
                None
            } else if negative {
                Some(-(q as i64))
            } else {
                Some(q as i64)
            }
        }
        None => None,
    }
}

/// An amount held to the range of a signed tally.
pub fn clamp(x: i128) -> i64 {
    if x > i64::MAX as i128 {
        i64::MAX
    } else if x < i64::MIN as i128 {
        i64::MIN
    } else {
        x as i64
    }
}

/// Nominal cents as real cents at the price `level`.
pub fn deflate(cents: i64, level: u64) -> Option<i64> {
    scaled(cents, RATE as u64, level)
}

/// Real cents as nominal cents at the price `level`.
fn inflate(cents: i64, level: u64) -> Option<i64> {
    scaled(cents, level, RATE as u64)
}

/// Nominal cents of another currency as real US cents: at the exchange `rate`
/// (US per other), deflated by `level`, in one rounding.
pub fn deflate_at(cents: i64, rate: u64, level: u64) -> Option<i64> {
    scaled(cents, rate, level)
}

/// Nominal unsigned cents as real cents.
pub fn deflate_u(cents: u64, level: u64) -> Option<u64> {
    scale_u(cents, RATE as u64, level)
}

/// Real unsigned cents as nominal cents.
fn inflate_u(cents: u64, level: u64) -> Option<u64> {
    scale_u(cents, level, RATE as u64)
}

/// The gain a sale of `proceeds` over `cost` makes, held to the tally's range.
pub fn gain_of(proceeds: u64, cost: u64) -> i64 {
    clamp(proceeds as i128 - cost as i128)
}

/// Record a sale: its two gains join the owner's tallies for `term` (0 short,
/// 1 long) and Canada, and its row is kept. A sale with no gain in either
/// country leaves no trace. A tally that would pass its range stops there.
/// The row is kept with the owner's rows of its term, only while they number
/// fewer than `usize::MAX`; no machine can hold that many, so every row is
/// kept.
pub fn record(gains: &mut Gains, rows: &mut Rows, owner: usize, term: usize, us: i64, ca: i64) {
    if us != 0 || ca != 0 {
        gains[owner][term] = clamp(gains[owner][term] as i128 + us as i128);
        gains[owner][2] = clamp(gains[owner][2] as i128 + ca as i128);
        if rows[owner][term].len() < usize::MAX {
            rows[owner][term].push([us, ca]);
        }
    }
}

/// Add `gain` to an owner's Canadian gain.
pub fn add_canadian(gains: &mut Gains, owner: usize, gain: i64) {
    gains[owner][2] = clamp(gains[owner][2] as i128 + gain as i128);
}

/// Forget the year's gains and rows.
pub fn clear(gains: &mut Gains, rows: &mut Rows) {
    gains[0] = [0; 3];
    gains[1] = [0; 3];
    *rows = [[Vec::new(), Vec::new()], [Vec::new(), Vec::new()]];
}

/// `amount` shared out by `weights`, by the proved split, the part a rounding
/// leaves going to the last owner. Nothing to share needs no weights.
fn divide(amount: u64, weights: [u64; 2]) -> Result<[u64; 2], Fault> {
    if amount == 0 {
        return Ok([0, 0]);
    }
    let wide = [weights[0] as u128, weights[1] as u128];
    let parts = got!(split(amount, &wide));
    if parts.len() != 2 {
        return Err(Fault::Range);
    }
    Ok([parts[0], parts[1]])
}

fn add(total: u64, more: u64) -> Result<u64, Fault> {
    match total.checked_add(more) {
        Some(s) => Ok(s),
        None => Err(Fault::Range),
    }
}

/// A tally of fine units, in whole cents.
pub fn whole(fine: u64) -> u64 {
    match nearest(fine as u128, FINE as u128) {
        Some(q) => q as u64,
        None => 0,
    }
}

/// Tally a month's payouts of the taxable account in nominal fine units,
/// divided among the owners. The stock payout is the owners' dividends, and
/// the bond payout and the interest their interest.
pub fn tally_payouts(payouts: &mut Payouts, got: &Got, weights: &Weights) -> Result<(), Fault> {
    let stock = got!(got.stock.checked_mul(FINE));
    let bond = got!(got.bond.checked_mul(FINE));
    let interest = got!(got.interest.checked_mul(FINE));
    let stock = divide(stock, weights.stock)?;
    let bond = divide(bond, weights.bond)?;
    let cash = divide(interest, weights.cash)?;
    let mut fault: Option<Fault> = None;
    let mut i = 0;
    while i < 2 {
        let dividends = add(payouts[i][0], stock[i]);
        let first = add(payouts[i][1], bond[i]);
        match (dividends, first) {
            (Ok(d), Ok(f)) => match add(f, cash[i]) {
                Ok(interest) => {
                    payouts[i] = [d, interest];
                }
                Err(e) => {
                    fault = Some(e);
                    break;
                }
            },
            _ => {
                fault = Some(Fault::Range);
                break;
            }
        }
        i += 1;
    }
    match fault {
        Some(f) => Err(f),
        None => Ok(()),
    }
}

/// A full year's payouts of the taxable account at the real cents it holds, for
/// a view, in fine units: divided among the owners.
pub fn view_payouts(
    stock: u64,
    bond: u64,
    interest: u64,
    weights: &Weights,
) -> Result<Payouts, Fault> {
    let stock = divide(got!(stock.checked_mul(FINE)), weights.stock)?;
    let bond = divide(got!(bond.checked_mul(FINE)), weights.bond)?;
    let cash = divide(got!(interest.checked_mul(FINE)), weights.cash)?;
    let mut out = [[0u64; 2]; 2];
    let mut i = 0;
    while i < 2 {
        out[i] = [stock[i], add(bond[i], cash[i])?];
        i += 1;
    }
    Ok(out)
}

/// Add `usd` and `cad` of pay, nominal cents, to a person's total, each currency
/// to the other at the exchange rate `fx`: the total is `[US, Canadian]`.
pub fn add_pay(total: &mut [u64; 2], usd: u64, cad: u64, fx: u64) -> Result<(), Fault> {
    let as_usd = got!(part(cad, fx));
    let as_cad = got!(convert(usd, fx));
    let first = add(usd, as_usd)?;
    let second = add(cad, as_cad)?;
    total[0] = add(total[0], first)?;
    total[1] = add(total[1], second)?;
    Ok(())
}

/// `usd` and `cad` of an amount in US cents at the exchange rate `fx`.
pub fn credit(usd: u64, cad: u64, fx: u64) -> Result<u64, Fault> {
    add(usd, got!(part(cad, fx)))
}

/// A Canadian amount in US cents.
pub fn to_usd(cad: u64, fx: u64) -> Result<u64, Fault> {
    Ok(got!(part(cad, fx)))
}

/// A US amount in Canadian cents.
pub fn to_cad(usd: u64, fx: u64) -> Result<u64, Fault> {
    Ok(got!(convert(usd, fx)))
}

/// A running total of cents, plus one more amount.
pub fn accrue(total: &mut u64, more: u64) -> Result<(), Fault> {
    *total = add(*total, more)?;
    Ok(())
}

/// What remains due after the prepayments, in the cents of both.
pub fn due(liability: i64, prepaid: u64) -> i64 {
    clamp(liability as i128 - prepaid as i128)
}

/// Add a bill of `due` real cents, a refund if negative, to the unpaid bill in
/// nominal cents, indexed at the price `level`.
pub fn post_bill(bill: i64, due: i64, level: u64) -> Result<i64, Fault> {
    let nominal = got!(inflate(due, level));
    Ok(owe(bill, nominal as i128))
}

/// The cents of a carried loss in nominal cents of the country, after the
/// engine carried `real` real cents out: US cents are indexed at the price
/// `level`.
pub fn carry_us(real: u64, level: u64) -> Result<u64, Fault> {
    Ok(got!(inflate_u(real, level)))
}

/// A carried loss in real US cents.
pub fn real_us(nominal: u64, level: u64) -> Result<u64, Fault> {
    Ok(got!(deflate_u(nominal, level)))
}

/// A carried loss in nominal cents, spread over `years` and deflated by the
/// price `level`: real cents, in one rounding.
pub fn spread_real(cents: u64, years: u64, level: u64) -> Result<u64, Fault> {
    match years.checked_mul(level) {
        Some(den) => Ok(got!(scale_u(cents, RATE as u64, den))),
        None => Err(Fault::Range),
    }
}

/// A year's real US sale row: the US gain deflated, and the Canadian gain, in
/// nominal Canadian cents, in real US cents at the exchange rate `fx`.
pub fn real_row(row: [i64; 2], level: u64, fx: u64) -> Result<[i64; 2], Fault> {
    let us = got!(deflate(row[0], level));
    let ca = got!(deflate_at(row[1], fx, level));
    Ok([us, ca])
}

/// Each owner's sales of the year as the tax engine's rows, in real US cents
/// (`real_row`): the short-term sales, then the long-term, each a planning
/// projection whose long-term part is its whole US gain when long.
pub fn real_sales(rows: &Rows, level: u64, fx: u64) -> Result<[Vec<Sale>; 2], Fault> {
    let mut first = Vec::new();
    real_term(&rows[0][0], false, level, fx, &mut first)?;
    real_term(&rows[0][1], true, level, fx, &mut first)?;
    let mut second = Vec::new();
    real_term(&rows[1][0], false, level, fx, &mut second)?;
    real_term(&rows[1][1], true, level, fx, &mut second)?;
    Ok([first, second])
}

/// One owner's sales of one term as the engine's rows, after `sales`.
fn real_term(
    rows: &Vec<[i64; 2]>,
    long: bool,
    level: u64,
    fx: u64,
    sales: &mut Vec<Sale>,
) -> Result<(), Fault> {
    let mut i = 0;
    while i < rows.len() {
        let [us, ca] = real_row(rows[i], level, fx)?;
        let part = if long { us as i128 } else { 0 };
        sales.push(Sale::projection(us as i128, ca as i128, part));
        i += 1;
    }
    Ok(())
}

/// The share of a lot stepped up at a death, as a rate over `RATE`: the
/// basis moves from `basis` toward `value` by that share, rounded to the
/// nearest cent. Everything moves when the share is whole.
pub fn step_up(basis: u64, value: u64, share: u64) -> Option<u64> {
    if share as u128 >= RATE {
        return Some(value);
    }
    if value >= basis {
        match part(value - basis, share) {
            Some(up) => basis.checked_add(up),
            None => None,
        }
    } else {
        match part(basis - value, share) {
            Some(down) => Some(basis - down),
            None => None,
        }
    }
}

/// The Canadian cents a pool of `units` is deemed sold for at a death, at the
/// quote of the sleeve and the exchange rate `fx`.
pub fn deemed(units: u64, quote: u64, fx: u64) -> Option<u64> {
    match worth(units, quote) {
        Some(nominal) => convert(nominal, fx),
        None => None,
    }
}

/// The gain of a pool deemed sold for `value` that cost `cost`.
pub fn deemed_gain(value: u64, cost: u64) -> i64 {
    gain_of(value, cost)
}
