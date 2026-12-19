//! The tax year in whole cents.
//!
//! The year's tallies are integers. The gains and the sale rows are nominal
//! cents, signed, as the proved books pay them: a US short-term and a US
//! long-term gain and a Canadian gain for each owner (the Canadian one in
//! nominal Canadian cents), and one row `[US, Canadian]` for each sale. The
//! carried losses are nominal cents, in the currency of their country. What
//! the tax engine reads in base-year ("real") cents is tallied in real cents
//! as it comes: the payouts, which are deflated month by month, the wages, the
//! benefits, the leave and the withholding.
//!
//! The price level and the exchange rate are integers over `RATE`, like every
//! rate. A nominal amount is deflated, and a real one indexed, by the one rule
//! in [`deflate`] and [`inflate`]: the amount times the level (or over it)
//! rounded to the nearest cent, ties to even, through `books::rounding::nearest`.
//! A payout is divided among the owners by the proved `books::rounding::split`.
//! An amount that does not fit is refused, never wrapped.
//!
//! Written in the plain style of [`super::postings`]: `while` loops with
//! indices, explicit matches, no closures, no iterator adapters, and a loop
//! never returns.
#![allow(
    clippy::question_mark,
    clippy::ptr_arg,
    clippy::too_many_arguments,
    clippy::implicit_saturating_sub
)]

use super::postings::{Fault, Got, RATE, convert, owe, part, worth};
use books::rounding::{nearest, split};

/// Each owner's gains, nominal cents: US short-term, US long-term, Canadian.
pub(crate) type Gains = [[i64; 3]; 2];
/// Each owner's sales, nominal cents: the US gain and the Canadian gain of each.
pub(crate) type Rows = [Vec<[i64; 2]>; 2];
/// Each owner's taxable payouts, in the fine unit `FINE` a cent: dividends,
/// interest.
pub(crate) type Payouts = [[u64; 2]; 2];

/// The fine units in a real cent. A month's payout is deflated and divided
/// among the owners in these, so the cent a division leaves to its last owner
/// is no more than `1 / FINE` of one, and a year's tally is whole cents once,
/// when the return is made, by [`whole`].
pub(crate) const FINE: u64 = 10_000;
/// Each owner's carried losses, nominal cents: US short-term, US long-term,
/// Canadian.
pub(crate) type Banks = [[u64; 3]; 2];

/// What divides a month's payouts: the units of each owner for the stock and
/// bond payouts, and the shares of the cash.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Weights {
    pub(crate) stock: [u64; 2],
    pub(crate) bond: [u64; 2],
    pub(crate) cash: [u64; 2],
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
pub(crate) fn scale_u(cents: u64, num: u64, den: u64) -> Option<u64> {
    match (cents as u128).checked_mul(num as u128) {
        Some(product) => to_u64(nearest(product, den as u128)),
        None => None,
    }
}

/// Signed `cents` times `num` over `den`, to the nearest cent, ties to even.
pub(crate) fn scaled(cents: i64, num: u64, den: u64) -> Option<i64> {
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
pub(crate) fn clamp(x: i128) -> i64 {
    if x > i64::MAX as i128 {
        i64::MAX
    } else if x < i64::MIN as i128 {
        i64::MIN
    } else {
        x as i64
    }
}

/// Nominal cents as real cents at the price `level`.
pub(crate) fn deflate(cents: i64, level: u64) -> Option<i64> {
    scaled(cents, RATE as u64, level)
}

/// Real cents as nominal cents at the price `level`.
pub(crate) fn inflate(cents: i64, level: u64) -> Option<i64> {
    scaled(cents, level, RATE as u64)
}

/// Nominal cents of another currency as real US cents: at the exchange `rate`
/// (US per other), deflated by `level`, in one rounding.
pub(crate) fn deflate_at(cents: i64, rate: u64, level: u64) -> Option<i64> {
    scaled(cents, rate, level)
}

/// Nominal unsigned cents as real cents.
pub(crate) fn deflate_u(cents: u64, level: u64) -> Option<u64> {
    scale_u(cents, RATE as u64, level)
}

/// Real unsigned cents as nominal cents.
pub(crate) fn inflate_u(cents: u64, level: u64) -> Option<u64> {
    scale_u(cents, level, RATE as u64)
}

/// The gain a sale of `proceeds` over `cost` makes, held to the tally's range.
pub(crate) fn gain_of(proceeds: u64, cost: u64) -> i64 {
    clamp(proceeds as i128 - cost as i128)
}

/// Record a sale: its two gains join the owner's tallies for `term` (0 short,
/// 1 long) and Canada, and its row is kept. A sale with no gain in either
/// country leaves no trace. A tally that would pass its range stops there.
pub(crate) fn record(
    gains: &mut Gains,
    rows: &mut Rows,
    owner: usize,
    term: usize,
    us: i64,
    ca: i64,
) {
    if us != 0 || ca != 0 {
        gains[owner][term] = clamp(gains[owner][term] as i128 + us as i128);
        gains[owner][2] = clamp(gains[owner][2] as i128 + ca as i128);
        rows[owner].push([us, ca]);
    }
}

/// Add `gain` to an owner's Canadian gain.
pub(crate) fn add_canadian(gains: &mut Gains, owner: usize, gain: i64) {
    gains[owner][2] = clamp(gains[owner][2] as i128 + gain as i128);
}

/// Forget the year's gains and rows.
pub(crate) fn clear(gains: &mut Gains, rows: &mut Rows) {
    gains[0] = [0; 3];
    gains[1] = [0; 3];
    rows[0].clear();
    rows[1].clear();
}

/// `amount` shared out by `weights`, by the proved split, the part a rounding
/// leaves going to the last owner. Nothing to share needs no weights.
pub(crate) fn divide(amount: u64, weights: [u64; 2]) -> Result<[u64; 2], Fault> {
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

/// Nominal cents as real fine units.
fn deflate_fine(cents: u64, level: u64) -> Option<u64> {
    match cents.checked_mul(FINE) {
        Some(fine) => deflate_u(fine, level),
        None => None,
    }
}

/// A tally of fine units, in whole real cents.
pub(crate) fn whole(fine: u64) -> u64 {
    match nearest(fine as u128, FINE as u128) {
        Some(q) => q as u64,
        None => 0,
    }
}

/// Tally a month's payouts of the taxable account in real fine units, divided among
/// the owners. The stock and bond payouts are deflated by the level after the
/// month's inflation, the cash interest by the level before it. The stock
/// payout is the owners' dividends, and the bond payout and the interest their
/// interest.
pub(crate) fn tally_payouts(
    payouts: &mut Payouts,
    got: &Got,
    weights: &Weights,
    after: u64,
    before: u64,
) -> Result<(), Fault> {
    let stock = got!(deflate_fine(got.stock, after));
    let bond = got!(deflate_fine(got.bond, after));
    let interest = got!(deflate_fine(got.interest, before));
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
pub(crate) fn view_payouts(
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

/// Add `usd` and `cad` of pay, real cents, to a person's total, each currency
/// to the other at the exchange rate `fx`: the total is `[US, Canadian]`.
pub(crate) fn add_pay(total: &mut [u64; 2], usd: u64, cad: u64, fx: u64) -> Result<(), Fault> {
    let as_usd = got!(part(cad, fx));
    let as_cad = got!(convert(usd, fx));
    let first = add(usd, as_usd)?;
    let second = add(cad, as_cad)?;
    total[0] = add(total[0], first)?;
    total[1] = add(total[1], second)?;
    Ok(())
}

/// `usd` and `cad` of an amount in US cents at the exchange rate `fx`.
pub(crate) fn credit(usd: u64, cad: u64, fx: u64) -> Result<u64, Fault> {
    add(usd, got!(part(cad, fx)))
}

/// A Canadian amount in US cents.
pub(crate) fn to_usd(cad: u64, fx: u64) -> Result<u64, Fault> {
    Ok(got!(part(cad, fx)))
}

/// A US amount in Canadian cents.
pub(crate) fn to_cad(usd: u64, fx: u64) -> Result<u64, Fault> {
    Ok(got!(convert(usd, fx)))
}

/// A running total of real cents, plus one more amount.
pub(crate) fn accrue(total: &mut u64, more: u64) -> Result<(), Fault> {
    *total = add(*total, more)?;
    Ok(())
}

/// The part of a year's wage earned by the end of `month`, 1 to 12.
pub(crate) fn prorate(cents: u64, month: u32) -> Option<u64> {
    scale_u(cents, month as u64, 12)
}

/// The tax a year's return makes the household owe, in real cents, by what is
/// assessed: `total` is the whole return's, `gains` the part the gains add. With
/// prepayments the whole return is settled, less the tax on the gains if the
/// sales are not taxed; without them only the gains' tax is due, if they are.
pub(crate) fn liability(total: i64, gains: i64, prepaid: bool, include_sales: bool) -> i64 {
    if prepaid {
        if include_sales {
            total
        } else {
            clamp(total as i128 - gains as i128)
        }
    } else if include_sales {
        gains
    } else {
        0
    }
}

/// What remains due after the prepayments, real cents.
pub(crate) fn due(liability: i64, prepaid: u64) -> i64 {
    clamp(liability as i128 - prepaid as i128)
}

/// Add a bill of `due` real cents, a refund if negative, to the unpaid bill in
/// nominal cents, indexed at the price `level`.
pub(crate) fn post_bill(bill: i64, due: i64, level: u64) -> Result<i64, Fault> {
    let nominal = got!(inflate(due, level));
    Ok(owe(bill, nominal as i128))
}

/// The cents of a carried loss in nominal cents of the country, after the
/// engine carried `real` real cents out: US cents are indexed at the price
/// `level`.
pub(crate) fn carry_us(real: u64, level: u64) -> Result<u64, Fault> {
    Ok(got!(inflate_u(real, level)))
}

/// A Canadian loss the engine carried out in real US cents, in nominal
/// Canadian cents.
pub(crate) fn carry_canadian(real_usd: u64, level: u64, fx: u64) -> Result<u64, Fault> {
    Ok(got!(scale_u(real_usd, level, fx)))
}

/// A carried loss in real US cents.
pub(crate) fn real_us(nominal: u64, level: u64) -> Result<u64, Fault> {
    Ok(got!(deflate_u(nominal, level)))
}

/// A Canadian loss, nominal Canadian cents, in real US cents at the exchange
/// rate `fx`.
pub(crate) fn real_canadian_in_us(nominal: u64, level: u64, fx: u64) -> Result<u64, Fault> {
    Ok(got!(scale_u(nominal, fx, level)))
}

/// A carried loss in nominal cents, spread over `years` and deflated by the
/// price `level`: real cents, in one rounding.
pub(crate) fn spread_real(cents: u64, years: u64, level: u64) -> Result<u64, Fault> {
    match years.checked_mul(level) {
        Some(den) => Ok(got!(scale_u(cents, RATE as u64, den))),
        None => Err(Fault::Range),
    }
}

/// A year's real US sale row: the US gain deflated, and the Canadian gain, in
/// nominal Canadian cents, in real US cents at the exchange rate `fx`.
pub(crate) fn real_row(row: [i64; 2], level: u64, fx: u64) -> Result<[i64; 2], Fault> {
    let us = got!(deflate(row[0], level));
    let ca = got!(deflate_at(row[1], fx, level));
    Ok([us, ca])
}

/// The share of a lot stepped up at a death, as a rate over `RATE`: the
/// basis moves from `basis` toward `value` by that share, rounded to the
/// nearest cent. Everything moves when the share is whole.
pub(crate) fn step_up(basis: u64, value: u64, share: u64) -> Option<u64> {
    if share as u128 >= RATE {
        return Some(value);
    }
    if value >= basis {
        match part(value - basis, share) {
            Some(up) => basis.checked_add(up),
            None => None,
        }
    } else {
        let down = part(basis - value, share)?;
        Some(basis - down)
    }
}

/// The Canadian cents a pool of `units` is deemed sold for at a death, at the
/// quote of the sleeve and the exchange rate `fx`.
pub(crate) fn deemed(units: u64, quote: u64, fx: u64) -> Option<u64> {
    match worth(units, quote) {
        Some(nominal) => convert(nominal, fx),
        None => None,
    }
}

/// The gain of a pool deemed sold for `value` that cost `cost`.
pub(crate) fn deemed_gain(value: u64, cost: u64) -> i64 {
    gain_of(value, cost)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEVEL: u64 = 1_250_000_000_000;

    #[test]
    fn a_level_deflates_and_indexes_to_the_nearest_cent() {
        assert_eq!(deflate(125, LEVEL), Some(100));
        assert_eq!(deflate(-125, LEVEL), Some(-100));
        assert_eq!(inflate(100, LEVEL), Some(125));
        // 1 cent at 1.25 is 0.8 of a cent; 3 cents are 2.4.
        assert_eq!(deflate(1, LEVEL), Some(1));
        assert_eq!(deflate(3, LEVEL), Some(2));
        // A tie goes to the even cent: 2.5 cents are 2.
        assert_eq!(scaled(5, RATE as u64, 2 * RATE as u64), Some(2));
        assert_eq!(scaled(-7, RATE as u64, 2 * RATE as u64), Some(-4));
        assert_eq!(deflate(i64::MAX, 1), None);
    }

    #[test]
    fn a_sale_joins_its_owners_tallies_and_a_flat_one_leaves_nothing() {
        let mut gains: Gains = [[0; 3]; 2];
        let mut rows: Rows = [Vec::new(), Vec::new()];
        record(&mut gains, &mut rows, 1, 1, 30, -5);
        record(&mut gains, &mut rows, 1, 0, 0, 0);
        record(&mut gains, &mut rows, 0, 0, -2, 7);
        assert_eq!(gains, [[-2, 0, 7], [0, 30, -5]]);
        assert_eq!(rows[1], [[30, -5]]);
        assert_eq!(rows[0], [[-2, 7]]);
        clear(&mut gains, &mut rows);
        assert_eq!(gains, [[0; 3]; 2]);
        assert!(rows[0].is_empty() && rows[1].is_empty());
        assert_eq!(gain_of(10, 25), -15);
    }

    #[test]
    fn a_payout_is_deflated_then_shared_by_the_proved_split() {
        let weights = Weights {
            stock: [1, 3],
            bond: [0, 5],
            cash: [100_000_000, 0],
        };
        let got = Got {
            stock: 250,
            bond: 125,
            interest: 125,
        };
        let mut payouts = [[0; 2]; 2];
        tally_payouts(&mut payouts, &got, &weights, LEVEL, RATE as u64).unwrap();
        // Stock 200 real, split 1:3; bond 100 real to the second; interest 125 to the first.
        let fine = |cents: u64| cents * FINE;
        assert_eq!(payouts, [[fine(50), fine(125)], [fine(150), fine(100)]]);
        assert_eq!(whole(fine(50) + 4_999), 50);
        assert_eq!(whole(fine(50) + 5_001), 51);
        assert_eq!(divide(7, [0, 0]), Err(Fault::Range));
        assert_eq!(divide(0, [0, 0]), Ok([0, 0]));
        assert_eq!(divide(10, [1, 2]), Ok([3, 7]));
    }

    #[test]
    fn pay_converts_each_currency_at_the_rate_and_a_liability_follows_the_prepayments() {
        let fx = 800_000_000_000;
        let mut pay = [0, 0];
        add_pay(&mut pay, 1000, 500, fx).unwrap();
        assert_eq!(pay, [1400, 1750]);
        assert_eq!(credit(10, 50, fx), Ok(50));
        assert_eq!(liability(900, 100, true, true), 900);
        assert_eq!(liability(900, 100, true, false), 800);
        assert_eq!(liability(900, 100, false, true), 100);
        assert_eq!(liability(900, 100, false, false), 0);
        assert_eq!(due(800, 1000), -200);
        assert_eq!(post_bill(10, -80, LEVEL), Ok(-90));
        assert_eq!(prorate(1200, 5), Some(500));
    }

    #[test]
    fn a_step_up_moves_the_basis_the_share_of_the_way_to_the_value() {
        let half = RATE as u64 / 2;
        assert_eq!(step_up(100, 300, half), Some(200));
        assert_eq!(step_up(300, 100, half), Some(200));
        assert_eq!(step_up(100, 300, RATE as u64), Some(300));
        assert_eq!(step_up(100, 300, 0), Some(100));
        // 1 cent of every 3: 100 + 0.25 * 3 rounds to 101.
        assert_eq!(step_up(100, 103, RATE as u64 / 4), Some(101));
        // Ten shares at 5 dollars are 5,000 cents; at a rate of 2 they are 2,500 Canadian.
        assert_eq!(
            deemed(1_000_000_000, 50_000_000_000, 2 * RATE as u64),
            Some(2500)
        );
    }
}
