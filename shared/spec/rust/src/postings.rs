//! The accounts' postings in whole cents and share units.
//!
//! Cash is nominal cents. A sheltered account's stocks and bonds are share
//! units, hundred-millionths of a share. The taxable account's are its lots,
//! reached through [`Lots`]. A quote is the price of one share in
//! hundred-millionths of a cent, so `units * quote / PER_CENT` is cents. Every
//! rate, and the exchange rate, is an integer over `RATE`. Every product and
//! quotient rounds to the nearest whole, ties to even, through
//! `books::rounding::nearest`; the share units sold to raise a number of cents
//! round up, so the need is met. An amount that does not fit is refused, never
//! wrapped.
//!
//! Written in the plain style of the proved crate: `while` loops with
//! indices, explicit matches, no closures and no iterator adapters. Aeneas
//! refuses an early `return` in some loops (more than one such loop in a
//! function, a loop inside a branch that more code follows, a loop nested in
//! another), so a loop never returns: it records its fault, breaks, and the
//! function tests the fault after the loop, one loop level at a time.
#![allow(
    clippy::question_mark,
    clippy::ptr_arg,
    clippy::too_many_arguments,
    clippy::implicit_saturating_sub
)]

use crate::lots::Pick;
use crate::rounding::nearest;

pub const STOCK: usize = 0;
pub const BOND: usize = 1;
pub const CASH: usize = 2;

/// Rates and the exchange rate are integers over this.
pub const RATE: u128 = 1_000_000_000_000;
/// Hundred-millionths of a share times hundred-millionths of a cent a share,
/// per cent.
const PER_CENT: u128 = 10_000_000_000_000_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// An amount outside what the books hold.
    Range,
    /// A purchase whose share units are zero or do not fit.
    Quantity,
    /// The lots refused a purchase.
    Lots(&'static str),
}

/// One account's cash, in nominal cents, and its sheltered stock and bond
/// units. The taxable account's units are in its lots and stay zero here.
#[derive(Clone, Copy, Debug, Default)]
pub struct Account {
    pub cash: u64,
    pub units: [u64; 2],
}

/// The taxable account's lots, one book for each of the stock and bond sleeves.
pub trait Lots {
    /// The cents a sale of the whole sleeve at `quote` pays: `worth` of all the
    /// units it holds, rounded once.
    fn worth(&self, sleeve: usize, quote: u64) -> u64;
    /// Sell about `cents` of a sleeve at `quote`, or all of it when `full`,
    /// and give the cash of the trade: `worth` of the units sold.
    fn sell(&mut self, sleeve: usize, cents: u64, quote: u64, full: bool) -> u64;
    fn buy(&mut self, sleeve: usize, cents: u64, quote: u64) -> Result<(), &'static str>;
    /// Sell the listed lots of a sleeve at `quote`, each a sale of its own, and
    /// give the cash of the trades: each lot's `worth` of the units it gave,
    /// added up. `None` if the list was not met as given; the sales made stay.
    fn sell_listed(&mut self, sleeve: usize, picks: &[Pick], quote: u64) -> Option<u64>;
    /// Buy `units` of a sleeve at `quote`, for the cents they are `worth`.
    fn buy_units(&mut self, sleeve: usize, units: u64, quote: u64) -> Result<(), &'static str>;
}

/// The rates one month's growth reads, over `RATE`: one plus the month's
/// inflation, the month's interest on cash, and each sleeve's monthly payout.
#[derive(Clone, Copy, Debug)]
pub struct Rates {
    pub inflation: u64,
    pub interest: u64,
    pub payout: [u64; 2],
}

/// What a payment decided, in cents. A positive `need` is cash the accounts
/// must supply; a negative one is a surplus to bank.
#[derive(Clone, Copy, Debug)]
pub struct Payments {
    pub essential: u64,
    pub flexible: u64,
    pub extra: u64,
    pub need: i128,
}

fn to_u64(n: u128) -> Option<u64> {
    if n <= u64::MAX as u128 {
        Some(n as u64)
    } else {
        None
    }
}

fn ratio(n: u128, d: u128) -> Option<u64> {
    match nearest(n, d) {
        Some(q) => to_u64(q),
        None => None,
    }
}

fn ratio_up(n: u128, d: u128) -> Option<u64> {
    if d == 0 {
        return None;
    }
    let q = n / d;
    if n % d == 0 {
        to_u64(q)
    } else {
        match q.checked_add(1) {
            Some(up) => to_u64(up),
            None => None,
        }
    }
}

/// What orders a taxable lot for sale: its US cost of one share, in the units
/// of a quote; the book day it was acquired; and its place in the order the
/// lots entered the books (distinct for every lot).
#[derive(Clone, Copy, Debug)]
pub struct LotKey {
    pub cost: u64,
    pub day: u64,
    pub entered: u64,
}

/// Whether the lot `a` is sold before the lot `b`: the one whose US cost of a
/// share is higher; at an equal cost the one acquired later; then the one that
/// entered the books later.
pub fn sells_before(a: LotKey, b: LotKey) -> bool {
    if a.cost != b.cost {
        a.cost > b.cost
    } else if a.day != b.day {
        a.day > b.day
    } else {
        a.entered > b.entered
    }
}

/// The US cost of one share of a lot of `units` that cost `cents`, in the
/// units of a quote, rounded to the nearest whole.
pub fn cost_of_a_share(cents: u64, units: u64) -> Option<u64> {
    ratio(cents as u128 * PER_CENT, units as u128)
}

/// The cents `units` are worth at `quote`.
pub fn worth(units: u64, quote: u64) -> Option<u64> {
    ratio(units as u128 * quote as u128, PER_CENT)
}

/// The share units that raise `cents` at `quote`, rounded up.
pub fn units_to_raise(cents: u64, quote: u64) -> Option<u64> {
    ratio_up(cents as u128 * PER_CENT, quote as u128)
}

/// The share units `cents` buy at `quote`.
pub fn units_for(cents: u64, quote: u64) -> Option<u64> {
    ratio(cents as u128 * PER_CENT, quote as u128)
}

/// `amount` times a rate.
pub(crate) fn part(amount: u64, rate: u64) -> Option<u64> {
    ratio(amount as u128 * rate as u128, RATE)
}

/// `cents` in the currency whose exchange rate is `rate`: cents divided by it.
pub fn convert(cents: u64, rate: u64) -> Option<u64> {
    ratio(cents as u128 * RATE, rate as u128)
}

/// What a gross withdrawal leaves after the withholding at `rate`.
fn net_of(gross: u64, rate: u64) -> Option<u64> {
    match part(gross, rate) {
        Some(withheld) => gross.checked_sub(withheld),
        None => None,
    }
}

/// The smallest gross withdrawal whose net meets `need`, withheld at `rate`.
pub fn gross_for(need: u64, rate: u64) -> Option<u64> {
    if rate as u128 >= RATE {
        return None;
    }
    let Some(first) = ratio_up(need as u128 * RATE, RATE - rate as u128) else {
        return None;
    };
    let mut gross = first;
    let mut failed = false;
    let mut lowering = true;
    while lowering && gross > 0 {
        match net_of(gross - 1, rate) {
            Some(lower) => {
                if lower >= need {
                    gross -= 1;
                } else {
                    lowering = false;
                }
            }
            None => {
                failed = true;
                break;
            }
        }
    }
    if failed {
        return None;
    }
    let mut raising = true;
    while raising {
        match net_of(gross, rate) {
            Some(net) => {
                if net >= need {
                    raising = false;
                } else {
                    match gross.checked_add(1) {
                        Some(g) => gross = g,
                        None => {
                            failed = true;
                            break;
                        }
                    }
                }
            }
            None => {
                failed = true;
                break;
            }
        }
    }
    if failed {
        return None;
    }
    Some(gross)
}

macro_rules! got {
    ($e:expr) => {
        match $e {
            Some(v) => v,
            None => return Err(Fault::Range),
        }
    };
}

/// Inside a loop: the value of an `Option`, or record the fault and break.
macro_rules! want {
    ($e:expr, $fault:ident) => {
        match $e {
            Some(v) => v,
            None => {
                $fault = Some(Fault::Range);
                break;
            }
        }
    };
}

/// Inside a loop: the value of a `Result`, or record its fault and break.
macro_rules! step {
    ($e:expr, $fault:ident) => {
        match $e {
            Ok(v) => v,
            Err(f) => {
                $fault = Some(f);
                break;
            }
        }
    };
}

/// After a loop: give back the fault it recorded.
macro_rules! settle {
    ($fault:ident) => {
        if let Some(f) = $fault {
            return Err(f);
        }
    };
}

/// `bill` owing `cents` more, which may be negative; held to the range.
pub fn owe(bill: i64, cents: i128) -> i64 {
    let owed = bill as i128 + cents;
    if owed > i64::MAX as i128 {
        i64::MAX
    } else if owed < i64::MIN as i128 {
        i64::MIN
    } else {
        owed as i64
    }
}

fn sum(a: u64, b: u64) -> Result<u64, Fault> {
    match a.checked_add(b) {
        Some(s) => Ok(s),
        None => Err(Fault::Range),
    }
}

fn narrow(x: i128) -> Result<i64, Fault> {
    if x >= i64::MIN as i128 && x <= i64::MAX as i128 {
        Ok(x as i64)
    } else {
        Err(Fault::Range)
    }
}

/// What the sleeve of an account would pay if sold whole. `lots` is what the
/// taxable account's lots would pay, by sleeve.
fn value_of(
    accounts: &Vec<Account>,
    taxable: usize,
    lots: [u64; 2],
    quote: [u64; 2],
    a: usize,
    sleeve: usize,
) -> Option<u64> {
    if a == taxable {
        Some(lots[sleeve])
    } else {
        worth(accounts[a].units[sleeve], quote[sleeve])
    }
}
/// Sell about `cents` of one sleeve and give the cents it paid, at least
/// `cents` unless the sleeve ran out. All of it goes when `cents` reach its
/// value.
fn sell_sleeve<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: &mut L,
    a: usize,
    sleeve: usize,
    cents: u64,
    quote: u64,
) -> Result<u64, Fault> {
    let units = accounts[a].units[sleeve];
    if a == taxable {
        // One trade: it pays `worth` of the units sold, rounded once, and the
        // units that raise `cents` round up, so it pays at least `cents`
        // unless the sleeve ran out. No second sale is needed.
        let value = lots.worth(sleeve, quote);
        return Ok(lots.sell(sleeve, cents, quote, cents >= value));
    }
    let value = got!(worth(units, quote));
    let sold = got!(units_sold(units, value, cents, quote));
    accounts[a].units[sleeve] = units - sold;
    Ok(got!(worth(sold, quote)))
}

/// The share units a sale of `cents` takes from `units`, which are worth
/// `value`: all of them when `cents` reach it, else the units that raise `cents`.
fn units_sold(units: u64, value: u64, cents: u64, quote: u64) -> Option<u64> {
    if cents >= value {
        return Some(units);
    }
    let Some(raise) = units_to_raise(cents, quote) else {
        return None;
    };
    if raise < units {
        Some(raise)
    } else {
        Some(units)
    }
}

/// Buy a sleeve with exactly `cents` of the account's cash.
fn buy_sleeve<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: &mut L,
    a: usize,
    sleeve: usize,
    cents: u64,
    quote: u64,
) -> Result<(), Fault> {
    if cents == 0 {
        return Ok(());
    }
    if accounts[a].cash < cents {
        return Err(Fault::Range);
    }
    if a == taxable {
        match lots.buy(sleeve, cents, quote) {
            Ok(()) => {}
            Err(why) => return Err(Fault::Lots(why)),
        }
    } else {
        let bought = match units_for(cents, quote) {
            Some(u) => u,
            None => return Err(Fault::Quantity),
        };
        if bought == 0 {
            return Err(Fault::Quantity);
        }
        accounts[a].units[sleeve] = match accounts[a].units[sleeve].checked_add(bought) {
            Some(u) => u,
            None => return Err(Fault::Quantity),
        };
    }
    accounts[a].cash -= cents;
    Ok(())
}

/// The net cents each account's stock and bond sleeves change at a review:
/// its cash above the floor (the taxable account's only) swept into bonds,
/// then `shift` cents of exchange toward stocks (negative: toward bonds)
/// filled account by account in the given order, each as far as the account's
/// stocks or bonds, with its sweep, reach.
pub fn review_plan(
    accounts: &Vec<Account>,
    taxable: usize,
    lots: [u64; 2],
    quote: [u64; 2],
    floor: u64,
    shift: i64,
    buy_order: &Vec<usize>,
    sell_order: &Vec<usize>,
) -> Result<Vec<[i64; 2]>, Fault> {
    let mut plan: Vec<[i64; 2]> = Vec::new();
    let mut fault: Option<Fault> = None;
    let mut a = 0;
    while a < accounts.len() {
        let keep = if a == taxable { floor } else { 0 };
        let cash = accounts[a].cash;
        let spare = if cash > keep { cash - keep } else { 0 };
        let swept = step!(narrow(spare as i128), fault);
        plan.push([0, swept]);
        a += 1;
    }
    settle!(fault);
    let order = if shift > 0 { buy_order } else { sell_order };
    let mut left = shift as i128;
    let mut i = 0;
    while i < order.len() {
        let a = order[i];
        let stock = want!(value_of(accounts, taxable, lots, quote, a, STOCK), fault) as i128;
        let held = want!(value_of(accounts, taxable, lots, quote, a, BOND), fault) as i128;
        let bonds = held + plan[a][BOND] as i128;
        let exchange = if left < -stock {
            -stock
        } else if left > bonds {
            bonds
        } else {
            left
        };
        plan[a][STOCK] = step!(narrow(plan[a][STOCK] as i128 + exchange), fault);
        plan[a][BOND] = step!(narrow(plan[a][BOND] as i128 - exchange), fault);
        left -= exchange;
        i += 1;
    }
    settle!(fault);
    Ok(plan)
}

/// Post a review's plan: in each account the sales first, their proceeds
/// joining its cash, then the purchases, each spending exactly its cents.
/// Gives the cents the taxable lots traded, by sleeve.
pub fn trade<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: &mut L,
    quote: [u64; 2],
    plan: &Vec<[i64; 2]>,
) -> Result<[u64; 2], Fault> {
    let mut traded = [0u64; 2];
    let mut fault: Option<Fault> = None;
    let mut a = 0;
    while a < plan.len() {
        step!(
            trade_account(accounts, taxable, lots, quote, plan, a, &mut traded),
            fault
        );
        a += 1;
    }
    settle!(fault);
    Ok(traded)
}

/// Post one account's plan, adding what the taxable lots traded to `traded`.
fn trade_account<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: &mut L,
    quote: [u64; 2],
    plan: &Vec<[i64; 2]>,
    a: usize,
    traded: &mut [u64; 2],
) -> Result<(), Fault> {
    let mut fault: Option<Fault> = None;
    let mut s = 0;
    while s < 2 {
        if plan[a][s] < 0 {
            let cents = (-(plan[a][s] as i128)) as u64;
            let paid = step!(
                sell_sleeve(accounts, taxable, lots, a, s, cents, quote[s]),
                fault
            );
            accounts[a].cash = step!(sum(accounts[a].cash, paid), fault);
            if a == taxable {
                traded[s] = step!(sum(traded[s], paid), fault);
            }
        }
        s += 1;
    }
    settle!(fault);
    s = 0;
    while s < 2 {
        if plan[a][s] > 0 {
            // The sales paid at least what they were asked unless a sleeve ran
            // out: spend exactly the cash there is.
            let planned = plan[a][s] as u64;
            let cents = if planned < accounts[a].cash {
                planned
            } else {
                accounts[a].cash
            };
            step!(
                buy_sleeve(accounts, taxable, lots, a, s, cents, quote[s]),
                fault
            );
            if a == taxable {
                traded[s] = step!(sum(traded[s], cents), fault);
            }
        }
        s += 1;
    }
    settle!(fault);
    Ok(())
}

/// What a month's payment is, in the order of priority: the bill, essential,
/// flexible and extra spending, each as far as the cash goes. `settlement` is
/// the bill, `income` what comes in.
pub fn payments(
    available: u64,
    income: i64,
    settlement: i64,
    essential: u64,
    flexible: u64,
    extra: u64,
) -> Payments {
    let cash = available as i128 + income as i128 - settlement as i128;
    let cash = if cash > 0 { cash as u128 } else { 0 };
    let paid = if (essential as u128) < cash {
        essential
    } else {
        cash as u64
    };
    let cash = cash - paid as u128;
    let flex = if (flexible as u128) < cash {
        flexible
    } else {
        cash as u64
    };
    let cash = cash - flex as u128;
    let more = if (extra as u128) < cash {
        extra
    } else {
        cash as u64
    };
    Payments {
        essential: paid,
        flexible: flex,
        extra: more,
        need: settlement as i128 + paid as i128 + flex as i128 + more as i128 - income as i128,
    }
}

/// Settle an unpaid part of a bill: what was left unfunded of a positive
/// `settlement` is owed again and is overdue, and only what was not already
/// overdue is new to the caller. Gives the unfunded cents to report.
pub fn carry(
    bill: &mut i64,
    overdue: &mut u64,
    settlement: i64,
    unfunded: u64,
) -> Result<u64, Fault> {
    let due = if settlement > 0 { settlement as u64 } else { 0 };
    let unpaid = if unfunded < due { unfunded } else { due };
    let fresh = if (settlement as i128) > *overdue as i128 {
        (settlement as i128 - *overdue as i128) as u64
    } else {
        0
    };
    let older = if unpaid > fresh { unpaid - fresh } else { 0 };
    *bill = narrow(*bill as i128 + unpaid as i128)?;
    *overdue = unpaid;
    Ok(unfunded - older)
}

/// One month of inflation on the part of the bill not yet overdue.
pub fn index_bill(bill: i64, overdue: u64, inflation: u64) -> Result<i64, Fault> {
    let fresh = bill as i128 - overdue as i128;
    let size = if fresh < 0 { -fresh } else { fresh } as u128;
    let grown = got!(ratio(size * inflation as u128, RATE)) as i128;
    narrow(overdue as i128 + if fresh < 0 { -grown } else { grown })
}

/// What the taxable account received in a month, nominal cents.
#[derive(Clone, Copy, Debug, Default)]
pub struct Got {
    pub stock: u64,
    pub bond: u64,
    pub interest: u64,
}

/// One month's interest on every account's cash and payouts on its stocks
/// and bonds, as cash. A payout is made at the sleeve's quote before the
/// month's return, scaled by the month's inflation and its payout rate. Gives
/// what the taxable account received.
pub fn grow(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: [u64; 2],
    quote: [u64; 2],
    rates: &Rates,
) -> Result<Got, Fault> {
    let mut paying = [0u64; 2];
    let mut fault: Option<Fault> = None;
    let mut s = 0;
    while s < 2 {
        let scale = want!(
            ratio(rates.payout[s] as u128 * rates.inflation as u128, RATE),
            fault
        );
        paying[s] = want!(ratio(quote[s] as u128 * scale as u128, RATE), fault);
        s += 1;
    }
    settle!(fault);
    let mut received = Got {
        stock: 0,
        bond: 0,
        interest: 0,
    };
    let mut a = 0;
    while a < accounts.len() {
        let units = if a == taxable {
            lots
        } else {
            accounts[a].units
        };
        let grown = step!(
            grown_cash(accounts[a].cash, units, rates.interest, paying),
            fault
        );
        accounts[a].cash = grown.cash;
        if a == taxable {
            received = Got {
                stock: grown.paid[STOCK],
                bond: grown.paid[BOND],
                interest: grown.interest,
            };
        }
        a += 1;
    }
    settle!(fault);
    Ok(received)
}

/// An account's cash after a month, and what it was paid in interest and by
/// each sleeve's units.
struct Grown {
    cash: u64,
    interest: u64,
    paid: [u64; 2],
}

/// An account's cash after a month: its interest and what its units pay.
fn grown_cash(cash: u64, units: [u64; 2], interest: u64, paying: [u64; 2]) -> Result<Grown, Fault> {
    let earned = got!(part(cash, interest));
    let mut grown = sum(cash, earned)?;
    let mut paid = [0u64; 2];
    let mut fault: Option<Fault> = None;
    let mut s = 0;
    while s < 2 {
        paid[s] = want!(worth(units[s], paying[s]), fault);
        grown = step!(sum(grown, paid[s]), fault);
        s += 1;
    }
    settle!(fault);
    Ok(Grown {
        cash: grown,
        interest: earned,
        paid,
    })
}
