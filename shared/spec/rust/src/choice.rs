//! The household's rule in integers: the facts and settings it reads, the
//! order in which it reaches the lots of a sleeve, and the walk down that
//! order to the first point that is enough.
//! `../Merrillfront/Household/OneBasket.lean` states what a walk's answer is,
//! proves that these functions give it, and that there is only one.
//!
//! No function here can panic or overflow, whatever it is given: one that
//! meets a figure too large, or an order that is not the walk's, gives nothing.

use crate::basket::{outside, MILLION};
use crate::broker_cash::{cost, narrow, size, Bought, Charges, Quote};
use crate::postings::{gross_for, net_of, RATE};
use crate::rounding::{nearest, power10, units};

/// What the household has set, for a household whose stock is one pooled
/// sleeve: the settings of the company steps are not here.
#[derive(Clone, Debug)]
pub struct Settings {
    /// The band in millionths of the household: the lower trigger, the lower
    /// destination, the upper destination and the upper trigger.
    pub band: [u32; 4],
    /// The stock share aimed at, in millionths of the household.
    pub target: u32,
    /// Whether cash beyond the cash to keep is invested.
    pub invest_cash: bool,
    /// The cash to keep, in cents.
    pub keep: u64,
    pub charges: Charges,
    /// The sheltered accounts, by place in the book, that buy stock and that
    /// sell stock at a review, in order.
    pub buy_stock_order: Vec<usize>,
    pub sell_stock_order: Vec<usize>,
    /// The sheltered accounts that give cash before and after the taxable
    /// account does, in order.
    pub cash_first: Vec<usize>,
    pub cash_last: Vec<usize>,
}

/// A lot of the taxable account.
#[derive(Clone, Copy)]
pub struct Lot {
    pub security: usize,
    /// Of a bond fund rather than of stock.
    pub bond: bool,
    pub units: u64,
    /// The worth of one share unit, and the lot's cost, in one unit of money
    /// that every lot of the book shares and that states both exactly.
    pub price: u128,
    pub cost: u128,
    /// Whether a sale today is short-term.
    pub short: bool,
    /// The day it was acquired.
    pub acquired: u64,
}

/// A sheltered account in cents, with the rate withheld from what leaves it,
/// in the unit of `postings::RATE`, and whether its stock fund and its bond
/// fund may be bought today: not when a recent loss bars the fund.
#[derive(Clone, Copy)]
pub struct Sheltered {
    pub cash: u64,
    pub stock: u64,
    pub bond: u64,
    pub withheld: u64,
    pub buys_stock: bool,
    pub buys_bonds: bool,
}

/// What the household holds when the rule is asked.
#[derive(Clone)]
pub struct Book {
    /// The share units in one share.
    pub unit: u64,
    /// The household, its stock and the taxable account's cash, in cents.
    pub household: u64,
    pub stock: u64,
    pub cash: u64,
    /// Whether this run reviews the mix.
    pub review: bool,
    /// A lot's place here is its reference.
    pub lots: Vec<Lot>,
    pub sheltered: Vec<Sheltered>,
}

/// What orders what a walk reaches: whether it is held in under one share, its
/// distance from its cost in trillionths of its worth, whether a sale is
/// short-term, the day it was acquired, and a reference no other has.
#[derive(Clone, Copy)]
pub struct Rank {
    pub under: bool,
    pub distance: u128,
    pub short: bool,
    pub acquired: u64,
    pub reference: usize,
}

/// Whether a walk reaches `a` before `b`: a whole share before less than one,
/// then the nearer to its cost, then long-term before short-term, then the one
/// acquired earlier, then the lower reference.
pub fn reached_before(a: Rank, b: Rank) -> bool {
    if a.under != b.under {
        b.under
    } else if a.distance != b.distance {
        a.distance < b.distance
    } else if a.short != b.short {
        b.short
    } else if a.acquired != b.acquired {
        a.acquired < b.acquired
    } else {
        a.reference < b.reference
    }
}

/// How far `cost` lies from `worth`, above or below, in trillionths of `worth`
/// rounded down. None when the worth is nothing or a figure does not fit.
pub fn distance(worth: u128, cost: u128) -> Option<u128> {
    if worth == 0 || worth > u128::MAX / 10_000 {
        return None;
    }
    let apart = if worth > cost {
        worth - cost
    } else {
        cost - worth
    };
    // Long division, four decimal digits at a time.
    let mut found = apart / worth;
    let mut rest = apart % worth;
    let mut steps = 0u32;
    while steps < 3 {
        let next = rest * 10_000;
        let Some(shifted) = found.checked_mul(10_000) else {
            return None;
        };
        let Some(longer) = shifted.checked_add(next / worth) else {
            return None;
        };
        found = longer;
        rest = next % worth;
        steps += 1;
    }
    Some(found)
}

/// The rank of a lot whose place in the book is `reference`.
pub fn rank(lot: Lot, unit: u64, reference: usize) -> Option<Rank> {
    let Some(worth) = lot.price.checked_mul(lot.units as u128) else {
        return None;
    };
    match distance(worth, lot.cost) {
        Some(distance) => Some(Rank {
            under: lot.units < unit,
            distance,
            short: lot.short,
            acquired: lot.acquired,
            reference,
        }),
        None => None,
    }
}

/// What a walk reaches: `count` pieces worth `each`, and `last` more that
/// comes with the last of them (what a sale brings along when it takes the
/// last whole share of a security).
#[derive(Clone, Copy)]
pub struct Item {
    pub rank: Rank,
    pub count: u64,
    pub each: u128,
    pub last: u128,
}

/// The whole shares of a lot as an item, bringing nothing along. None for a
/// lot of less than one share.
pub fn whole_shares(lot: Lot, unit: u64, reference: usize) -> Option<Item> {
    if unit == 0 || lot.units < unit {
        return None;
    }
    let Some(each) = lot.price.checked_mul(unit as u128) else {
        return None;
    };
    match rank(lot, unit, reference) {
        Some(rank) => Some(Item {
            rank,
            count: lot.units / unit,
            each,
            last: 0,
        }),
        None => None,
    }
}

/// The fewest pieces of `item` worth `left`, or all of them, and what is left
/// after them.
fn take(item: Item, left: u128) -> Option<(u64, u128)> {
    if item.count == 0 {
        return if item.last == 0 {
            Some((0, left))
        } else {
            None
        };
    }
    if left == 0 {
        return Some((0, 0));
    }
    let count = item.count as u128;
    let least = if item.each == 0 {
        count
    } else if left % item.each == 0 {
        left / item.each
    } else {
        left / item.each + 1
    };
    if least < count {
        return Some((least as u64, 0));
    }
    let Some(pieces) = item.each.checked_mul(count) else {
        return None;
    };
    let Some(all) = pieces.checked_add(item.last) else {
        return None;
    };
    if all < left {
        Some((item.count, left - all))
    } else {
        Some((item.count, 0))
    }
}

/// Walk down `items`, which are in the order a walk reaches them, to the first
/// point worth `need`, or to the end: how many pieces of each it takes. None
/// when they are not in that order, one with no pieces brings something along,
/// or the worth of one does not fit.
pub fn walk(items: &[Item], need: u128) -> Option<Vec<u64>> {
    let mut taken: Vec<u64> = Vec::new();
    let mut left = need;
    let mut i = 0;
    while i < items.len() {
        let follows = if i == 0 {
            true
        } else {
            reached_before(items[i - 1].rank, items[i].rank)
        };
        if !follows {
            return None;
        }
        let Some((pieces, rest)) = take(items[i], left) else {
            return None;
        };
        taken.push(pieces);
        left = rest;
        i += 1;
    }
    Some(taken)
}

/// A lot as a walk down its sleeve finds it: its place in the order, what is
/// not yet sold of it, the worth of one share unit, and whether the rule may
/// sell it to the last part of a share.
#[derive(Clone, Copy)]
pub struct Offer {
    pub rank: Rank,
    pub security: usize,
    pub price: u128,
    pub left: u64,
    pub entire: bool,
}

/// Of two lots of a security, whether its parts of a share go with the one at
/// `j` rather than the one at `i`, each with a whole share or without: with one
/// that has a whole share, the later of two that have, the earlier of two that
/// have none.
fn goes_with(i: usize, whole: bool, j: usize, other: bool) -> bool {
    if other != whole {
        other
    } else if whole {
        i < j
    } else {
        j < i
    }
}

/// How many securities `offers` are of: one more than the highest number. None
/// when that does not fit.
fn securities(offers: &[Offer]) -> Option<usize> {
    let mut count = 0usize;
    let mut j = 0;
    while j < offers.len() {
        let security = offers[j].security;
        if security >= count {
            let Some(more) = security.checked_add(1) else {
                return None;
            };
            count = more;
        }
        j += 1;
    }
    Some(count)
}

/// The parts of a share that a security's lots hold: the lot they go with, what
/// they are worth, and whether every lot may go entire, for else none is sold.
/// They go with the last of its lots that has a whole share, in the order given,
/// and with its first lot when none has one. Before any lot, `lot` is past them
/// all.
#[derive(Clone, Copy)]
struct Parts {
    lot: usize,
    worth: u128,
    entire: bool,
}

/// `parts`, with those of `offers[at]`, a later lot of the security.
fn with_part(offers: &[Offer], unit: u64, parts: Parts, at: usize) -> Option<Parts> {
    let lot = offers[at];
    let Some(more) = lot.price.checked_mul((lot.left % unit) as u128) else {
        return None;
    };
    let Some(worth) = parts.worth.checked_add(more) else {
        return None;
    };
    let later = if parts.lot < offers.len() {
        let whole = offers[parts.lot].left >= unit;
        goes_with(parts.lot, whole, at, lot.left >= unit)
    } else {
        true
    };
    Some(Parts {
        lot: if later { at } else { parts.lot },
        worth,
        entire: if lot.entire { parts.entire } else { false },
    })
}

/// The parts of a share of each security, in one pass over its lots.
fn parts(offers: &[Offer], unit: u64) -> Option<Vec<Parts>> {
    let Some(count) = securities(offers) else {
        return None;
    };
    let none = Parts {
        lot: offers.len(),
        worth: 0,
        entire: true,
    };
    let mut all: Vec<Parts> = vec![none; count];
    let mut j = 0;
    while j < offers.len() {
        let security = offers[j].security;
        let Some(more) = with_part(offers, unit, all[security], j) else {
            return None;
        };
        all[security] = more;
        j += 1;
    }
    Some(all)
}

/// What the parts of a share of the security of the lot at `at` are worth, when
/// they go with that lot; else nothing.
fn along(parts: Parts, at: usize) -> u128 {
    if parts.entire && parts.lot == at {
        parts.worth
    } else {
        0
    }
}

/// What a walk takes of `offers[at]`: its whole shares, the last bringing the
/// security's parts of a share along when they go with this lot; those parts
/// as one piece when the security has no whole share; else nothing.
fn piece(offers: &[Offer], unit: u64, parts: &[Parts], at: usize) -> Option<Item> {
    let lot = offers[at];
    let count = lot.left / unit;
    let along = along(parts[lot.security], at);
    if count > 0 {
        let Some(each) = lot.price.checked_mul(unit as u128) else {
            return None;
        };
        Some(Item {
            rank: lot.rank,
            count,
            each,
            last: along,
        })
    } else {
        Some(Item {
            rank: lot.rank,
            count: if along > 0 { 1 } else { 0 },
            each: along,
            last: 0,
        })
    }
}

/// Of each security, whether selling `taken` pieces of each lot leaves it no
/// whole share when all its lots may go entire, and whether it sells any: when
/// both, they do.
fn gone(offers: &[Offer], unit: u64, taken: &[u64]) -> Option<Vec<(bool, bool)>> {
    let Some(count) = securities(offers) else {
        return None;
    };
    let mut all: Vec<(bool, bool)> = vec![(true, false); count];
    let mut j = 0;
    while j < offers.len() {
        let lot = offers[j];
        let (none_left, some) = all[lot.security];
        let sold = lot.entire && lot.left / unit <= taken[j];
        let any = if taken[j] > 0 { true } else { some };
        all[lot.security] = (none_left && sold, any);
        j += 1;
    }
    Some(all)
}

/// The share units sold of each lot when `taken` pieces of each are: whole
/// shares, and everything left of a security that then has no whole share.
/// None when the lists differ in length, a share is no units, or a figure does
/// not fit.
pub fn units_sold(offers: &[Offer], unit: u64, taken: &[u64]) -> Option<Vec<u64>> {
    if unit == 0 || taken.len() != offers.len() {
        return None;
    }
    let Some(gone) = gone(offers, unit, taken) else {
        return None;
    };
    let mut sold: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        let (none_left, some) = gone[offers[i].security];
        if none_left && some {
            sold.push(offers[i].left);
        } else {
            let Some(units) = taken[i].checked_mul(unit) else {
                return None;
            };
            sold.push(units);
        }
        i += 1;
    }
    Some(sold)
}

/// What a walk takes of each lot of a sleeve.
fn sleeve(offers: &[Offer], unit: u64) -> Option<Vec<Item>> {
    let Some(parts) = parts(offers, unit) else {
        return None;
    };
    let mut items: Vec<Item> = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        let Some(item) = piece(offers, unit, &parts, i) else {
            return None;
        };
        items.push(item);
        i += 1;
    }
    Some(items)
}

/// The share units of each of `offers` that a walk over `items`, what it takes
/// of each, sells down to its first point worth `need`.
fn sell(offers: &[Offer], unit: u64, items: &[Item], need: u128) -> Option<Vec<u64>> {
    let Some(taken) = walk(items, need) else {
        return None;
    };
    units_sold(offers, unit, &taken)
}

/// Sell down a sleeve to the first point of its walk worth `need`, or all of
/// it: the share units sold of each of `offers`, which are in the order of the
/// walk. None when they are not, a share is no units, or a worth does not fit.
pub fn sell_down(offers: &[Offer], unit: u64, need: u128) -> Option<Vec<u64>> {
    if unit == 0 {
        return None;
    }
    let Some(items) = sleeve(offers, unit) else {
        return None;
    };
    sell(offers, unit, &items, need)
}

/// The cents of stock a review sells, and buys, to come back inside `band`
/// (the bounds of [`Settings::band`]): nothing while stock is at or between
/// the triggers, and past one the least that reaches the nearer destination.
pub fn shift(band: [u32; 4], household: u64, stock: u64) -> (u64, u64) {
    if outside(household, stock, 0, band[3]) > 0 {
        (outside(household, stock, 0, band[2]), 0)
    } else if outside(household, stock, band[0], MILLION) > 0 {
        (0, outside(household, stock, band[1], MILLION))
    } else {
        (0, 0)
    }
}

/// What the band asks of the taxable account, in cents: stock to sell; or
/// spare cash to spend on stock, and bonds to sell for more of it.
#[derive(Clone, Copy)]
pub struct Asked {
    pub stock: u64,
    pub cash: u64,
    pub bonds: u64,
}

/// What a shift, `(sell, buy)`, asks of the taxable account once the sheltered
/// accounts' exchanges have moved `moved` cents of it: below the band, spare
/// cash first, and nothing when the stock fund cannot be bought. None when they
/// moved more than the shift.
pub fn asked(shift: (u64, u64), moved: u64, spare: u64, buys_stock: bool) -> Option<Asked> {
    let (sell, buy) = shift;
    if sell > 0 {
        let Some(stock) = sell.checked_sub(moved) else {
            return None;
        };
        return Some(Asked {
            stock,
            cash: 0,
            bonds: 0,
        });
    }
    let Some(rest) = buy.checked_sub(moved) else {
        return None;
    };
    if !buys_stock {
        return Some(Asked {
            stock: 0,
            cash: 0,
            bonds: 0,
        });
    }
    let cash = if spare < rest { spare } else { rest };
    Some(Asked {
        stock: 0,
        cash,
        bonds: rest - cash,
    })
}

/// How spare cash that the band leaves, in cents, is split between the stock
/// fund and the bond fund, given the household's stock after what the review
/// trades: to stock what `target` millionths of the household still lack, the
/// rest to bonds. A fund that cannot be bought leaves its part in cash.
pub fn split_spare(
    household: u64,
    stock: u64,
    target: u32,
    spare: u64,
    buys_stock: bool,
    buys_bonds: bool,
) -> (u64, u64) {
    let under = if stock < household {
        outside(household, stock, target, MILLION)
    } else {
        0
    };
    let to_stock = if spare < under { spare } else { under };
    let to_bonds = spare - to_stock;
    (
        if buys_stock { to_stock } else { 0 },
        if buys_bonds { to_bonds } else { 0 },
    )
}

/// What the cash of the sheltered accounts buys, in the order they are listed:
/// of each, its stock fund and its bond fund, split as spare cash is, and the
/// household's stock after all of them.
pub fn invest(
    accounts: &[Sheltered],
    household: u64,
    stock: u64,
    target: u32,
) -> Option<(Vec<(u64, u64)>, u64)> {
    let mut bought: Vec<(u64, u64)> = Vec::new();
    let mut now = stock;
    let mut i = 0;
    while i < accounts.len() {
        let a = accounts[i];
        let parts = split_spare(household, now, target, a.cash, a.buys_stock, a.buys_bonds);
        let Some(after) = now.checked_add(parts.0) else {
            return None;
        };
        bought.push(parts);
        now = after;
        i += 1;
    }
    Some((bought, now))
}

/// The most an account can exchange once its cash has `bought` stock and bonds:
/// all its stock for bonds when the band `sells`, all its bonds for stock when
/// not, and nothing when the fund it would buy cannot be bought.
fn reach(account: Sheltered, bought: (u64, u64), sells: bool) -> Option<u64> {
    if sells {
        if account.buys_bonds {
            account.stock.checked_add(bought.0)
        } else {
            Some(0)
        }
    } else if account.buys_stock {
        account.bond.checked_add(bought.1)
    } else {
        Some(0)
    }
}

/// What each account of `order` exchanges toward a `shift` of the band, in
/// cents, each as far as it can, and what is left of the shift for the taxable
/// account. None when `order` names no account, or `bought` is not of them.
pub fn exchange(
    accounts: &[Sheltered],
    bought: &[(u64, u64)],
    order: &[usize],
    sells: bool,
    shift: u64,
) -> Option<(Vec<u64>, u64)> {
    let mut moves: Vec<u64> = Vec::new();
    let mut left = shift;
    let mut i = 0;
    while i < order.len() {
        let place = order[i];
        if place >= accounts.len() || place >= bought.len() {
            return None;
        }
        let Some(most) = reach(accounts[place], bought[place], sells) else {
            return None;
        };
        let gives = if left < most { left } else { most };
        moves.push(gives);
        left -= gives;
        i += 1;
    }
    Some((moves, left))
}

/// The decimals of a dollar in the unit of money of a worth: fourteen of a
/// price, and nine of a share.
pub const MONEY: u32 = 23;

/// The worth of a cent, in units of ten to minus [`MONEY`] dollars.
pub const CENT: u128 = 1_000_000_000_000_000_000_000;

/// What the two funds are bought with.
#[derive(Clone, Copy)]
pub struct Spend {
    /// The worth of the stock the review sold, and of the bonds the band sold.
    pub stock_sold: u128,
    pub bonds_sold: u128,
    /// In cents: the most of the stock sold that is for bonds, and the spare
    /// cash for stock and for bonds.
    pub for_bonds: u64,
    pub cash_to_stock: u64,
    pub cash_to_bonds: u64,
    /// The buying power in cents, and what of it bonds must leave for stock.
    pub power: u64,
    pub set_aside: u64,
}

/// The two purchases, none of a fund that cannot be bought, and what they leave
/// of the buying power.
#[derive(Clone, Copy)]
pub struct Bills {
    pub bonds: Option<Bought>,
    pub stock: Option<Bought>,
    pub left: u64,
}

/// A purchase of the most whole shares of `fund` that `budget` covers at the
/// mark and `power` with every charge, what it leaves of the budget, and what
/// it costs. A fund that cannot be bought has no quote: nothing is bought, and
/// its budget stays cash.
fn buy(
    fund: Option<Quote>,
    budget: u128,
    power: u64,
    charges: &Charges,
) -> Option<(Option<Bought>, u128, u64)> {
    let Some(fund) = fund else {
        return Some((None, 0, 0));
    };
    let Some(each) = units(fund.mark, fund.mark_scale, MONEY, false) else {
        return None;
    };
    if each == 0 || budget / each > u64::MAX as u128 {
        return None;
    }
    let wanted = Quote {
        security: fund.security,
        mark: fund.mark,
        mark_scale: fund.mark_scale,
        limit: fund.limit,
        most: (budget / each) as u64,
    };
    let Some(bought) = size(power, &wanted, charges) else {
        return None;
    };
    let Some(paid) = cost(&bought.row, bought.spread) else {
        return None;
    };
    Some((Some(bought), budget - bought.shares as u128 * each, paid))
}

/// `worth` and what `cents` are worth.
fn with_cents(worth: u128, cents: u64) -> Option<u128> {
    let Some(more) = (cents as u128).checked_mul(CENT) else {
        return None;
    };
    worth.checked_add(more)
}

/// The purchases of a run, bonds first: bonds with the stock sold for them and
/// their part of the spare cash; stock with everything else and what a whole
/// share of bonds leaves.
pub fn purchases(
    spend: Spend,
    bonds: Option<Quote>,
    stock: Option<Quote>,
    charges: &Charges,
) -> Option<Bills> {
    let Some(need) = with_cents(0, spend.for_bonds) else {
        return None;
    };
    let moved = if spend.stock_sold < need {
        spend.stock_sold
    } else {
        need
    };
    let Some(for_bonds) = with_cents(moved, spend.cash_to_bonds) else {
        return None;
    };
    let within = spend.power.saturating_sub(spend.set_aside);
    let Some((bonds, over, paid)) = buy(bonds, for_bonds, within, charges) else {
        return None;
    };
    let Some(sold) = (spend.stock_sold - moved).checked_add(spend.bonds_sold) else {
        return None;
    };
    let Some(sold) = sold.checked_add(over) else {
        return None;
    };
    let Some(for_stock) = with_cents(sold, spend.cash_to_stock) else {
        return None;
    };
    let Some(left) = spend.power.checked_sub(paid) else {
        return None;
    };
    let Some((stock, _, paid)) = buy(stock, for_stock, left, charges) else {
        return None;
    };
    let Some(left) = left.checked_sub(paid) else {
        return None;
    };
    Some(Bills { bonds, stock, left })
}

/// What an order sells of one security: the share units, and their worth.
#[derive(Clone, Copy)]
pub struct Sold {
    pub units: u64,
    pub worth: u128,
}

/// What an order brings, the commission on it and its spread allowance, each to
/// the nearest cent once, ties to even. An order of no units is charged nothing.
pub fn order(sold: Sold, charges: &Charges) -> Option<(u64, u64, u64)> {
    let Some(gross) = nearest(sold.worth, CENT) else {
        return None;
    };
    let Some(gross) = narrow(gross) else {
        return None;
    };
    if sold.units == 0 {
        return Some((gross, 0, 0));
    }
    let Some(least) = charges.minimum.checked_mul(charges.unit as u128) else {
        return None;
    };
    let Some(each) = charges.per_share.checked_mul(sold.units as u128) else {
        return None;
    };
    let fee = if each > least { each } else { least };
    let Some(fee) = fee.checked_mul(100) else {
        return None;
    };
    let Some(commission) = over(fee, charges.fee_scale, charges.unit as u128) else {
        return None;
    };
    let Some(weighted) = charges.spread.checked_mul(sold.worth) else {
        return None;
    };
    let Some(spread) = over(weighted, charges.spread_scale, CENT) else {
        return None;
    };
    Some((gross, commission, spread))
}

/// What a sale alone brings after its commission and spread, in cents; nothing
/// when that is less than nothing.
pub fn brings(sold: Sold, charges: &Charges) -> Option<u64> {
    let Some((gross, commission, spread)) = order(sold, charges) else {
        return None;
    };
    match gross.checked_sub(commission) {
        Some(rest) => rest.checked_sub(spread),
        None => None,
    }
}

/// The cents a sale must bring beyond its cost for the cents that valuing and
/// charging the lots of an order together can move from one lot, or one owner,
/// to another. Where a country's money is dearer than the US dollar, as many of
/// its cents: some of these cents are its own.
pub const ROUNDING: u64 = 7;

/// The binary digits of `n`: none for 0, and one more for each doubling.
fn doublings(n: u64) -> u64 {
    let mut left = n;
    let mut digits = 0u64;
    while left > 0 && digits < 64 {
        left /= 2;
        digits += 1;
    }
    digits
}

/// What an owner holds that a sale takes from, and what it cost.
#[derive(Clone, Copy)]
pub struct Holding {
    /// The share units, and their cost in cents of the country's money.
    pub units: u64,
    pub cost: u64,
    /// How many lots share that cost, averaged over their units: one when it is
    /// the lot's own.
    pub lots: u64,
}

/// `figure` over `per`, rounded up.
pub(crate) fn up(figure: u128, per: u128) -> u128 {
    let whole = figure / per;
    if figure % per == 0 {
        whole
    } else {
        whole + 1
    }
}

/// The least cents that `piece` units of `held`, its smallest sale, must bring
/// after their charges for no sale of it to be booked at a loss: their part of
/// the cost at the exchange rate `rate` (`postings::RATE` when the cost is in
/// the same money), [`ROUNDING`] cents, and one cent for each doubling of the
/// lots that share the cost: selling one lot takes its cost out rounded down,
/// so what is left costs the next one a little more. None when no cents are
/// enough, or a figure does not fit.
pub fn needs(rate: u64, piece: u64, held: Holding) -> Option<u64> {
    if rate == 0 || held.units == 0 {
        return None;
    }
    let Some(cost) = narrow(up(held.cost as u128 * piece as u128, held.units as u128)) else {
        return None;
    };
    let all = cost as u128 + doublings(held.lots) as u128;
    let Some(converted) = all.checked_mul(rate as u128) else {
        return None;
    };
    let dearer = if rate as u128 > RATE {
        rate as u128
    } else {
        RATE
    };
    match converted.checked_add(ROUNDING as u128 * dearer) {
        Some(total) => narrow(up(total, RATE)),
        None => None,
    }
}

/// `charges` as one of `pieces` equal parts of an order bears them: its part of
/// the minimum commission, rounded up, or none of it when `pieces` is none.
fn borne(charges: &Charges, pieces: Option<u64>) -> Option<Charges> {
    let minimum = match pieces {
        None => 0,
        Some(pieces) => {
            if pieces == 0 {
                return None;
            }
            up(charges.minimum, pieces as u128)
        }
    };
    Some(Charges {
        minimum,
        per_share: charges.per_share,
        fee_scale: charges.fee_scale,
        spread: charges.spread,
        spread_scale: charges.spread_scale,
        unit: charges.unit,
    })
}

/// Whether a sale out of a lot could be booked at a loss, in US dollars and in
/// Canadian: `piece`, its smallest sale, in an order of `pieces` such, brings
/// less than each [`needs`]. With `pieces` one it bears the whole minimum
/// commission, as when it is sold alone; with none, no part of it.
pub fn could_lose(
    piece: Sold,
    pieces: Option<u64>,
    charges: &Charges,
    needs: (u64, u64),
) -> (bool, bool) {
    let cents = match borne(charges, pieces) {
        Some(own) => match brings(piece, &own) {
            Some(cents) => cents,
            None => 0,
        },
        None => 0,
    };
    (cents < needs.0, cents < needs.1)
}

/// `figure` over `per` and ten to the `scale`, to the nearest.
fn over(figure: u128, scale: u32, per: u128) -> Option<u64> {
    let Some(power) = power10(scale) else {
        return None;
    };
    let Some(whole) = power.checked_mul(per) else {
        return None;
    };
    let Some(found) = nearest(figure, whole) else {
        return None;
    };
    narrow(found)
}

/// A copy of `orders`.
fn copied(orders: &[Sold]) -> Vec<Sold> {
    let mut all: Vec<Sold> = Vec::new();
    let mut s = 0;
    while s < orders.len() {
        all.push(orders[s]);
        s += 1;
    }
    all
}

/// The orders in `before`, one a security, once `sold` units of each of `offers`
/// join them, in one pass; a lot of no security there joins none.
pub(crate) fn joined(offers: &[Offer], sold: &[u64], before: &[Sold]) -> Option<Vec<Sold>> {
    let mut all = copied(before);
    let mut j = 0;
    while j < offers.len() {
        let security = offers[j].security;
        if security < all.len() {
            let order = all[security];
            let Some(units) = order.units.checked_add(sold[j]) else {
                return None;
            };
            let Some(more) = offers[j].price.checked_mul(sold[j] as u128) else {
                return None;
            };
            let Some(worth) = order.worth.checked_add(more) else {
                return None;
            };
            all[security] = Sold { units, worth };
        }
        j += 1;
    }
    Some(all)
}

/// What the orders of a run bring in cents, and what they cost, when `sold`
/// units of each of `offers` join the orders in `before`, one a security.
pub fn book(
    offers: &[Offer],
    sold: &[u64],
    before: &[Sold],
    charges: &Charges,
) -> Option<(u64, u64)> {
    let Some(orders) = joined(offers, sold, before) else {
        return None;
    };
    let mut brought = 0u64;
    let mut charged = 0u64;
    let mut security = 0;
    while security < orders.len() {
        let Some((gross, commission, spread)) = order(orders[security], charges) else {
            return None;
        };
        let Some(sum) = brought.checked_add(gross) else {
            return None;
        };
        brought = sum;
        let Some(charge) = commission.checked_add(spread) else {
            return None;
        };
        let Some(sum) = charged.checked_add(charge) else {
            return None;
        };
        charged = sum;
        security += 1;
    }
    Some((brought, charged))
}

/// The worth of `sold` units of each of `offers`; none when a lot is worth
/// nothing or its security is none of the first `securities`.
fn value(offers: &[Offer], sold: &[u64], securities: usize) -> Option<u128> {
    let mut sum = 0u128;
    let mut j = 0;
    while j < offers.len() {
        if offers[j].price == 0 || offers[j].security >= securities {
            return None;
        }
        let Some(more) = offers[j].price.checked_mul(sold[j] as u128) else {
            return None;
        };
        let Some(next) = sum.checked_add(more) else {
            return None;
        };
        sum = next;
        j += 1;
    }
    Some(sum)
}

/// What is sold of a sleeve to raise cash: the share units of each lot, and the
/// cents still missing when that is all of it.
pub struct Raised {
    pub sold: Vec<u64>,
    pub short: u64,
}

/// Sell down a sleeve, share by share in the order of its walk, to the first
/// point whose booked cents, with `cash` and what the orders `before` bring,
/// cover `keep` and every order's charges; or all of it. A share more can leave
/// less cash, when it brings a new commission: the first point is meant, and no
/// shorter one is enough.
///
/// Each round goes to the first point worth `need`. Short there, the next goes
/// on by what is still missing: a point that is enough must bring that much
/// more, but for a cent of rounding an order, for the charges only grow.
pub fn raise(
    offers: &[Offer],
    unit: u64,
    before: &[Sold],
    cash: u64,
    keep: u64,
    charges: &Charges,
) -> Option<Raised> {
    if unit == 0 {
        return None;
    }
    let Some(items) = sleeve(offers, unit) else {
        return None;
    };
    let mut need = 0u128;
    loop {
        let Some(sold) = sell(offers, unit, &items, need) else {
            return None;
        };
        let Some(worth) = value(offers, &sold, before.len()) else {
            return None;
        };
        let Some((brought, charged)) = book(offers, &sold, before, charges) else {
            return None;
        };
        let Some(have) = cash.checked_add(brought) else {
            return None;
        };
        let Some(out) = keep.checked_add(charged) else {
            return None;
        };
        let short = out.saturating_sub(have);
        if short == 0 || worth < need {
            return Some(Raised { sold, short });
        }
        let missing = short.saturating_sub(before.len() as u64);
        let Some(more) = (missing as u128).checked_mul(CENT) else {
            return None;
        };
        let Some(next) = worth.checked_add(if more == 0 { 1 } else { more }) else {
            return None;
        };
        need = next;
    }
}

/// What the orders of a review leave, in cents, for the purchase of stock: what
/// they bring after their charges, less the worth of the stock sold for bonds.
pub fn set_aside(orders: &[Sold], for_bonds: u128, charges: &Charges) -> Option<u64> {
    let Some((brought, charged)) = book(&[], &[], orders, charges) else {
        return None;
    };
    let Some(moved) = nearest(for_bonds, CENT) else {
        return None;
    };
    let Some(moved) = narrow(moved) else {
        return None;
    };
    Some(brought.saturating_sub(charged).saturating_sub(moved))
}

/// A sheltered account's turn in the cash order, in cents: what it gives of its
/// cash, of its bond fund and of its stock fund, and what arrives of it.
#[derive(Clone, Copy)]
pub struct Turn {
    pub cash: u64,
    pub bond: u64,
    pub stock: u64,
    pub net: u64,
}

/// The turn of `account` when `still` cents are missing: the smallest gross
/// whose net covers them, or all it holds when that is less; its cash first,
/// then its bond fund, then its stock fund.
fn turn(account: Sheltered, still: u64) -> Option<Turn> {
    let Some(some) = account.cash.checked_add(account.bond) else {
        return None;
    };
    let Some(all) = some.checked_add(account.stock) else {
        return None;
    };
    let Some(wanted) = gross_for(still, account.withheld) else {
        return None;
    };
    let gross = if wanted < all { wanted } else { all };
    let Some(net) = net_of(gross, account.withheld) else {
        return None;
    };
    let cash = if account.cash < gross {
        account.cash
    } else {
        gross
    };
    let rest = gross - cash;
    let bond = if account.bond < rest {
        account.bond
    } else {
        rest
    };
    Some(Turn {
        cash,
        bond,
        stock: rest - bond,
        net,
    })
}

/// The turns of `accounts`, in the cash order, when `need` cents are missing,
/// and what is still missing after them.
pub fn turns(accounts: &[Sheltered], need: u64) -> Option<(Vec<Turn>, u64)> {
    let mut taken: Vec<Turn> = Vec::new();
    let mut still = need;
    let mut i = 0;
    while i < accounts.len() {
        let Some(gives) = turn(accounts[i], still) else {
            return None;
        };
        taken.push(gives);
        still = still.saturating_sub(gives.net);
        i += 1;
    }
    Some((taken, still))
}
