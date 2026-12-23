//! The household's rule in integers: the facts and settings it reads, the
//! order in which it reaches the lots of a sleeve, and the walk down that
//! order to the first point that is enough.
//! `../Merrillfront/Household/OneBasket.lean` states what a walk's answer is,
//! proves that these functions give it, and that there is only one.
//!
//! No function here can panic or overflow, whatever it is given: one that
//! meets a figure too large, or an order that is not the walk's, gives nothing.

use crate::broker_cash::Charges;

/// What the household has set, for a household whose stock is one pooled
/// sleeve: the settings of the company steps are not here.
#[derive(Clone)]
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
/// in the unit of `postings::RATE`.
#[derive(Clone, Copy)]
pub struct Sheltered {
    pub cash: u64,
    pub stock: u64,
    pub bond: u64,
    pub withheld: u64,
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
    if worth == 0 || worth > u128::MAX / 10 {
        return None;
    }
    let apart = if worth > cost {
        worth - cost
    } else {
        cost - worth
    };
    // Long division, a decimal digit at a time.
    let mut found = apart / worth;
    let mut rest = apart % worth;
    let mut digits = 0u32;
    while digits < 12 {
        let next = rest * 10;
        let Some(shifted) = found.checked_mul(10) else {
            return None;
        };
        let Some(longer) = shifted.checked_add(next / worth) else {
            return None;
        };
        found = longer;
        rest = next % worth;
        digits += 1;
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
        return None;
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

/// Walk down `items` in `order`, their places in the order a walk reaches
/// them, to the first point worth `need`, or to the end: how many pieces of
/// each item it takes, by place. None when `order` is not that order, an item
/// has no pieces, or a figure does not fit.
pub fn walk(items: &[Item], order: &[usize], need: u128) -> Option<Vec<u64>> {
    if order.len() != items.len() {
        return None;
    }
    let mut taken: Vec<u64> = Vec::new();
    let mut k = 0;
    while k < items.len() {
        taken.push(0);
        k += 1;
    }
    let mut left = need;
    let mut i = 0;
    while i < order.len() {
        let at = order[i];
        if at >= items.len() {
            return None;
        }
        let item = items[at];
        let follows = if i == 0 {
            true
        } else {
            reached_before(items[order[i - 1]].rank, item.rank)
        };
        if !follows {
            return None;
        }
        let Some((pieces, rest)) = take(item, left) else {
            return None;
        };
        taken[at] = pieces;
        left = rest;
        i += 1;
    }
    Some(taken)
}
