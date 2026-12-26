//! A return's sales, and their losses in the limit on its credit
//! (`Law/US/StockSales.lean`): §904(b)(2), (f)(5).

use crate::schedule::share;
use crate::us::capital_loss::LOSS_LIMIT;
use crate::us::foreign_tax_credit::{Baskets, PerCategory};
use crate::{add_sources, min, nothing, sub, PerSource};

/// A person's gains and losses by where they arise (`StockSales.Sourced`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sourced {
    pub gain: PerSource<u128>,
    pub long: PerSource<u128>,
    pub loss: u128,
}

/// A member's year with their gains where they arise: `Member.sourced`,
/// `Member.opening` and `Member.taxed`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placed {
    pub sourced: Sourced,
    pub opening: Baskets,
    pub taxed: Baskets,
}

/// The gains of the members from the `i`th on, by where they arise.
fn gains_from(members: &Vec<Placed>, i: usize) -> PerSource<u128> {
    if i < members.len() {
        add_sources(&members[i].sourced.gain, &gains_from(members, i + 1))
    } else {
        nothing()
    }
}

/// Their losses.
fn losses_from(members: &Vec<Placed>, i: usize) -> u128 {
    if i < members.len() {
        members[i].sourced.loss + losses_from(members, i + 1)
    } else {
        0
    }
}

/// The members' bases with the admitted gains `left` in place of theirs
/// (`StockSales.restore`).
fn restore(members: &Vec<Placed>, mut left: PerSource<u128>) -> Vec<Baskets> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        let b = members[i].opening;
        let mine = members[i].sourced.gain;
        let all = gains_from(members, i);
        let admit = PerSource {
            us: share(left.us, mine.us, all.us),
            canada: share(left.canada, mine.canada, all.canada),
            resourced: share(left.resourced, mine.resourced, all.resourced),
        };
        out.push(PerCategory {
            passive: PerSource {
                us: sub(b.passive.us, mine.us) + admit.us,
                canada: sub(b.passive.canada, mine.canada) + admit.canada,
                resourced: sub(b.passive.resourced, mine.resourced) + admit.resourced,
            },
            general: b.general,
        });
        left = PerSource {
            us: sub(left.us, admit.us),
            canada: sub(left.canada, admit.canada),
            resourced: sub(left.resourced, admit.resourced),
        };
        i += 1;
    }
    out
}

/// The columns of the bases §904(f)(5) applies a loss against, in its order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Columns {
    /// The ordinary Canadian passive income.
    Ordinary,
    /// The other foreign income.
    Foreign,
    /// US income.
    Domestic,
}

/// What a basis holds in the columns (`StockSales.capacity`).
fn capacity(columns: Columns, b: &Baskets) -> u128 {
    match columns {
        Columns::Ordinary => b.passive.canada,
        Columns::Foreign => b.passive.resourced + b.general.canada + b.general.resourced,
        Columns::Domestic => b.passive.us + b.general.us,
    }
}

/// One balance's share of a reduction (`StockSales.reduceBalance`).
fn reduce(cell: u128, left: u128, total: u128) -> (u128, u128, u128) {
    let take = share(min(left, total), cell, total);
    (sub(cell, take), sub(left, take), sub(total, cell))
}

/// One basis's (`StockSales.reduceRow`).
fn reduce_row(columns: Columns, b: &Baskets, left: u128, total: u128) -> (Baskets, u128, u128) {
    let mut b = *b;
    match columns {
        Columns::Ordinary => {
            let (cell, left, total) = reduce(b.passive.canada, left, total);
            b.passive.canada = cell;
            (b, left, total)
        }
        Columns::Foreign => {
            let (cell, left, total) = reduce(b.passive.resourced, left, total);
            b.passive.resourced = cell;
            let (cell, left, total) = reduce(b.general.canada, left, total);
            b.general.canada = cell;
            let (cell, left, total) = reduce(b.general.resourced, left, total);
            b.general.resourced = cell;
            (b, left, total)
        }
        Columns::Domestic => {
            let (cell, left, total) = reduce(b.passive.us, left, total);
            b.passive.us = cell;
            let (cell, left, total) = reduce(b.general.us, left, total);
            b.general.us = cell;
            (b, left, total)
        }
    }
}

/// What the bases from the `i`th on hold in the columns.
fn capacity_from(columns: Columns, basis: &Vec<Baskets>, i: usize) -> u128 {
    if i < basis.len() {
        capacity(columns, &basis[i]) + capacity_from(columns, basis, i + 1)
    } else {
        0
    }
}

/// `left` applied against the members' columns in proportion to them, and
/// what is left of it (`StockSales.reduceAcross`).
fn reduce_across(columns: Columns, basis: &Vec<Baskets>, mut left: u128) -> (Vec<Baskets>, u128) {
    let mut out = Vec::new();
    let mut i = 0;
    while i < basis.len() {
        let total = capacity_from(columns, basis, i);
        let row = reduce_row(columns, &basis[i], left, total);
        out.push(row.0);
        left = row.1;
        i += 1;
    }
    (out, left)
}

/// The members' bases after their sales' losses (`StockSales.allocate`).
pub fn allocate(members: &Vec<Placed>) -> Vec<Baskets> {
    let gross = gains_from(members, 0);
    let gains = gross.canada + gross.resourced + gross.us;
    let used = min(losses_from(members, 0), gains + LOSS_LIMIT);
    let admitted = PerSource {
        canada: sub(gross.canada, used),
        ..gross
    };
    let left = sub(used, gross.canada);
    let (basis, left) = reduce_across(Columns::Ordinary, &restore(members, admitted), left);
    let (basis, left) = reduce_across(Columns::Foreign, &basis, left);
    reduce_across(Columns::Domestic, &basis, left).0
}
