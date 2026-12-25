//! Unused foreign tax carried per member (`Law/US/Carryover.lean`): §904(c).

use crate::schedule::{absorb, absorb_both, absorb_pair, head, share, shift};
use crate::{min, sub};

/// Unused foreign tax carried, from the earliest year, and the room left in
/// the year before (`US.Carried`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carried {
    pub left: Vec<u128>,
    pub room: u128,
}

/// Nothing carried (`Carried.none`).
pub fn none_from() -> Carried {
    Carried {
        left: crate::zeros(10),
        room: 0,
    }
}

/// A copy of what is carried.
pub fn copy_carried(c: &Carried) -> Carried {
    Carried {
        left: crate::copy_list(&c.left),
        room: c.room,
    }
}

/// A year's limit and the foreign tax paid in it (`US.Year`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Year {
    pub limit: u128,
    pub paid: u128,
}

/// `Year.unused`.
pub fn unused(y: &Year) -> u128 {
    sub(y.paid, y.limit)
}

/// `Year.excess`.
pub fn excess(y: &Year) -> u128 {
    sub(y.limit, y.paid)
}

/// What a year did with carried tax (`US.Moved`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moved {
    pub unused: u128,
    pub absorbed: u128,
    pub back: u128,
    pub expired: u128,
}

/// One taxpayer's year (`Carried.year`).
pub fn carried_year(c: &Carried, y: &Year) -> (Carried, Moved) {
    let (left, room) = absorb(excess(y), &c.left);
    let u = unused(y);
    (
        Carried {
            left: shift(&left, sub(u, c.room)),
            room,
        },
        Moved {
            unused: u,
            absorbed: sub(excess(y), room),
            back: min(u, c.room),
            expired: head(&left),
        },
    )
}

/// Two spouses' limit, by their incomes (`US.limitShares`).
pub fn limit_shares(limit: u128, first: u128, second: u128) -> (u128, u128) {
    let s = share(limit, first, first + second);
    (s, sub(limit, s))
}

/// Two spouses' year on a joint return (`Carried.couple`).
pub fn couple(
    a: &Carried,
    b: &Carried,
    ya: &Year,
    yb: &Year,
) -> ((Carried, Carried), (Moved, Moved)) {
    let net = absorb_pair(unused(ya), unused(yb), excess(ya), excess(yb));
    let carried = absorb_both(net.1, &a.left, &b.left);
    let back = absorb_pair((net.0).0, (net.0).1, a.room, b.room);
    let left_a = &(carried.0).0;
    let left_b = &(carried.0).1;
    (
        (
            Carried {
                left: shift(left_a, (back.0).0),
                room: (carried.1).0,
            },
            Carried {
                left: shift(left_b, (back.0).1),
                room: (carried.1).1,
            },
        ),
        (
            Moved {
                unused: (net.0).0,
                absorbed: sub(crate::list_sum(&a.left, 0), crate::list_sum(left_a, 0)),
                back: sub((net.0).0, (back.0).0),
                expired: head(left_a),
            },
            Moved {
                unused: (net.0).1,
                absorbed: sub(crate::list_sum(&b.left, 0), crate::list_sum(left_b, 0)),
                back: sub((net.0).1, (back.0).1),
                expired: head(left_b),
            },
        ),
    )
}
