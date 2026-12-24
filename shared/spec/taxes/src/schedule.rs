//! Bracket schedules (`Law/Schedule.lean`), the arithmetic of a credit
//! (`Law/ForeignTax.lean`) and an amount carried to later years
//! (`Law/Carryover.lean`). A rate is millionths: 22% is 220000.

use crate::{div, min, sub};

/// A band of income taxed at one rate: the `width` cents above where the band
/// below it ends (`Band`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Band {
    pub width: u128,
    pub rate: u128,
}

/// Bands from the bottom up, then the rate on all income above the last
/// (`Schedule`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Schedule {
    pub bands: Vec<Band>,
    pub top: u128,
}

/// Refuses a schedule with a rate over 100%.
pub fn check(s: &Schedule) {
    let mut i = 0;
    while i < s.bands.len() {
        assert!(s.bands[i].rate <= 1000000);
        i += 1;
    }
    assert!(s.top <= 1000000);
}

/// Tax on `income` cents, exactly, in millionths of a cent, by the bands from
/// the `i`th up (`Schedule.owed`).
pub fn owed(bands: &Vec<Band>, i: usize, top: u128, income: u128) -> u128 {
    if i < bands.len() {
        let band = bands[i];
        band.rate * min(income, band.width) + owed(bands, i + 1, top, sub(income, band.width))
    } else {
        top * income
    }
}

/// The rate, in millionths, on the cent above `income`, by the bands from the
/// `i`th up (`rateAt`).
pub fn rate_at(bands: &Vec<Band>, i: usize, top: u128, income: u128) -> u128 {
    if i < bands.len() {
        let band = bands[i];
        if income < band.width {
            band.rate
        } else {
            rate_at(bands, i + 1, top, income - band.width)
        }
    } else {
        top
    }
}

/// Tax on `income` exactly, in millionths of a cent, by the whole schedule.
pub fn owed_all(s: &Schedule, income: u128) -> u128 {
    owed(&s.bands, 0, s.top, income)
}

/// Tax on `income` cents, rounded down to a whole cent (`Schedule.tax`).
pub fn tax(s: &Schedule, income: u128) -> u128 {
    owed_all(s, income) / 1000000
}

/// A flat rate on an amount, rounded down to a cent (`Rate.of`).
pub fn rate_of(rate: u128, amount: u128) -> u128 {
    rate * amount / 1000000
}

/// The part of `amount` that `part` of `whole` bears, rounded down to a cent
/// (`share`).
pub fn share(amount: u128, part: u128, whole: u128) -> u128 {
    div(amount * min(part, whole), whole)
}

/// A credit against `tax` for `paid` foreign tax on `part` of `whole` income
/// (`credit`).
pub fn credit(tax: u128, whole: u128, part: u128, paid: u128) -> u128 {
    min(paid, share(tax, part, whole))
}

/// Amounts carried from earlier years absorbed by a year's `room`, the
/// earliest year first: what is left of each year's, and of the room
/// (`absorb`).
pub fn absorb(room: u128, l: &Vec<u128>) -> (Vec<u128>, u128) {
    let mut left = Vec::new();
    let mut room = room;
    let mut i = 0;
    while i < l.len() {
        left.push(sub(l[i], room));
        room = sub(room, l[i]);
        i += 1;
    }
    (left, room)
}

/// A list without its first entry, with `last` after the rest
/// (`l.tail ++ [last]`).
pub fn shift(l: &Vec<u128>, last: u128) -> Vec<u128> {
    let mut out = Vec::new();
    let mut i = 1;
    while i < l.len() {
        out.push(l[i]);
        i += 1;
    }
    out.push(last);
    out
}

/// A list without its first entry (`l.tail`).
pub fn tail(l: &Vec<u128>) -> Vec<u128> {
    let mut out = Vec::new();
    let mut i = 1;
    while i < l.len() {
        out.push(l[i]);
        i += 1;
    }
    out
}

/// Two amounts absorbed by two rooms, shared or not (`absorbPair`).
pub fn absorb_pair(
    shared: bool,
    a: u128,
    b: u128,
    ra: u128,
    rb: u128,
) -> ((u128, u128), (u128, u128)) {
    if shared {
        (
            (sub(sub(a, ra), sub(rb, b)), sub(sub(b, rb), sub(ra, a))),
            (sub(sub(ra, a), sub(b, rb)), sub(sub(rb, b), sub(a, ra))),
        )
    } else {
        ((sub(a, ra), sub(b, rb)), (sub(ra, a), sub(rb, b)))
    }
}

/// Two lists absorbed year by year by two rooms (`absorbBoth`).
pub fn absorb_both(
    shared: bool,
    rooms: (u128, u128),
    a: &Vec<u128>,
    b: &Vec<u128>,
) -> ((Vec<u128>, Vec<u128>), (u128, u128)) {
    let mut left_a = Vec::new();
    let mut left_b = Vec::new();
    let mut rooms = rooms;
    let mut i = 0;
    while i < a.len() && i < b.len() {
        let (left, next) = absorb_pair(shared, a[i], b[i], rooms.0, rooms.1);
        left_a.push(left.0);
        left_b.push(left.1);
        rooms = next;
        i += 1;
    }
    ((left_a, left_b), rooms)
}

/// What a year does with amounts carried forward (`Forward.Moved`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moved {
    pub used: u128,
    pub expired: u128,
    pub added: u128,
}

/// A year of amounts carried forward (`Forward.year`): `room` uses what was
/// carried, then the year's own `added`, the earliest first.
pub fn forward_year(left: &Vec<u128>, room: u128, added: u128) -> (Vec<u128>, Moved) {
    let mut all = crate::copy_list(left);
    all.push(added);
    let (rest, unused) = absorb(room, &all);
    (
        tail(&rest),
        Moved {
            used: crate::sub(room, unused),
            expired: head(&rest),
            added,
        },
    )
}

/// A year of two lists of amounts carried forward, used by one room
/// (`Forward.both`): `room` uses what each carried and then each one's own
/// `added`, the earliest year first and, within a year, `a`'s before `b`'s.
pub fn forward_both(
    a: &Vec<u128>,
    b: &Vec<u128>,
    room: u128,
    added_a: u128,
    added_b: u128,
) -> ((Vec<u128>, Moved), (Vec<u128>, Moved)) {
    let mut all_a = crate::copy_list(a);
    all_a.push(added_a);
    let mut all_b = crate::copy_list(b);
    all_b.push(added_b);
    let ((rest_a, rest_b), _) = absorb_both(true, (room, 0), &all_a, &all_b);
    (
        (
            tail(&rest_a),
            Moved {
                used: crate::sub(crate::list_sum(&all_a, 0), crate::list_sum(&rest_a, 0)),
                expired: head(&rest_a),
                added: added_a,
            },
        ),
        (
            tail(&rest_b),
            Moved {
                used: crate::sub(crate::list_sum(&all_b, 0), crate::list_sum(&rest_b, 0)),
                expired: head(&rest_b),
                added: added_b,
            },
        ),
    )
}

/// The first entry of a list, or nothing (`l.headD 0`).
pub fn head(l: &Vec<u128>) -> u128 {
    if 0 < l.len() {
        l[0]
    } else {
        0
    }
}
