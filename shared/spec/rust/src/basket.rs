//! The checks of an order review that guarantee a basket's sales and
//! purchases, in integers. `../Merrillfront/Household/BrokerBasketCheck.lean`
//! proves that when a check accepts, the property holds. The caller supplies
//! the conversion of shares to units, the barred securities, the loss days
//! and the window.
//!
//! No check can panic or overflow, whatever it is given: every index is
//! tested against its length first, a remainder is taken only by a unit that
//! is not zero, and a day is subtracted only from a later or equal day.
//!
//! The same file holds the check of the sales that are at a loss
//! (`check_losses`, proved in `../Merrillfront/Household/BrokerLossCheck.lean`)
//! and the distance stock ends outside its band (`outside`, `band_shortfall`,
//! proved in `../Merrillfront/Household/BrokerBandMeasure.lean`).

/// A sale of part or all of one lot, in share units.
#[derive(Clone, Copy)]
pub struct Sold {
    pub lot: usize,
    pub units: u64,
}

/// A realized loss on a security, on a day (a day number).
#[derive(Clone, Copy)]
pub struct Loss {
    pub security: usize,
    pub day: u64,
}

/// Whether one of the first `end` entries is `x`. `end` is at most the length.
fn occurs(xs: &[usize], x: usize, end: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < end {
        if xs[j] == x {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether one of the first `end` sales names `lot`. `end` is at most the length.
fn named_before(sales: &[Sold], lot: usize, end: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < end {
        if sales[j].lot == lot {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether some sale names lot `k` and sells `held` units, all of it.
fn sold_in_full(sales: &[Sold], k: usize, held: u64) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < sales.len() {
        if sales[j].lot == k && sales[j].units == held {
            found = true;
        }
        j += 1;
    }
    found
}

/// The position of the first sale that sells part of a share of a lot of
/// `security`, or the number of sales when there is none. Every sale names a
/// lot below the length of `of`, and `unit` is not zero.
fn first_partial(sales: &[Sold], of: &[usize], unit: u64, security: usize) -> usize {
    let mut j = 0;
    while j < sales.len() {
        if of[sales[j].lot] == security && sales[j].units % unit != 0 {
            return j;
        }
        j += 1;
    }
    sales.len()
}

/// Lot `k` holds `held[k]` share units of security `of[k]`; `unit` is one share.
/// Returns (0, 0) when every sale is admissible, otherwise (reason, index of the
/// sale that is not):
/// 1 the sale names no lot (or `of` and `held` differ in length, or `unit` is 0:
///   index 0);
/// 2 its lot is named by an earlier sale;
/// 3 it sells nothing, or more than the lot holds;
/// 4 it sells part of a share while some lot of the same security is not sold in
///   full.
///
/// Reasons 1 to 3 are found first, in the order of the sales; reason 4 only when
/// every sale passes them, and then at the first sale that sells part of a share
/// of a security that has a lot not sold in full.
pub fn check_sales(held: &[u64], of: &[usize], unit: u64, sales: &[Sold]) -> (u8, usize) {
    if of.len() != held.len() || unit == 0 {
        return (1, 0);
    }
    let mut i = 0;
    while i < sales.len() {
        let lot = sales[i].lot;
        if lot >= held.len() {
            return (1, i);
        }
        if named_before(sales, lot, i) {
            return (2, i);
        }
        if sales[i].units == 0 || sales[i].units > held[lot] {
            return (3, i);
        }
        i += 1;
    }
    let mut first = sales.len();
    let mut k = 0;
    while k < held.len() {
        if !sold_in_full(sales, k, held[k]) {
            let j = first_partial(sales, of, unit, of[k]);
            if j < first {
                first = j;
            }
        }
        k += 1;
    }
    if first < sales.len() {
        return (4, first);
    }
    (0, 0)
}

/// Whether a loss on `security` was realized on a day `d` with `d <= today` and
/// `today - d <= window`.
fn lost_within(losses: &[Loss], security: usize, today: u64, window: u64) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < losses.len() {
        if losses[j].security == security
            && losses[j].day <= today
            && today - losses[j].day <= window
        {
            found = true;
        }
        j += 1;
    }
    found
}

/// Returns (0, 0) when every purchase is admissible, otherwise (reason, index of
/// the first that is not):
/// 1 its security is barred;
/// 2 a loss on it was realized on a day `d` with `d <= today` and
///   `today - d <= window`;
/// 3 an earlier purchase is of the same security.
pub fn check_buys(
    bought: &[usize],
    barred: &[usize],
    losses: &[Loss],
    today: u64,
    window: u64,
) -> (u8, usize) {
    let mut i = 0;
    while i < bought.len() {
        let security = bought[i];
        if occurs(barred, security, barred.len()) {
            return (1, i);
        }
        if lost_within(losses, security, today, window) {
            return (2, i);
        }
        if occurs(bought, security, i) {
            return (3, i);
        }
        i += 1;
    }
    (0, 0)
}

/// One sale, in cents, as the booking gives it. The US loss compares `gross`
/// with `commission + cost`. The Canadian result, when there is one
/// (`canadian`), compares the proceeds after commission with each of the three
/// Canadian costs; those proceeds are below zero when `ca_negative`, and
/// otherwise `ca_proceeds`.
#[derive(Clone, Copy)]
pub struct Sale {
    pub lot: usize,
    pub gross: u64,
    pub commission: u64,
    pub cost: u64,
    pub canadian: bool,
    pub ca_negative: bool,
    pub ca_proceeds: u64,
    pub ca_cost0: u64,
    pub ca_cost1: u64,
    pub ca_cost2: u64,
}

/// A held lot: its security, its Canadian pool and the day it was acquired. A
/// lot with no pool gets a pool that no other lot or purchase has.
#[derive(Clone, Copy)]
pub struct HeldLot {
    pub security: usize,
    pub pool: usize,
    pub day: u64,
}

/// A purchase: its security and its Canadian pool.
#[derive(Clone, Copy)]
pub struct Bought {
    pub security: usize,
    pub pool: usize,
}

/// A loss on security `a` is barred by a recent acquisition or a purchase of
/// security `b`.
#[derive(Clone, Copy)]
pub struct Related {
    pub a: usize,
    pub b: usize,
}

/// Whether the sale is at a loss in US dollars: `gross < commission + cost`,
/// without the sum.
fn us_loss(s: Sale) -> bool {
    s.gross < s.commission || s.gross - s.commission < s.cost
}

/// Whether the sale has a Canadian result that is a loss: proceeds below one
/// of the three costs.
fn ca_loss(s: Sale) -> bool {
    s.canadian
        && (s.ca_negative
            || s.ca_proceeds < s.ca_cost0
            || s.ca_proceeds < s.ca_cost1
            || s.ca_proceeds < s.ca_cost2)
}

/// The days before and after a sale within which an acquisition replaces it:
/// IRC §1091(a) and ITA s. 54 "superficial loss" both say 30
/// (`Law/US/WashSale.lean`, `Law/Canada/SuperficialLoss.lean`).
pub const REPLACEMENT_DAYS: u64 = 30;

/// The window the order review's loss check uses: the statutory days and one
/// spare day.
pub const SCREENING_DAYS: u64 = REPLACEMENT_DAYS + 1;

/// Whether `day` is at most `window` days from `today`, before or after.
pub fn near(day: u64, today: u64, window: u64) -> bool {
    if day <= today {
        today - day <= window
    } else {
        day - today <= window
    }
}

/// Whether purchase `b` bars a loss on `security`, whose Canadian pool is
/// `pool` when `ca` is set: it is of the security, or of the pool.
fn bars_purchase(b: Bought, security: usize, pool: usize, ca: bool) -> bool {
    b.security == security || (ca && b.pool == pool)
}

/// Whether some purchase bars the loss.
fn bought_bars(buys: &[Bought], security: usize, pool: usize, ca: bool) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < buys.len() {
        if bars_purchase(buys[j], security, pool, ca) {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether `security` is related to `other`.
fn is_related(related: &[Related], security: usize, other: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < related.len() {
        if related[j].a == security && related[j].b == other {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether some purchase is of a security related to `security`: a listed pair
/// has `security` as `a` and the purchase's security as `b`.
fn bought_related(buys: &[Bought], related: &[Related], security: usize) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < buys.len() {
        if is_related(related, security, buys[j].security) {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether the lot `l`, acquired within the window, bars a loss on `security`:
/// it is of the security, of a related security, or of the pool when `ca` is set.
fn lot_bars(
    l: HeldLot,
    related: &[Related],
    security: usize,
    pool: usize,
    ca: bool,
    today: u64,
    window: u64,
) -> bool {
    near(l.day, today, window)
        && (l.security == security
            || is_related(related, security, l.security)
            || (ca && l.pool == pool))
}

/// Whether some lot bars the loss.
fn held_bars(
    lots: &[HeldLot],
    related: &[Related],
    security: usize,
    pool: usize,
    ca: bool,
    today: u64,
    window: u64,
) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < lots.len() {
        if lot_bars(lots[j], related, security, pool, ca, today, window) {
            found = true;
        }
        j += 1;
    }
    found
}

/// Whether a loss on `lot` is barred, in Canada too when `ca` is set: by a
/// purchase, or by one of `lots` acquired near `today` (reasons 2 and 3 of
/// `check_losses`).
pub fn bars(
    lot: HeldLot,
    ca: bool,
    lots: &[HeldLot],
    buys: &[Bought],
    related: &[Related],
    today: u64,
    window: u64,
) -> bool {
    bought_bars(buys, lot.security, lot.pool, ca)
        || bought_related(buys, related, lot.security)
        || held_bars(lots, related, lot.security, lot.pool, ca, today, window)
}

/// Returns (0, 0) when every sale is admissible, otherwise (reason, index of the
/// first sale that is not):
/// 1 the sale names no lot (index of the sale);
/// 2 it is at a loss and a purchase is of its security, of a security related to
///   it, or, for a Canadian loss, of its pool;
/// 3 it is at a loss and a lot acquired within `window` days of `today` (before
///   or after) is of its security, of a security related to it, or, for a
///   Canadian loss, of its pool.
///
/// A sale is at a loss when `gross < commission + cost`, or when it has a
/// Canadian result below one of its three costs. The pool counts only for a
/// Canadian loss, so a US-only loss ignores it. The lots include the sold lot.
pub fn check_losses(
    sales: &[Sale],
    lots: &[HeldLot],
    buys: &[Bought],
    related: &[Related],
    today: u64,
    window: u64,
) -> (u8, usize) {
    let mut i = 0;
    while i < sales.len() {
        let s = sales[i];
        if s.lot >= lots.len() {
            return (1, i);
        }
        let ca = ca_loss(s);
        if us_loss(s) || ca {
            let lot = lots[s.lot];
            if bought_bars(buys, lot.security, lot.pool, ca)
                || bought_related(buys, related, lot.security)
            {
                return (2, i);
            }
            if held_bars(lots, related, lot.security, lot.pool, ca, today, window) {
                return (3, i);
            }
        }
        i += 1;
    }
    (0, 0)
}

/// One million: the bounds of a band are millionths of the household.
pub const MILLION: u32 = 1_000_000;

/// `x * m` without overflow.
fn scaled(x: u64, m: u32) -> u128 {
    x as u128 * m as u128
}

/// How far `stock` lies outside the band from `lower` to `upper` millionths of
/// `household`, in the unit of both amounts: 0 when inside; below, the least
/// amount to add to be inside; above, the least to remove.
///
/// An `upper` over one million is read as one million, and a `lower` over the
/// upper bound as the upper bound. For `lower <= upper <= 1_000_000` nothing is
/// changed. Never panics or overflows.
// The distance is written out, as `(x + 999_999) / 1_000_000`, as the proofs read it.
#[allow(clippy::manual_div_ceil)]
pub fn outside(household: u64, stock: u64, lower: u32, upper: u32) -> u64 {
    let up = if upper > MILLION { MILLION } else { upper };
    let lo = if lower > up { up } else { lower };
    let low = scaled(household, lo);
    let high = scaled(household, up);
    let have = scaled(stock, MILLION);
    if have < low {
        ((low - have + 999_999) / 1_000_000) as u64
    } else if have > high {
        ((have - high + 999_999) / 1_000_000) as u64
    } else {
        0
    }
}

/// Whether `stock` lies below the lower bound or above the upper bound, both
/// millionths of `household`, as the raw products compare.
fn beyond(household: u64, stock: u64, lower: u32, upper: u32) -> bool {
    scaled(stock, MILLION) < scaled(household, lower)
        || scaled(household, upper) < scaled(stock, MILLION)
}

/// The distance `closing` lies outside the band that applies after trading:
/// the destinations when `opening` lies outside the triggers (below the lower
/// one or above the upper one), the triggers otherwise. Bounds are millionths of
/// `household`; see `outside` for a bound that is out of order or over one
/// million.
pub fn band_shortfall(
    household: u64,
    opening: u64,
    closing: u64,
    lower_trigger: u32,
    lower_destination: u32,
    upper_destination: u32,
    upper_trigger: u32,
) -> u64 {
    if beyond(household, opening, lower_trigger, upper_trigger) {
        outside(household, closing, lower_destination, upper_destination)
    } else {
        outside(household, closing, lower_trigger, upper_trigger)
    }
}
