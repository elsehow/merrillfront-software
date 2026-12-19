//! The checks of an order review that guarantee a basket's sales and
//! purchases, in integers. `../Merrillfront/Household/BrokerBasketCheck.lean`
//! proves that when a check accepts, the property holds. The caller supplies
//! the conversion of shares to units, the barred securities, the loss days
//! and the window.
//!
//! Neither check can panic or overflow, whatever it is given: every index is
//! tested against its length first, a remainder is taken only by a unit that
//! is not zero, and a day is subtracted only from a later or equal day.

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
