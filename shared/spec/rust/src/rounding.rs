//! Integral amounts at a decimal boundary. The caller supplies the common
//! scale for the weights and the divisor for a fractional cent.
#![allow(clippy::question_mark)]

/// Round a nonnegative ratio to the nearest integer, breaking ties to even.
pub fn nearest(n: u128, d: u128) -> Option<u128> {
    if d == 0 {
        return None;
    }
    let q = n / d;
    let r = n % d;
    let gap = d - r;
    if r > gap || (r == gap && q % 2 == 1) {
        q.checked_add(1)
    } else {
        Some(q)
    }
}

/// What one part of an order is paid, in cents: the part is worth `take`
/// and the parts before it `before`, each a numerator over `den` cents. The
/// order's value through the part is rounded to the nearest cent once, less
/// its value before the part rounded the same way, so the parts of one order
/// taken in turn add up to the order's value rounded once: what a broker pays
/// for one order. None when `den` is zero or a figure overflows.
pub fn part_cents(before: u128, take: u128, den: u128) -> Option<u128> {
    let Some(through) = before.checked_add(take) else {
        return None;
    };
    let Some(all) = nearest(through, den) else {
        return None;
    };
    let Some(earlier) = nearest(before, den) else {
        return None;
    };
    all.checked_sub(earlier)
}

fn sum(weights: &[u128]) -> Option<u128> {
    let mut total = 0u128;
    let mut i = 0;
    while i < weights.len() {
        let Some(next) = total.checked_add(weights[i]) else {
            return None;
        };
        total = next;
        i += 1;
    }
    Some(total)
}

/// Allocate whole cents by differences of successive cumulative floors.
/// Wide weights preserve exact relative marks even for fractional shares.
pub fn split(amount: u64, weights: &[u128]) -> Option<Vec<u64>> {
    let Some(total) = sum(weights) else {
        return None;
    };
    if total == 0 {
        return None;
    }
    allocate(amount, weights, total)
}

fn allocate(amount: u64, weights: &[u128], total: u128) -> Option<Vec<u64>> {
    let mut parts = Vec::new();
    let mut before = 0u128;
    let mut paid = 0u64;
    let mut j = 0;
    while j < weights.len() {
        let Some(end) = before.checked_add(weights[j]) else {
            return None;
        };
        let Some(product) = (amount as u128).checked_mul(end) else {
            return None;
        };
        let cumulative = (product / total) as u64;
        parts.push(cumulative - paid);
        paid = cumulative;
        before = end;
        j += 1;
    }
    Some(parts)
}

pub(crate) fn power10(exponent: u32) -> Option<u128> {
    let mut power = 1u128;
    let mut i = 0;
    while i < exponent {
        let Some(next) = power.checked_mul(10) else {
            return None;
        };
        power = next;
        i += 1;
    }
    Some(power)
}

/// Convert a decimal magnitude to units of 10^-places. Evidence that must
/// be exact (such as lot quantities) refuses a fractional unit. Prices may
/// round once, with ties to even.
pub fn units(magnitude: u128, scale: u32, places: u32, exact: bool) -> Option<u128> {
    if scale <= places {
        let Some(factor) = power10(places - scale) else {
            return None;
        };
        magnitude.checked_mul(factor)
    } else {
        let Some(divisor) = power10(scale - places) else {
            return None;
        };
        if !exact {
            nearest(magnitude, divisor)
        } else if magnitude % divisor == 0 {
            Some(magnitude / divisor)
        } else {
            None
        }
    }
}
