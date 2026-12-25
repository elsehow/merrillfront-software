//! A rate of an amount of cents, a currency's conversion, and a withdrawal's
//! withholding, each rounded once. `None` says a result is outside what a
//! `u64` of cents holds.

// Written for Charon and Aeneas to translate.
#![allow(clippy::question_mark)]

use crate::rounding::nearest;

/// Rates and the exchange rate are integers over this.
pub const RATE: u128 = 1_000_000_000_000;

pub(crate) fn to_u64(n: u128) -> Option<u64> {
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

/// `amount` times a rate.
pub(crate) fn part(amount: u64, rate: u64) -> Option<u64> {
    ratio(amount as u128 * rate as u128, RATE)
}

/// `cents` in the currency whose exchange rate is `rate`: cents divided by it.
pub fn convert(cents: u64, rate: u64) -> Option<u64> {
    ratio(cents as u128 * RATE, rate as u128)
}

/// What a gross withdrawal leaves after the withholding at `rate`.
pub(crate) fn net_of(gross: u64, rate: u64) -> Option<u64> {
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
