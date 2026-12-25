//! RRSP deductions (`Law/Canada/Registered.lean`): ITA s. 146(5).

use crate::schedule::rate_of;
use crate::{min, sub};

/// The room a year's earned income adds (`Canada.newRoom`).
pub fn new_room(dollar_limit: u128, earned: u128, adjustment: u128) -> u128 {
    sub(min(rate_of(180000, earned), dollar_limit), adjustment)
}

/// The RRSP deduction (`Canada.deduction`).
pub fn deduction(claim: u128, premiums: u128, limit: u128) -> u128 {
    min(claim, min(premiums, limit))
}
