//! The foreign tax credit and deduction (`Law/Canada/ForeignTaxCredit.lean`):
//! ITA ss. 20(11), 38(a), 126.

use crate::schedule::rate_of;
use crate::{sub, Kind};

/// Whether a kind is income from property (`Canada.fromProperty`).
fn from_property(k: Kind) -> bool {
    match k {
        Kind::Interest => true,
        Kind::Dividends => true,
        _ => false,
    }
}

/// s. 38(a): half a gain (`Canada.taxableCapitalGain`).
pub fn taxable_capital_gain(gain: u128) -> u128 {
    gain / 2
}

/// 15% (`Canada.fifteen`).
pub const FIFTEEN: u128 = 150000;

/// s. 20(11)'s deduction (`Canada.overFifteen`).
pub fn over_fifteen(k: Kind, income: u128, paid: u128) -> u128 {
    if from_property(k) {
        sub(paid, rate_of(FIFTEEN, income))
    } else {
        0
    }
}

/// `Canada.nonBusinessIncomeTax`.
pub fn non_business_income_tax(k: Kind, income: u128, paid: u128) -> u128 {
    sub(paid, over_fifteen(k, income, paid))
}
