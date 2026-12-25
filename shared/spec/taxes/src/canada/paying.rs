//! What the next year's instalments read (`Law/Canada/Paying.lean`): ITA
//! s. 156.1.

use crate::canada::income_tax::Rates;
use crate::sub;

/// s. 156.1(1)(b): net tax owing (`Canada.netTaxOwing`).
pub fn net_tax_owing(payable: u128, withheld: u128) -> u128 {
    sub(payable, withheld)
}

/// s. 156.1(2)(b): no instalments, from the net tax owing of the two years
/// before (`Canada.exempt`).
pub fn exempt(r: &Rates, prior: u128, second: u128) -> bool {
    prior <= r.instalment_threshold && second <= r.instalment_threshold
}
