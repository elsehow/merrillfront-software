//! Tax and CPP on self-employment earnings, for the reserve kept before a year is filed.

use crate::canada::{self, Part, Payroll};
use crate::schedule::owed_all;
use crate::sub;

/// Original and additional CPP contributions for someone with no wages.
/// Double before rounding to cents.
pub fn self_employed_cpp(payroll: &Payroll, earnings: u128) -> (u128, u128) {
    let base = owed_all(&canada::base_cpp(payroll), earnings);
    let additional = owed_all(&canada::enhanced_schedule(payroll), earnings);
    (2 * base / 1_000_000, 2 * additional / 1_000_000)
}

/// The contribution, income deduction, and non-refundable credit base.
pub fn self_employed_cpp_split(original: u128, additional: u128) -> (u128, u128, u128) {
    let contribution = original + additional;
    let deduction = original / 2 + additional;
    (contribution, deduction, sub(contribution, deduction))
}

/// Regular tax on a domestic return within this assessment's scope.
/// The caller checks that the return has no gifts or dividend credits and has
/// no applicable minimum tax or minimum tax carryover.
pub fn domestic_regular(
    rates: &canada::Rates,
    filed: &canada::Return,
    part: &Part,
    taxable: u128,
    cpp_credit_base: u128,
) -> u128 {
    let amounts = canada::amounts(rates, filed, part) + cpp_credit_base;
    sub(
        canada::regular_tax(part, taxable, amounts, 0, 0),
        canada::reduction(rates, filed, part),
    )
}
