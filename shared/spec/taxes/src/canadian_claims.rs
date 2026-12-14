//! Bounded Canadian assessments with explicit evidence supplied by the caller.

use crate::canada::{self, Income, Part, Payroll};
use crate::schedule::{credit, owed_all, rate_of, share, tax};
use crate::{min, sub};

/// Federal tax before credits on an estate's retained ordinary investment income.
pub fn estate_tax(federal: &Part, income: &Income, graduated: bool) -> (u128, u128) {
    let taxable = income.interest + canada::capital(income);
    let federal_tax = if graduated {
        tax(&federal.schedule, taxable)
    } else {
        rate_of(federal.schedule.top, taxable)
    };
    (taxable, federal_tax)
}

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

/// One country's federal credit and BC credit on its remaining paid tax.
pub fn country_credit(
    federal: u128,
    provincial: u128,
    taxable: u128,
    income: u128,
    paid: u128,
) -> (u128, u128) {
    let federal_credit = credit(federal, taxable, income, paid);
    let bc_credit = credit(provincial, taxable, income, sub(paid, federal_credit));
    (federal_credit, bc_credit)
}

/// The deemed RRSP inclusion and the deduction allowed on the claim.
pub fn rrsp_death(
    value: u128,
    matured_partner_interest: u128,
    qualifying: u128,
    remaining: u128,
    paid: u128,
    requested: u128,
) -> (u128, u128) {
    let benefit = sub(value, matured_partner_interest);
    let deduction = min(
        benefit,
        min(requested, share(qualifying, value, remaining + paid)),
    );
    (sub(benefit, deduction), deduction)
}

/// Capital and other deductions on the preceding and final returns. The
/// caller checks that the two elected claims fit the same remaining pool.
pub fn death_loss_deductions(
    preceding: u128,
    final_claim: u128,
    preceding_capital: u128,
    final_capital: u128,
    gains_deductions: u128,
) -> ((u128, u128), (u128, u128)) {
    let preceding_used = min(preceding, preceding_capital);
    let final_used = min(final_claim, final_capital);
    let preceding_excess = sub(preceding, preceding_used);
    let final_excess = sub(final_claim, final_used);
    (
        (preceding_used, sub(preceding_excess, gains_deductions)),
        (
            final_used,
            sub(final_excess, sub(gains_deductions, preceding_excess)),
        ),
    )
}
