//! `RmdRrifSequencer` — statutory mandatory distributions.
//!
//! US: IRC § 401(a)(9) Required Minimum Distributions starting at
//! age 73 (post-SECURE 2.0). Annual amount = prior-year-Dec-31
//! balance / Uniform Lifetime Table divisor (Treasury Reg
//! § 1.401(a)(9)-9).
//!
//! CA: ITA § 146.3 Registered Retirement Income Fund minimum
//! withdrawal starting end of year owner turns 71. Annual minimum =
//! prior-year balance × age-based percentage from CRA schedule
//! (Regulation 7308(4) of the Income Tax Regulations).

use domain::currency::{CAD, Currency, USD};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromStr;

/// US Required Minimum Distribution per IRC § 401(a)(9).
/// SECURE 2.0 raised the RBD age from 72 to 73 effective 2023.
/// Returns 0 for ages below 73.
///
/// Uniform Lifetime Table divisors per Treasury Reg § 1.401(a)(9)-9
/// (in effect since 2022; based on 2012 mortality tables).
pub fn us_rmd_required(age: u32, prior_year_balance: Currency<USD>) -> Currency<USD> {
    if age < 73 {
        return Currency::zero();
    }
    let divisor = uniform_lifetime_divisor(age);
    if divisor <= Decimal::ZERO {
        return prior_year_balance; // age past table: full distribution
    }
    // No `Currency / Decimal` impl: the divisor is a dimensionless table
    // value, so drop to Decimal for the division and re-wrap. Exact same
    // value as the old `prior_year_balance / divisor`.
    Currency::<USD>::new(prior_year_balance.amount() / divisor)
}

/// CA RRIF minimum withdrawal per ITA § 146.3 + Regulation 7308(4).
/// Returns 0 for ages below 71 (RRSP must convert to RRIF by end of
/// year owner turns 71).
pub fn ca_rrif_minimum(age: u32, prior_year_balance: Currency<CAD>) -> Currency<CAD> {
    if age < 71 {
        return Currency::zero();
    }
    let pct = rrif_minimum_pct(age);
    // `Currency<C> * Decimal -> Currency<C>` (pct is a dimensionless rate).
    prior_year_balance * pct
}

/// IRS Uniform Lifetime Table (Treasury Reg § 1.401(a)(9)-9, post-2020 update).
/// Returns divisor for ages 73-120. Ages above 120 use the age-120 divisor.
///
/// Stays `Decimal`: a dimensionless table divisor (intermediate math), not money.
fn uniform_lifetime_divisor(age: u32) -> Decimal {
    let divisor = match age {
        72 => "27.4", // not used (under-73 returns 0) but included for cross-check
        73 => "26.5",
        74 => "25.5",
        75 => "24.6",
        76 => "23.7",
        77 => "22.9",
        78 => "22.0",
        79 => "21.1",
        80 => "20.2",
        81 => "19.4",
        82 => "18.5",
        83 => "17.7",
        84 => "16.8",
        85 => "16.0",
        86 => "15.2",
        87 => "14.4",
        88 => "13.7",
        89 => "12.9",
        90 => "12.2",
        91 => "11.5",
        92 => "10.8",
        93 => "10.1",
        94 => "9.5",
        95 => "8.9",
        96 => "8.4",
        97 => "7.8",
        98 => "7.3",
        99 => "6.8",
        100 => "6.4",
        101 => "6.0",
        102 => "5.6",
        103 => "5.2",
        104 => "4.9",
        105 => "4.6",
        106 => "4.3",
        107 => "4.1",
        108 => "3.9",
        109 => "3.7",
        110 => "3.5",
        111 => "3.4",
        112 => "3.3",
        113 => "3.1",
        114 => "3.0",
        115 => "2.9",
        116 => "2.8",
        117 => "2.7",
        118 => "2.5",
        119 => "2.3",
        120.. => "2.0",
        _ => "0.0", // under-73 case (caller guards)
    };
    Decimal::from_str(divisor).expect("compile-time decimal literal")
}

/// CRA RRIF minimum withdrawal percentage. Regulation 7308(4) of the
/// Income Tax Regulations (Canada). Returns 0 for ages < 71.
/// Ages 95+ are capped at 20%.
///
/// Stays `Decimal`: a dimensionless table percentage (intermediate math), not money.
fn rrif_minimum_pct(age: u32) -> Decimal {
    let pct = match age {
        71 => "0.0528",
        72 => "0.0540",
        73 => "0.0553",
        74 => "0.0567",
        75 => "0.0582",
        76 => "0.0598",
        77 => "0.0617",
        78 => "0.0636",
        79 => "0.0658",
        80 => "0.0682",
        81 => "0.0708",
        82 => "0.0738",
        83 => "0.0771",
        84 => "0.0808",
        85 => "0.0851",
        86 => "0.0899",
        87 => "0.0955",
        88 => "0.1021",
        89 => "0.1099",
        90 => "0.1192",
        91 => "0.1306",
        92 => "0.1449",
        93 => "0.1634",
        94 => "0.1879",
        95.. => "0.2000", // capped
        _ => "0.0",
    };
    Decimal::from_str(pct).expect("compile-time decimal literal")
}
