//! CPP, CPP2 and EI on wages (`Law/Canada/Payroll.lean`).

use crate::schedule::rate_of;
use crate::{min, sub};

/// CPP, CPP2 and EI (`Canada.Payroll`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payroll {
    pub exemption: u128,
    pub contributory: u128,
    pub additional: u128,
    pub insurable: u128,
    pub base: u128,
    pub first: u128,
    pub second: u128,
    pub ei: u128,
}

/// `Payroll.credited`: s. 118.7's base CPP contribution and EI premium.
pub fn credited(p: &Payroll, wages: u128, top_up: u128) -> u128 {
    let cpp = min(sub(wages, p.exemption), p.contributory);
    rate_of(p.base, cpp) + rate_of(p.ei, min(sub(wages, top_up), p.insurable))
}

/// The tax of `Payroll.enhanced`: s. 60(e.1)'s additional contributions, the
/// two in one rounding.
pub fn enhanced(p: &Payroll, wages: u128) -> u128 {
    let above = sub(wages, p.exemption);
    let first = min(above, p.contributory);
    let second = min(sub(above, p.contributory), p.additional);
    (p.first * first + p.second * second) / 1000000
}

/// What the person pays on wages: CPP, CPP2 and EI.
pub fn contributions(p: &Payroll, wages: u128, top_up: u128) -> u128 {
    credited(p, wages, top_up) + enhanced(p, wages)
}
