//! The US's figures for a year, by filing (`Law/US/Rates.lean`).

use crate::schedule::{check, Schedule};

/// How a US return is filed (`US.Filing`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Filing {
    Joint,
    Other,
}

/// Something for each filing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PerFiling<T> {
    pub joint: T,
    pub other: T,
}

/// What `x` holds for `f`.
pub fn filed<T>(x: &PerFiling<T>, f: Filing) -> &T {
    match f {
        Filing::Joint => &x.joint,
        Filing::Other => &x.other,
    }
}

/// §55(d)(1), (2) for one filing (`US.Exemption`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exemption {
    pub amount: u128,
    pub phase_out_from: u128,
}

/// The US's figures for a tax year (`US.Rates`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Figures {
    pub ordinary: PerFiling<Schedule>,
    pub capital_gains: PerFiling<Schedule>,
    pub basic_deduction: PerFiling<u128>,
    pub aged_deduction: PerFiling<u128>,
    pub senior: u128,
    pub exemption: PerFiling<Exemption>,
    pub phase_out: u128,
    pub minimum: Schedule,
}

fn check_filings(x: &PerFiling<Schedule>) {
    check(&x.joint);
    check(&x.other);
}

/// Refuses figures with a rate over 100%.
pub fn check_figures(y: &Figures) {
    check_filings(&y.ordinary);
    check_filings(&y.capital_gains);
    check(&y.minimum);
    assert!(y.phase_out <= 1000000);
}
