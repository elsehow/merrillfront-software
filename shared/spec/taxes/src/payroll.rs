//! What an employer deducts from each payment of ordinary pay: CPP and the
//! first additional contribution, CPP2 and EI, and the weekly EI benefit
//! (`Law/Canada/Deductions.lean`). A rate is millionths, an amount cents.

use crate::canada::{base_cpp, enhanced_schedule, premium, Payroll};
use crate::schedule::tax;
use crate::{div, max, min, sub};

/// To the nearest cent, a half cent to the higher, from millionths of a cent
/// (`Payroll.nearest`).
pub fn nearest(millionths: u128) -> u128 {
    (millionths + 500000) / 1000000
}

/// The basic exemption of one of `periods` equal pay periods in the year
/// (`Payroll.periodExemption`). With no periods it is nothing, as the
/// specification's division by nothing.
pub fn period_exemption(p: &Payroll, periods: u128) -> u128 {
    div(p.exemption, periods)
}

/// The year's pensionable ceiling (`Payroll.ceiling`).
pub fn ceiling(p: &Payroll) -> u128 {
    p.exemption + p.contributory
}

/// The year's maximum base and first additional contributions
/// (`Payroll.maxCpp`).
pub fn max_cpp(p: &Payroll) -> u128 {
    let top = ceiling(p);
    tax(&base_cpp(p), top) + tax(&enhanced_schedule(p), top)
}

/// The year's maximum second additional contribution (`Payroll.maxCpp2`).
pub fn max_cpp2(p: &Payroll) -> u128 {
    let top = ceiling(p);
    sub(
        tax(&enhanced_schedule(p), top + p.additional),
        tax(&enhanced_schedule(p), top),
    )
}

/// The premium payable on maximum insurable earnings (`Payroll.maxEi`).
pub fn max_ei(p: &Payroll) -> u128 {
    tax(&premium(p), p.insurable)
}

/// The base and first additional contributions deducted from a pay period's
/// ordinary pay, given what has been deducted so far (`Payroll.chequeCpp`).
pub fn cheque_cpp(p: &Payroll, periods: u128, pay: u128, deducted: u128) -> u128 {
    let over = sub(pay, period_exemption(p, periods));
    let due = if over == 0 {
        0
    } else {
        max(1, nearest((p.base + p.first) * over))
    };
    min(due, sub(max_cpp(p), deducted))
}

/// The second additional contribution on the part of a payment that takes
/// what has been paid in the year above the ceiling (`Payroll.chequeCpp2`).
pub fn cheque_cpp2(p: &Payroll, pay: u128, paid: u128, deducted: u128) -> u128 {
    let over = sub(paid + pay, max(paid, ceiling(p)));
    min(nearest(p.second * over), sub(max_cpp2(p), deducted))
}

/// The premium deducted from insurable earnings (`Payroll.chequeEi`).
pub fn cheque_ei(p: &Payroll, insurable: u128, deducted: u128) -> u128 {
    let due = if insurable == 0 {
        0
    } else {
        max(1, nearest(p.ei * insurable))
    };
    min(due, sub(max_ei(p), deducted))
}

/// What one employer has paid and deducted so far in a year
/// (`Payroll.Sofar`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sofar {
    pub paid: u128,
    pub cpp: u128,
    pub cpp2: u128,
    pub ei: u128,
}

/// One payment of ordinary pay (`Payroll.pay`).
pub fn pay(p: &Payroll, periods: u128, s: &Sofar, amount: u128) -> Sofar {
    Sofar {
        paid: s.paid + amount,
        cpp: s.cpp + cheque_cpp(p, periods, amount, s.cpp),
        cpp2: s.cpp2 + cheque_cpp2(p, amount, s.paid, s.cpp2),
        ei: s.ei + cheque_ei(p, amount, s.ei),
    }
}

/// The weekly benefit on level pay of `annual` cents a year, in whole dollars
/// (`Payroll.weeklyBenefit`); `replacement` is millionths.
pub fn weekly_benefit(p: &Payroll, replacement: u128, annual: u128) -> u128 {
    (replacement * min(annual, p.insurable) + 2600000000) / 5200000000
}
