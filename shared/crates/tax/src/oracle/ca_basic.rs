//! CRA T1 General (2026) federal tax computation — naive transcription.
//! Brackets per ITA §117(2) post-Budget-2025 (14% lowest rate); BPA per
//! §118(1.1) with linear phaseout. Schedule from the vendored
//! data/tax/ca/brackets_2026.yaml.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;
use std::str::FromStr;

const LOWEST_RATE_2026: &str = "0.140";
const BPA_MAX_2026: i64 = 16_452;
const BPA_MIN_2026: i64 = 14_829;
const BPA_PHASEOUT_START_2026: i64 = 181_440;
const BPA_PHASEOUT_END_2026: i64 = 258_482;

pub fn ca_federal_tax_2026_naive(taxable_income: Currency<CAD>) -> Currency<CAD> {
    let taxable_income = taxable_income.amount();
    let gross = ca_federal_brackets_2026_naive(taxable_income);
    let bpa = ca_bpa_2026_naive(taxable_income);
    let credit = bpa * Decimal::from_str(LOWEST_RATE_2026).expect("compile-time decimal literal");
    // BPA is a non-refundable credit (ITA §118(1)); CRA T1 line 42000 net
    // federal tax floors at zero — the unused credit is not refunded.
    Currency::new((gross - credit).max(Decimal::ZERO))
}

fn ca_federal_brackets_2026_naive(taxable_income: Decimal) -> Decimal {
    if taxable_income <= Decimal::ZERO {
        return Decimal::ZERO;
    }
    let thresholds: [(Decimal, Decimal); 5] = [
        (
            Decimal::ZERO,
            Decimal::from_str("0.140").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(58_523, 0),
            Decimal::from_str("0.205").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(117_045, 0),
            Decimal::from_str("0.260").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(181_440, 0),
            Decimal::from_str("0.290").expect("compile-time decimal literal"),
        ),
        (
            Decimal::new(258_482, 0),
            Decimal::from_str("0.330").expect("compile-time decimal literal"),
        ),
    ];
    let mut tax = Decimal::ZERO;
    for i in 0..thresholds.len() {
        let (lower, rate) = thresholds[i];
        if taxable_income <= lower {
            break;
        }
        let upper = if i + 1 < thresholds.len() {
            thresholds[i + 1].0
        } else {
            taxable_income
        };
        let slice = std::cmp::min(taxable_income, upper) - lower;
        tax += slice * rate;
    }
    tax
}

fn ca_bpa_2026_naive(taxable_income: Decimal) -> Decimal {
    let max = Decimal::new(BPA_MAX_2026, 0);
    let min = Decimal::new(BPA_MIN_2026, 0);
    let start = Decimal::new(BPA_PHASEOUT_START_2026, 0);
    let end = Decimal::new(BPA_PHASEOUT_END_2026, 0);
    if taxable_income <= start {
        max
    } else if taxable_income >= end {
        min
    } else {
        let progress = (taxable_income - start) / (end - start);
        let reduction = (max - min) * progress;
        max - reduction
    }
}
