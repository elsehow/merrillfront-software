//! A year's figures for the proved engine (`us::Figures`, `canada::Rates`),
//! in whole cents and millionths, from production's vendored 2026 data, with
//! what the data does not carry taken from the specification's 2026 treatment
//! (`Law/US/Rates.lean`, `Law/Canada/Rates.lean`; transcribed in
//! `spec/taxes/tests/examples.rs`).
//!
//! The engine has one unit of account. Production's runs settle in US
//! dollars, so every Canadian dollar figure is converted at the year's
//! exchange rate: a schedule's tax is homogeneous in its thresholds and the
//! income it taxes, so Canadian tax on US-dollar income under converted
//! thresholds is the Canadian-dollar tax, converted, up to a cent's rounding.
//! Indexed dollar figures are multiplied by each country's table index;
//! figures the statute fixes in nominal dollars are not.

use super::EngineError;
use crate::numeraire::TableIndices;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::sync::OnceLock;
use taxes::canada::{self, Fraction, Part, Payroll, Tapered};
use taxes::schedule::{Band, Schedule};
use taxes::us::{Exemption, Figures, Limits, PerFiling};

/// The only tax year production vendors data for. Its figures are projected
/// to the simulated year subject to enacted end dates (US.Rates.inForce).
pub const YEAR: i32 = 2026;

/// Whole cents of `dollars`, rounded to the nearest cent; nothing below zero.
pub fn cents(dollars: Decimal) -> u128 {
    (dollars * Decimal::ONE_HUNDRED)
        .round()
        .max(Decimal::ZERO)
        .to_u128()
        .unwrap_or(0)
}

/// Signed whole cents of `dollars`, rounded to the nearest cent.
pub fn signed_cents(dollars: Decimal) -> i128 {
    (dollars * Decimal::ONE_HUNDRED)
        .round()
        .to_i128()
        .unwrap_or(0)
}

/// Dollars of `cents`.
pub fn dollars(cents: u128) -> Decimal {
    Decimal::from_i128_with_scale(cents as i128, 2)
}

/// Translate whole cents using a positive target-per-source quote, or
/// its inverse. Neither the rate nor the reciprocal is rounded first.
pub fn translate_cents(amount: u128, rate: Decimal, inverse: bool) -> Option<u128> {
    let (num, den) = quote_terms(rate, inverse)?;
    if let (Ok(a), Ok(n), Ok(d)) = (
        u64::try_from(amount),
        u32::try_from(num),
        u32::try_from(den),
    ) {
        return taxes::currency::convert(a, n, d);
    }
    ((num_bigint::BigUint::from(amount) * num + den / 2) / den)
        .try_into()
        .ok()
}

/// The spendable whole cents from a sale. Both sides of an exchange
/// round down, so a reciprocal trade cannot earn a rounding gain.
pub fn exchange_cents(amount: u64, rate: Decimal, inverse: bool) -> Option<u128> {
    let (num, den) = quote_terms(rate, inverse)?;
    if let (Ok(n), Ok(d)) = (u64::try_from(num), u64::try_from(den)) {
        if let Some(proceeds) = books::exchange_proceeds(amount, n, d) {
            return Some(proceeds.into());
        }
    }
    // Retain every digit of quotes and proceeds wider than the cents books.
    ((num_bigint::BigUint::from(amount) * num) / den)
        .try_into()
        .ok()
}

fn quote_terms(rate: Decimal, inverse: bool) -> Option<(u128, u128)> {
    if rate <= Decimal::ZERO {
        return None;
    }
    let rate = rate.normalize();
    let num = rate.mantissa() as u128;
    let den = 10_u128.pow(rate.scale());
    Some(if inverse { (den, num) } else { (num, den) })
}

/// A rate in millionths. Every rate production ships is a whole number of
/// millionths; one that is not is refused.
fn millionths(rate: Decimal) -> Result<u128, EngineError> {
    let m = rate * Decimal::from(1_000_000);
    if m.fract() != Decimal::ZERO || m < Decimal::ZERO || m > Decimal::from(1_000_000) {
        return Err(EngineError::Rate(rate));
    }
    Ok(m.to_u128().unwrap_or(0))
}

/// Production's brackets (thresholds from zero, each with its marginal rate)
/// as the engine's schedule: each threshold scaled by `scale` and rounded to
/// a cent, so the bands' widths add up to the scaled thresholds exactly.
fn schedule(brackets: &[(Decimal, Decimal)], scale: Decimal) -> Result<Schedule, EngineError> {
    let mut bands = Vec::new();
    for pair in brackets.windows(2) {
        let (from, rate) = pair[0];
        let (to, _) = pair[1];
        bands.push(Band {
            width: cents(to * scale) - cents(from * scale),
            rate: millionths(rate)?,
        });
    }
    let top = match brackets.last() {
        Some((_, rate)) => millionths(*rate)?,
        None => 0,
    };
    Ok(Schedule { bands, top })
}

fn pct(percent: u128) -> u128 {
    percent * 10_000
}

/// A schedule given in the specification's own cents.
fn spec_schedule(widths: &[(u128, u128)], top: u128, scale: Decimal) -> Schedule {
    let mut bands = Vec::new();
    let mut at = 0u128;
    for &(width, rate) in widths {
        bands.push(Band {
            width: scaled(at + width, scale) - scaled(at, scale),
            rate,
        });
        at += width;
    }
    Schedule { bands, top }
}

/// The specification's cents, scaled and rounded to a cent.
fn scaled(cents_2026: u128, scale: Decimal) -> u128 {
    if scale == Decimal::ONE {
        return cents_2026;
    }
    cents(dollars(cents_2026) * scale)
}

fn yaml_i64(v: &serde_yaml::Value, what: &str) -> Result<Decimal, EngineError> {
    v.as_i64()
        .map(Decimal::from)
        .ok_or_else(|| EngineError::Data(what.into()))
}

fn yaml_f64(v: &serde_yaml::Value, what: &str) -> Result<Decimal, EngineError> {
    v.as_f64()
        .and_then(|f| Decimal::try_from(f).ok())
        .map(|d| d.normalize())
        .ok_or_else(|| EngineError::Data(what.into()))
}

// Keep only the published tables, never household inputs or outcomes.
// Failed reads propagate to the caller and leave the cell uninitialized.
fn published<T>(
    cell: &'static OnceLock<T>,
    read: impl FnOnce() -> Result<T, EngineError>,
) -> Result<&'static T, EngineError> {
    if let Some(value) = cell.get() {
        return Ok(value);
    }
    let value = read()?;
    Ok(cell.get_or_init(|| value))
}

/// The US's figures for the frozen year, with indexed amounts multiplied by
/// `index`. From the data: the joint and single schedules, their §1(h)
/// schedules and standard deductions. From the specification (Rev. Proc.
/// 2025-32): a married person's separate return, the additional deduction of
/// the aged, the senior deduction, the minimum tax's exemption, phase-out and
/// schedule, and the plan limits.
pub fn us_figures(year: i32, index: Decimal) -> Result<Figures, EngineError> {
    // §151(d)(5)(C)(i): $6,000 through 2028, not indexed.
    let senior = if year <= 2028 { 600_000 } else { 0 };
    if index != Decimal::ONE {
        return indexed_us(index, senior);
    }
    static WITH_SENIOR: OnceLock<Figures> = OnceLock::new();
    static WITHOUT_SENIOR: OnceLock<Figures> = OnceLock::new();
    let cell = if senior == 0 {
        &WITHOUT_SENIOR
    } else {
        &WITH_SENIOR
    };
    published(cell, || indexed_us(index, senior)).cloned()
}

fn indexed_us(index: Decimal, senior: u128) -> Result<Figures, EngineError> {
    use crate::us::{cap_gains, federal};
    use federal::FilingStatus::{MarriedJoint, Single};
    let ordinary = |filing| -> Result<Schedule, EngineError> {
        let table = federal::load_brackets(filing, YEAR)?;
        let brackets: Vec<_> = table
            .brackets()
            .iter()
            .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
            .collect();
        schedule(&brackets, index)
    };
    let gains = |filing| -> Result<Schedule, EngineError> {
        schedule(&cap_gains::ltcg_brackets_for(filing, YEAR)?, index)
    };
    let deduction = |filing| -> Result<u128, EngineError> {
        Ok(cents(
            federal::standard_deduction(filing, YEAR)?.amount() * index,
        ))
    };
    let lower = [
        (1_240_000, pct(10)),
        (5_040_000 - 1_240_000, pct(12)),
        (10_570_000 - 5_040_000, pct(22)),
        (20_177_500 - 10_570_000, pct(24)),
        (25_622_500 - 20_177_500, pct(32)),
        (38_435_000 - 25_622_500, pct(35)),
    ];
    let minimum = |breakpoint| spec_schedule(&[(breakpoint, pct(26))], pct(28), index);
    let s = |c| scaled(c, index);
    Ok(Figures {
        ordinary: PerFiling {
            joint: ordinary(MarriedJoint)?,
            separate: spec_schedule(&lower, pct(37), index),
            other: ordinary(Single)?,
        },
        capital_gains: PerFiling {
            joint: gains(MarriedJoint)?,
            separate: spec_schedule(
                &[(4_945_000, 0), (30_685_000 - 4_945_000, pct(15))],
                pct(20),
                index,
            ),
            other: gains(Single)?,
        },
        basic_deduction: PerFiling {
            joint: deduction(MarriedJoint)?,
            separate: s(1_610_000),
            other: deduction(Single)?,
        },
        aged_deduction: PerFiling {
            joint: s(165_000),
            separate: s(165_000),
            other: s(205_000),
        },
        senior,
        exemption: PerFiling {
            joint: Exemption {
                amount: s(14_020_000),
                phase_out_from: s(100_000_000),
            },
            separate: Exemption {
                amount: s(7_010_000),
                phase_out_from: s(50_000_000),
            },
            other: Exemption {
                amount: s(9_010_000),
                phase_out_from: s(50_000_000),
            },
        },
        phase_out: pct(50),
        minimum: PerFiling {
            joint: minimum(24_450_000),
            separate: minimum(12_225_000),
            other: minimum(24_450_000),
        },
        limits: Limits {
            deferral: s(2_450_000),
            catch_up: s(800_000),
            catch_up_at60: s(1_125_000),
            roth_catch_up: s(15_000_000),
            ira: s(750_000),
            ira_catch_up: s(110_000),
        },
    })
}

fn bp(n: u128) -> u128 {
    n * 100
}

/// Canada's and BC's figures for the frozen year, in US cents at
/// `usd_per_cad`, the federal amounts indexed by `indices.ca` and BC's by
/// `indices.bc_index()`. From the data: both schedules, both basic personal
/// amounts and the federal one's phase-out, the donation credit's rates, and
/// CPP, CPP2 and EI. From the specification (`Canada.rates2026`): the age,
/// pension and employment amounts, BC's tax reduction, the dividend credits
/// as the statute's fractions of the gross-up (s. 121; BC ITA s. 4.69), the
/// RRSP dollar limit, the OAS recovery threshold, the minimum tax's
/// exemption, the first $200 of gifts each part credits at its lowest rate and
/// the instalment threshold.
pub fn canada_rates(
    indices: TableIndices,
    usd_per_cad: Decimal,
) -> Result<canada::Rates, EngineError> {
    let fed = indices.ca.value() * usd_per_cad;
    let prov = indices.bc_index().value() * usd_per_cad;
    static POLICY: OnceLock<crate::income::CaPolicy> = OnceLock::new();
    let policy = published(&POLICY, || Ok(crate::income::CaPolicy::load(YEAR)?))?;
    let ca_doc = crate::ca::brackets_doc_2026();
    let bc_doc = crate::ca::bc::brackets_doc_2026();
    let c = |dollars: Decimal, scale: Decimal| cents(dollars * scale);
    let federal = Part {
        schedule: schedule(&policy.federal, fed)?,
        basic: c(policy.bpa_max, fed),
        basic_cut: c(policy.bpa_max, fed) - c(policy.bpa_min, fed),
        basic_from: c(policy.bpa_start, fed),
        basic_width: c(policy.bpa_end, fed) - c(policy.bpa_start, fed),
        age: Tapered {
            amount: scaled(920_800, fed),
            start: scaled(4_643_200, fed),
            rate: 150_000,
        },
        // s. 118(3): $2,000, not indexed.
        pension: scaled(200_000, usd_per_cad),
        employment: scaled(150_100, fed),
        reduction: Tapered {
            amount: 0,
            start: 0,
            rate: 0,
        },
        other_credit: Fraction { num: 9, den: 13 },
        eligible_credit: Fraction { num: 6, den: 11 },
        gift_rate: millionths(yaml_f64(
            &ca_doc["charitable_credit_mid_rate"],
            "federal donation credit rate",
        )?)?,
        // s. 118.1(3), B: $200, not indexed.
        gift_first: scaled(20_000, usd_per_cad),
    };
    let province = Part {
        schedule: schedule(&policy.bc, prov)?,
        basic: c(policy.bc_bpa, prov),
        basic_cut: 0,
        basic_from: 0,
        basic_width: 0,
        age: Tapered {
            amount: scaled(592_700, prov),
            start: scaled(4_411_900, prov),
            rate: 150_000,
        },
        pension: scaled(100_000, usd_per_cad),
        employment: 0,
        reduction: Tapered {
            amount: scaled(69_000, prov),
            start: scaled(2_557_000, prov),
            rate: bp(356),
        },
        gift_rate: millionths(yaml_f64(
            &bc_doc["charitable_credit_mid_rate"],
            "BC donation credit rate",
        )?)?,
        other_credit: Fraction { num: 15, den: 100 },
        eligible_credit: Fraction {
            num: 828,
            den: 1900,
        },
        // BC ITA s. 4.4(2), B: $200, not indexed.
        gift_first: scaled(20_000, usd_per_cad),
    };
    let (cpp, ei) = crate::ca::cpp_ei::doc_2026();
    let exemption = yaml_i64(&cpp["basic_exemption"], "CPP basic exemption")?;
    let ympe = yaml_i64(&cpp["ympe"], "YMPE")?;
    let yampe = yaml_i64(&cpp["yampe"], "YAMPE")?;
    let employee = yaml_f64(&cpp["rate_employee"], "CPP rate")?;
    let enhanced = crate::ca::cpp_ei::enhanced_rate_employee();
    let payroll = Payroll {
        // s. 19 CPP: the basic exemption is fixed at $3,500.
        exemption: c(exemption, usd_per_cad),
        contributory: c(ympe, fed) - c(exemption, usd_per_cad),
        additional: c(yampe, fed) - c(ympe, fed),
        insurable: c(
            yaml_i64(&ei["maximum_insurable_earnings"], "EI maximum")?,
            fed,
        ),
        base: millionths(employee - enhanced)?,
        first: millionths(enhanced)?,
        second: millionths(yaml_f64(&cpp["cpp2_rate_employee"], "CPP2 rate")?)?,
        ei: millionths(yaml_f64(&ei["rate_employee"], "EI rate")?)?,
    };
    Ok(canada::Rates {
        rrsp_limit: scaled(3_381_000, fed),
        federal,
        province,
        payroll,
        oas_threshold: scaled(9_532_300, fed),
        minimum_exemption: scaled(18_144_000, fed),
        // s. 156.1(1), "instalment threshold", (b): $3,000, not indexed.
        instalment_threshold: scaled(300_000, usd_per_cad),
    })
}

/// Both countries' figures: the US's at `indices.us`, Canada's at its
/// indices and `usd_per_cad`.
pub fn figures(
    year: i32,
    indices: TableIndices,
    usd_per_cad: Decimal,
) -> Result<(Figures, canada::Rates), EngineError> {
    let us = us_figures(year, indices.us.value())?;
    let mut ca = canada_rates(indices, usd_per_cad)?;
    // Canada Pension Plan, Schedule 1 (2026, c. 22, ss. 42–43).
    // Canada Employment Insurance Commission, September 2026, 2027 rate
    // announcement (outside Quebec). Continue those rates thereafter,
    // indexing the ceiling with the Canadian tables (Canada.Rates.inForce).
    if year >= 2027 {
        ca.payroll.base = 47_500;
        ca.payroll.ei = 16_400;
        ca.payroll.insurable = scaled(7_080_000, indices.ca.value() * usd_per_cad);
    }
    Ok((us, ca))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn published_ei_maximum_changes_at_the_turn_of_the_year() {
        for (year, premium) in [(2026, 112_307), (2027, 116_112), (2028, 116_112)] {
            let (_, ca) = figures(year, TableIndices::BASE, Decimal::ONE).unwrap();
            let p = &ca.payroll;
            assert_eq!(p.insurable * p.ei / 1_000_000, premium);
            let (_, usd) = figures(year, TableIndices::BASE, Decimal::new(75, 2)).unwrap();
            assert_eq!(usd.payroll.insurable, p.insurable * 3 / 4);
        }
    }
}
