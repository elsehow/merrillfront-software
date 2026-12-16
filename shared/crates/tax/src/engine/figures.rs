//! A year's figures for the proved engine (`us::Figures`, `canada::Rates`),
//! in whole cents and millionths, from the vendored tables in `data/tax`.
//! The specification's dated inputs are exported from these same figures.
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

mod inputs;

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

/// Scale a nominal dollar amount and round to a cent.
fn scaled(amount: u64, scale: Decimal) -> u128 {
    let nominal_cents = u128::from(amount) * 100;
    if scale == Decimal::ONE {
        return nominal_cents;
    }
    cents(dollars(nominal_cents) * scale)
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

/// The last tax year with the senior deduction under IRC §151(d)(5)(C)(i).
pub fn senior_deduction_through() -> Result<i32, EngineError> {
    Ok(inputs::us_common()?.senior_deduction.through_year)
}

/// The US's figures for the frozen year, with indexed amounts multiplied by
/// `index`. The senior deduction is a nominal amount with an enacted end.
pub fn us_figures(year: i32, index: Decimal) -> Result<Figures, EngineError> {
    let common = inputs::us_common()?;
    let senior = if year <= common.senior_deduction.through_year {
        u128::from(common.senior_deduction.amount) * 100
    } else {
        0
    };
    if index != Decimal::ONE {
        return indexed_us(index, senior, common);
    }
    static WITH_SENIOR: OnceLock<Figures> = OnceLock::new();
    static WITHOUT_SENIOR: OnceLock<Figures> = OnceLock::new();
    let cell = if senior == 0 {
        &WITHOUT_SENIOR
    } else {
        &WITH_SENIOR
    };
    published(cell, || indexed_us(index, senior, common)).cloned()
}

fn indexed_us(
    index: Decimal,
    senior: u128,
    common: &inputs::UsCommon,
) -> Result<Figures, EngineError> {
    use crate::us::{cap_gains, federal};
    let docs = inputs::us_documents();
    let supplemental = inputs::us_filing()?;
    let ordinary = |doc| -> Result<Schedule, EngineError> {
        let table = federal::parse_ordinary_brackets(doc, YEAR)?;
        let brackets: Vec<_> = table
            .brackets()
            .iter()
            .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
            .collect();
        schedule(&brackets, index)
    };
    let gains = |doc| -> Result<Schedule, EngineError> {
        schedule(&cap_gains::ltcg_brackets_from_doc(doc, YEAR)?, index)
    };
    let deduction = |doc| -> Result<u128, EngineError> {
        Ok(cents(
            federal::standard_deduction_from_doc(doc)?.amount() * index,
        ))
    };
    let s = |c| scaled(c, index);
    let exemption = |amt: &inputs::UsMinimum| Exemption {
        amount: s(amt.exemption),
        phase_out_from: s(amt.phaseout_start),
    };
    // IRC §55(b)(1)(A). The rate changes at an indexed breakpoint.
    let minimum = |amt: &inputs::UsMinimum| Schedule {
        bands: vec![Band {
            width: s(amt.breakpoint),
            rate: 260_000,
        }],
        top: 280_000,
    };
    let limits = &common.retirement_limits;
    Ok(Figures {
        ordinary: PerFiling {
            joint: ordinary(docs.joint)?,
            separate: ordinary(docs.separate)?,
            other: ordinary(docs.other)?,
        },
        capital_gains: PerFiling {
            joint: gains(docs.joint)?,
            separate: gains(docs.separate)?,
            other: gains(docs.other)?,
        },
        basic_deduction: PerFiling {
            joint: deduction(docs.joint)?,
            separate: deduction(docs.separate)?,
            other: deduction(docs.other)?,
        },
        aged_deduction: PerFiling {
            joint: s(supplemental.joint.aged_deduction),
            separate: s(supplemental.separate.aged_deduction),
            other: s(supplemental.other.aged_deduction),
        },
        senior,
        exemption: PerFiling {
            joint: exemption(&supplemental.joint.minimum_tax),
            separate: exemption(&supplemental.separate.minimum_tax),
            other: exemption(&supplemental.other.minimum_tax),
        },
        phase_out: millionths(common.minimum_tax_phaseout_rate)?,
        minimum: PerFiling {
            joint: minimum(&supplemental.joint.minimum_tax),
            separate: minimum(&supplemental.separate.minimum_tax),
            other: minimum(&supplemental.other.minimum_tax),
        },
        limits: Limits {
            deferral: s(limits.deferral),
            catch_up: s(limits.catch_up),
            catch_up_at60: s(limits.catch_up_at_60),
            roth_catch_up: s(limits.roth_catch_up),
            ira: s(limits.ira),
            ira_catch_up: s(limits.ira_catch_up),
        },
    })
}

fn tapered(input: &inputs::TaperedAmount, scale: Decimal) -> Result<Tapered, EngineError> {
    Ok(Tapered {
        amount: scaled(input.amount, scale),
        start: scaled(input.phaseout_start, scale),
        rate: millionths(input.phaseout_rate)?,
    })
}

fn fraction(input: &inputs::Ratio) -> Result<Fraction, EngineError> {
    if input.denominator == 0 || input.numerator > input.denominator {
        return Err(EngineError::Data("invalid dividend credit fraction".into()));
    }
    Ok(Fraction {
        num: input.numerator.into(),
        den: input.denominator.into(),
    })
}

/// Canada's and BC's figures for the frozen year, in US cents at
/// `usd_per_cad`, the federal amounts indexed by `indices.ca` and BC's by
/// `indices.bc_index()`. The statutes' nominal amounts are only converted.
pub fn canada_rates(
    indices: TableIndices,
    usd_per_cad: Decimal,
) -> Result<canada::Rates, EngineError> {
    canada_rates_for(YEAR, indices, usd_per_cad)
}

fn canada_rates_for(
    year: i32,
    indices: TableIndices,
    usd_per_cad: Decimal,
) -> Result<canada::Rates, EngineError> {
    let fed = indices.ca.value() * usd_per_cad;
    let prov = indices.bc_index().value() * usd_per_cad;
    static POLICY: OnceLock<crate::income::CaPolicy> = OnceLock::new();
    let policy = published(&POLICY, || Ok(crate::income::CaPolicy::load(YEAR)?))?;
    let (ca, bc) = inputs::canada()?;
    let ca_part = &ca.part;
    let bc_part = &bc.part;
    let c = |dollars: Decimal, scale: Decimal| cents(dollars * scale);
    let federal = Part {
        schedule: schedule(&policy.federal, fed)?,
        basic: c(policy.bpa_max, fed),
        basic_cut: c(policy.bpa_max, fed) - c(policy.bpa_min, fed),
        basic_from: c(policy.bpa_start, fed),
        basic_width: c(policy.bpa_end, fed) - c(policy.bpa_start, fed),
        age: tapered(&ca_part.age_amount, fed)?,
        // s. 118(3): $2,000, not indexed.
        pension: scaled(ca_part.pension_amount, usd_per_cad),
        employment: scaled(ca.employment_amount, fed),
        reduction: Tapered {
            amount: 0,
            start: 0,
            rate: 0,
        },
        other_credit: fraction(&ca_part.dividend_credit_on_gross_up.non_eligible)?,
        eligible_credit: fraction(&ca_part.dividend_credit_on_gross_up.eligible)?,
        gift_rate: millionths(ca_part.charitable_credit_mid_rate)?,
        // s. 118.1(3), B: $200, not indexed.
        gift_first: scaled(ca_part.charitable_credit_first_tier_threshold, usd_per_cad),
    };
    let province = Part {
        schedule: schedule(&policy.bc, prov)?,
        basic: c(policy.bc_bpa, prov),
        basic_cut: 0,
        basic_from: 0,
        basic_width: 0,
        age: tapered(&bc_part.age_amount, prov)?,
        pension: scaled(bc_part.pension_amount, usd_per_cad),
        employment: 0,
        reduction: tapered(&bc.tax_reduction, prov)?,
        gift_rate: millionths(bc_part.charitable_credit_mid_rate)?,
        other_credit: fraction(&bc_part.dividend_credit_on_gross_up.non_eligible)?,
        eligible_credit: fraction(&bc_part.dividend_credit_on_gross_up.eligible)?,
        // BC ITA s. 4.4(2), B: $200, not indexed.
        gift_first: scaled(bc_part.charitable_credit_first_tier_threshold, usd_per_cad),
    };
    let p = crate::ca::payroll::projected(year);
    // CPP s. 19. The exemption is nominal, the ceilings are indexed.
    let exemption = c(p.exemption.into(), usd_per_cad);
    let first_ceiling = c(p.ympe.into(), fed);
    let payroll = Payroll {
        exemption,
        contributory: first_ceiling - exemption,
        additional: c(p.yampe.into(), fed) - first_ceiling,
        insurable: c(p.insurable.into(), fed),
        base: (p.cpp_ppm - p.first_ppm).into(),
        first: p.first_ppm.into(),
        second: p.cpp2_ppm.into(),
        ei: p.ei_ppm.into(),
    };
    Ok(canada::Rates {
        rrsp_limit: scaled(ca.rrsp_dollar_limit, fed),
        federal,
        province,
        payroll,
        oas_threshold: scaled(ca.oas_recovery_threshold, fed),
        minimum_exemption: scaled(ca.minimum_tax_exemption, fed),
        // s. 156.1(1), "instalment threshold", (b): $3,000, not indexed.
        instalment_threshold: scaled(ca.instalment_threshold, usd_per_cad),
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
    let ca = canada_rates_for(year, indices, usd_per_cad)?;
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
