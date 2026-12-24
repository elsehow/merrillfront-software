//! A year's figures for the proved engine (`us::Figures`, `canada::Rates`),
//! in whole cents and millionths, from the vendored tables in `data/tax`.
//! The specification's dated inputs are exported from these same figures.
//!
//! The engine has one unit of account. Production's runs settle in US
//! dollars, so every Canadian dollar figure is converted at the year's
//! exchange rate: a schedule's tax is homogeneous in its thresholds and the
//! income it taxes, so Canadian tax on US-dollar income under converted
//! thresholds is the Canadian-dollar tax, converted, up to a cent's rounding.
//! The tables are read once into whole cents (Canada's in Canadian cents),
//! and Canada's are converted by the proved `taxes::currency::canada_at`.

use super::EngineError;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::sync::OnceLock;
use taxes::canada::{self, Fraction, Part, Payroll, Tapered};
use taxes::schedule::{Band, Schedule};
use taxes::us::{Exemption, Figures, Limits, PerFiling};

mod inputs;

/// The tax years whose tables production vendors, oldest first. A year with
/// a table is assessed on its own figures; nothing reads another year's.
pub const YEARS: [i32; 3] = [2025, 2026, 2027];

/// The newest vendored year.
pub const YEAR: i32 = YEARS[YEARS.len() - 1];

/// The vendored year whose tables assess `year`: its own, or the newest for a
/// later year. A year before the first vendored one has none.
pub fn table_year(year: i32) -> Result<i32, EngineError> {
    YEARS
        .iter()
        .rev()
        .copied()
        .find(|table| *table <= year)
        .ok_or(EngineError::NoTables(year))
}

/// `table` as the tables assessing `year`: a vendored year, `year` or before.
/// A simulated run assesses every year on the tables of the year it opens
/// in, projected subject to enacted end dates (US.Rates.inForce); it never
/// reads a later vendored year's.
fn table_for(table: i32, year: i32) -> Result<i32, EngineError> {
    if YEARS.contains(&table) && table <= year {
        Ok(table)
    } else {
        Err(EngineError::Data(format!(
            "no vendored {table} tables to assess {year} on"
        )))
    }
}

/// What a year's supplied sources leave unstated. The engine's figures hold
/// nil in its place: the year's own assessment refuses a return that would
/// read it (`engine::input`), and every other caller refuses the year.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Unstated {
    /// IRC §§ 219(b)(5), 402(g), 414(v): read only for contributions and
    /// deferrals, which a year's assessment never makes.
    pub retirement_limits: bool,
    /// ITA s. 146(1): the RRSP dollar limit, read only for the room carried
    /// out.
    pub rrsp_limit: bool,
    /// ITA s. 156.1(1): the instalment threshold, read only for the next
    /// year's instalments.
    pub instalment_threshold: bool,
}

impl Unstated {
    /// What is unstated, named for a refusal.
    pub fn names(&self) -> Vec<&'static str> {
        [
            (self.retirement_limits, "the retirement limits"),
            (self.rrsp_limit, "the RRSP dollar limit"),
            (self.instalment_threshold, "the instalment threshold"),
        ]
        .into_iter()
        .filter_map(|(unstated, name)| unstated.then_some(name))
        .collect()
    }
}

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

/// Whole cents of a table's `dollars`; a figure below zero or not a whole
/// number of cents is refused.
fn whole_cents(dollars: Decimal) -> Result<u128, EngineError> {
    let c = dollars * Decimal::ONE_HUNDRED;
    if c.fract() != Decimal::ZERO || c < Decimal::ZERO {
        return Err(EngineError::Data(format!(
            "{dollars} is not a whole number of cents"
        )));
    }
    c.to_u128()
        .ok_or_else(|| EngineError::Data(format!("{dollars} is out of range")))
}

/// Production's brackets (thresholds from zero, each with its marginal rate)
/// as the engine's schedule, in whole cents: the bands' widths add up to the
/// thresholds exactly. Brackets whose first threshold is not zero are refused.
fn schedule(brackets: &[(Decimal, Decimal)]) -> Result<Schedule, EngineError> {
    if brackets.first().is_some_and(|(from, _)| !from.is_zero()) {
        return Err(EngineError::Data("brackets must start from zero".into()));
    }
    let mut bands = Vec::new();
    for pair in brackets.windows(2) {
        let (from, rate) = pair[0];
        let (to, _) = pair[1];
        bands.push(Band {
            width: whole_cents(to)? - whole_cents(from)?,
            rate: millionths(rate)?,
        });
    }
    let top = match brackets.last() {
        Some((_, rate)) => millionths(*rate)?,
        None => 0,
    };
    Ok(Schedule { bands, top })
}

/// Cents of whole dollars.
fn scaled(amount: u64) -> u128 {
    u128::from(amount) * 100
}

/// A positive quote as a fraction: its digits over a power of ten, held to 18
/// significant digits (the reciprocal of a published rate has 28), so that
/// every figure times it fits.
fn quote(rate: Decimal) -> Result<(u128, u128), EngineError> {
    if rate <= Decimal::ZERO {
        return Err(EngineError::Currency);
    }
    let rate = rate.round_sf(18).ok_or(EngineError::Currency)?.normalize();
    let num = u128::try_from(rate.mantissa()).map_err(|_| EngineError::Currency)?;
    if num >= 1 << 64 {
        return Err(EngineError::Currency);
    }
    Ok((num, 10_u128.pow(rate.scale())))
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

/// The last tax year with the senior deduction under IRC §151(d)(5)(C)(i),
/// from the newest table.
pub fn senior_deduction_through() -> Result<i32, EngineError> {
    inputs::us_common(YEAR)?
        .senior_deduction
        .through_year
        .ok_or_else(|| EngineError::Data(format!("the {YEAR} table has no senior deduction end")))
}

/// The US's figures for `year`, refusing a year whose tables leave any
/// unstated (`us_stated`).
pub fn us_figures(year: i32) -> Result<Figures, EngineError> {
    let (figures, limits_unstated) = us_stated(year)?;
    if limits_unstated {
        return Err(EngineError::Unstated(year, "the retirement limits".into()));
    }
    Ok(figures)
}

/// The US's figures for `year`, from its table (`table_year`), and whether
/// the table leaves the retirement limits unstated (then nil). The senior
/// deduction is a nominal amount with an enacted end.
pub fn us_stated(year: i32) -> Result<(Figures, bool), EngineError> {
    us_stated_on(table_year(year)?, year)
}

/// [`us_stated`] for `year` on `table`'s tables (`table_for`).
fn us_stated_on(table: i32, year: i32) -> Result<(Figures, bool), EngineError> {
    let table = table_for(table, year)?;
    let common = inputs::us_common(table)?;
    let amount = u128::from(common.senior_deduction.amount) * 100;
    let senior = match common.senior_deduction.through_year {
        Some(last) if year > last => 0,
        Some(_) => amount,
        None if year == table => amount,
        None => {
            return Err(EngineError::Data(format!(
                "the {table} table does not say when the senior deduction ends"
            )));
        }
    };
    let limits_unstated = common.retirement_limits.is_none();
    static WITH_SENIOR: inputs::PerYear<Figures> = [const { OnceLock::new() }; YEARS.len()];
    static WITHOUT_SENIOR: inputs::PerYear<Figures> = [const { OnceLock::new() }; YEARS.len()];
    let cells = if senior == 0 {
        &WITHOUT_SENIOR
    } else {
        &WITH_SENIOR
    };
    let figures = published(inputs::cell(cells, table), || us_of(table, senior, common))?;
    Ok((figures.clone(), limits_unstated))
}

fn us_of(table: i32, senior: u128, common: &inputs::UsCommon) -> Result<Figures, EngineError> {
    use crate::us::{cap_gains, federal};
    let docs = inputs::us_documents(table);
    let supplemental = inputs::us_filing(table)?;
    let ordinary = |doc| -> Result<Schedule, EngineError> {
        let parsed = federal::parse_ordinary_brackets(doc, table)?;
        let brackets: Vec<_> = parsed
            .brackets()
            .iter()
            .map(|b| (b.threshold.amount(), b.marginal_rate.value()))
            .collect();
        schedule(&brackets)
    };
    let gains = |doc| -> Result<Schedule, EngineError> {
        schedule(&cap_gains::ltcg_brackets_from_doc(doc, table)?)
    };
    let deduction = |doc| -> Result<u128, EngineError> {
        Ok(cents(federal::standard_deduction_from_doc(doc)?.amount()))
    };
    let s = scaled;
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
    let limits = match &common.retirement_limits {
        Some(limits) => Limits {
            deferral: s(limits.deferral),
            catch_up: s(limits.catch_up),
            catch_up_at60: s(limits.catch_up_at_60),
            roth_catch_up: s(limits.roth_catch_up),
            ira: s(limits.ira),
            ira_catch_up: s(limits.ira_catch_up),
        },
        None => Limits {
            deferral: 0,
            catch_up: 0,
            catch_up_at60: 0,
            roth_catch_up: 0,
            ira: 0,
            ira_catch_up: 0,
        },
    };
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
        limits,
    })
}

fn tapered(input: &inputs::TaperedAmount) -> Result<Tapered, EngineError> {
    Ok(Tapered {
        amount: scaled(input.amount),
        start: scaled(input.phaseout_start),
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

/// Canada's and BC's figures for the newest year, in US cents at
/// `usd_per_cad`.
pub fn canada_rates(usd_per_cad: Decimal) -> Result<canada::Rates, EngineError> {
    let (rates, unstated) = canada_stated(YEAR, usd_per_cad)?;
    if unstated != Unstated::default() {
        return Err(EngineError::Unstated(YEAR, unstated.names().join(", ")));
    }
    Ok(rates)
}

/// Canada's and BC's figures for `year`, from its tables (`table_year`), in
/// US cents at `usd_per_cad`, and what of them the tables leave unstated
/// (then nil). Its payroll row is the year's own or the latest before it,
/// continued.
pub fn canada_stated(
    year: i32,
    usd_per_cad: Decimal,
) -> Result<(canada::Rates, Unstated), EngineError> {
    canada_stated_on(table_year(year)?, year, usd_per_cad)
}

/// [`canada_stated`] for `year` on `table`'s tables (`table_for`): the
/// tables' figures in Canadian cents ([`canada_table`]) at the quote
/// (`taxes::currency::canada_at`).
fn canada_stated_on(
    table: i32,
    year: i32,
    usd_per_cad: Decimal,
) -> Result<(canada::Rates, Unstated), EngineError> {
    let (num, den) = quote(usd_per_cad)?;
    let (rates, unstated) = canada_table(table, year)?;
    Ok((taxes::currency::canada_at(&rates, num, den), unstated))
}

/// Canada's and BC's figures for `year` on `table`'s tables (`table_for`),
/// in Canadian cents, each a whole number of cents in the tables or refused,
/// and what of them the tables leave unstated (then nil).
pub fn canada_table(table: i32, year: i32) -> Result<(canada::Rates, Unstated), EngineError> {
    let table = table_for(table, year)?;
    static POLICY: inputs::PerYear<crate::income::CaPolicy> =
        [const { OnceLock::new() }; YEARS.len()];
    let policy = published(inputs::cell(&POLICY, table), || {
        Ok(crate::income::CaPolicy::load(table)?)
    })?;
    let (ca, bc) = inputs::canada(table)?;
    let ca_part = &ca.part;
    let bc_part = &bc.part;
    let mut unstated = Unstated::default();
    let c = whole_cents;
    // s. 118.1(3), B, and BC ITA s. 4.4(2), B: $200.
    let gift = |part: &inputs::CanadaPart| -> Result<(u128, u128), EngineError> {
        Ok((
            millionths(part.charitable_credit_mid_rate)?,
            scaled(part.charitable_credit_first_tier_threshold),
        ))
    };
    let (federal_gift_rate, federal_gift_first) = gift(ca_part)?;
    let (bc_gift_rate, bc_gift_first) = gift(bc_part)?;
    let federal = Part {
        schedule: schedule(&policy.federal)?,
        basic: c(policy.bpa_max)?,
        basic_cut: c(policy.bpa_max)? - c(policy.bpa_min)?,
        basic_from: c(policy.bpa_start)?,
        basic_width: c(policy.bpa_end)? - c(policy.bpa_start)?,
        age: tapered(&ca_part.age_amount)?,
        // s. 118(3): $2,000.
        pension: scaled(ca_part.pension_amount),
        employment: scaled(ca.employment_amount),
        reduction: Tapered {
            amount: 0,
            start: 0,
            rate: 0,
        },
        other_credit: fraction(&ca_part.dividend_credit_on_gross_up.non_eligible)?,
        eligible_credit: fraction(&ca_part.dividend_credit_on_gross_up.eligible)?,
        gift_rate: federal_gift_rate,
        gift_first: federal_gift_first,
    };
    let province = Part {
        schedule: schedule(&policy.bc)?,
        basic: c(policy.bc_bpa)?,
        basic_cut: 0,
        basic_from: 0,
        basic_width: 0,
        age: tapered(&bc_part.age_amount)?,
        pension: scaled(bc_part.pension_amount),
        employment: 0,
        reduction: tapered(&bc.tax_reduction)?,
        gift_rate: bc_gift_rate,
        other_credit: fraction(&bc_part.dividend_credit_on_gross_up.non_eligible)?,
        eligible_credit: fraction(&bc_part.dividend_credit_on_gross_up.eligible)?,
        gift_first: bc_gift_first,
    };
    let p = crate::ca::payroll::in_force(year).ok_or(EngineError::NoTables(year))?;
    // CPP s. 19.
    let exemption = c(p.exemption.into())?;
    let first_ceiling = c(p.ympe.into())?;
    let payroll = Payroll {
        exemption,
        contributory: first_ceiling - exemption,
        additional: c(p.yampe.into())? - first_ceiling,
        insurable: c(p.insurable.into())?,
        base: (p.cpp_ppm - p.first_ppm).into(),
        first: p.first_ppm.into(),
        second: p.cpp2_ppm.into(),
        ei: p.ei_ppm.into(),
    };
    let rrsp_limit = ca.rrsp_dollar_limit.map(scaled);
    // s. 156.1(1), "instalment threshold", (b): $3,000.
    let instalment_threshold = ca.instalment_threshold.map(scaled);
    unstated.rrsp_limit = rrsp_limit.is_none();
    unstated.instalment_threshold = instalment_threshold.is_none();
    let rates = canada::Rates {
        rrsp_limit: rrsp_limit.unwrap_or(0),
        federal,
        province,
        payroll,
        oas_threshold: scaled(ca.oas_recovery_threshold),
        minimum_exemption: scaled(ca.minimum_tax_exemption),
        instalment_threshold: instalment_threshold.unwrap_or(0),
    };
    Ok((rates, unstated))
}

/// A year's figures for both countries and what of them its tables leave
/// unstated.
#[derive(Clone, Debug)]
pub struct Stated {
    pub us: Figures,
    pub canada: canada::Rates,
    pub unstated: Unstated,
}

/// Both countries' figures for `year` (`us_stated`, `canada_stated`).
pub fn stated(year: i32, usd_per_cad: Decimal) -> Result<Stated, EngineError> {
    stated_on(table_year(year)?, year, usd_per_cad)
}

/// [`stated`] for `year` on `table`'s tables (`table_for`).
fn stated_on(table: i32, year: i32, usd_per_cad: Decimal) -> Result<Stated, EngineError> {
    let (us, retirement_limits) = us_stated_on(table, year)?;
    let (canada, mut unstated) = canada_stated_on(table, year, usd_per_cad)?;
    unstated.retirement_limits = retirement_limits;
    Ok(Stated {
        us,
        canada,
        unstated,
    })
}

/// Both countries' figures: the US's, and Canada's at `usd_per_cad`. A year
/// whose tables leave a figure unstated is refused: only its own assessment
/// (`engine::input`) may read it.
pub fn figures(year: i32, usd_per_cad: Decimal) -> Result<(Figures, canada::Rates), EngineError> {
    let (num, den) = quote(usd_per_cad)?;
    let (us, canada) = tables_on(table_year(year)?, year)?;
    Ok((us, taxes::currency::canada_at(&canada, num, den)))
}

/// Both countries' figures for `year` on the tables of `table`, a vendored
/// year no later than `year`: a simulated run's, the year it opens in. The
/// US's figures, and Canada's in Canadian cents ([`canada_table`]). Tables
/// leaving a figure unstated are refused.
pub fn tables_on(table: i32, year: i32) -> Result<(Figures, canada::Rates), EngineError> {
    let (us, retirement_limits) = us_stated_on(table, year)?;
    let (canada, mut unstated) = canada_table(table, year)?;
    unstated.retirement_limits = retirement_limits;
    if unstated != Unstated::default() {
        return Err(EngineError::Unstated(table, unstated.names().join(", ")));
    }
    Ok((us, canada))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reciprocal_quote_is_held_to_18_digits() {
        let rate = Decimal::ONE / Decimal::new(137, 2);
        assert!(rate.mantissa() >= 1 << 64);
        assert_eq!(
            quote(rate).unwrap(),
            (729_927_007_299_270_073, 10_u128.pow(18))
        );
        assert_eq!(quote(Decimal::new(80, 2)).unwrap(), (8, 10));
        let (_, usd) = figures(2026, rate).unwrap();
        let (_, cad) = figures(2026, Decimal::ONE).unwrap();
        assert_eq!(
            usd.payroll.insurable,
            (cad.payroll.insurable * 100 + 68) / 137
        );
        for refused in [Decimal::ZERO, Decimal::NEGATIVE_ONE] {
            assert!(matches!(quote(refused), Err(EngineError::Currency)));
        }
    }

    #[test]
    fn published_ei_maximum_changes_at_the_turn_of_the_year() {
        for (year, premium) in [(2026, 112_307), (2027, 116_112), (2028, 116_112)] {
            let (_, ca) = figures(year, Decimal::ONE).unwrap();
            let p = &ca.payroll;
            assert_eq!(p.insurable * p.ei / 1_000_000, premium);
            let (_, usd) = figures(year, Decimal::new(75, 2)).unwrap();
            assert_eq!(usd.payroll.insurable, p.insurable * 3 / 4);
        }
    }
}
