//! A year's figures for the proved engine (`us::Figures`, `canada::Rates`),
//! in whole cents and millionths, straight from the vendored tables in
//! `data/tax`. The specification's dated inputs are exported from these same
//! figures.
//!
//! The engine has one unit of account. Production's runs settle in US
//! dollars, so every Canadian dollar figure is converted at the year's
//! exchange rate: a schedule's tax is homogeneous in its thresholds and the
//! income it taxes, so Canadian tax on US-dollar income under converted
//! thresholds is the Canadian-dollar tax, converted, up to a cent's rounding.
//! The tables are read once, Canada's in Canadian cents, and converted by the
//! proved `taxes::currency::canada_at`.
//!
//! The tables are compiled in: one that lacks a figure or is out of order
//! stops the program when it is first read, and every test of a year reads it.

use super::EngineError;
use crate::ca::payroll;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::Deserialize;
use serde_yaml::Value;
use std::sync::LazyLock;
use taxes::canada::{self, Fraction, Part, Tapered};
use taxes::schedule::{Band, Schedule};
use taxes::us::{Exemption, Figures, Limits, PerFiling};

/// The tax years whose tables production vendors, oldest first. A year with
/// a table is assessed on its own figures; nothing reads another year's.
pub const YEARS: [i32; 3] = [2025, 2026, 2027];

/// The newest vendored year.
pub const YEAR: i32 = YEARS[YEARS.len() - 1];

/// Both countries' figures for a year, and the names of what its supplied
/// sources leave unstated, held at nil. A year's own assessment never reads
/// those (`engine::input`); every other use of the figures refuses the year.
#[derive(Clone, Debug)]
pub struct Stated {
    pub us: Figures,
    pub canada: canada::Rates,
    pub unstated: Vec<&'static str>,
}

/// A vendored year's figures, Canada's in Canadian cents.
struct Table {
    figures: Stated,
    /// The last tax year with the senior deduction under IRC §151(d)(5)(C)(i),
    /// where the year's sources say.
    senior_through: Option<i32>,
}

/// `year`'s tables: the US's joint, separate and single returns, Canada's and
/// British Columbia's.
macro_rules! table {
    ($year:literal) => {
        LazyLock::new(|| {
            read(
                [
                    include_str!(concat!("../../../../data/tax/us/brackets_", $year, ".yaml")),
                    include_str!(concat!(
                        "../../../../data/tax/us/brackets_separate_",
                        $year,
                        ".yaml"
                    )),
                    include_str!(concat!(
                        "../../../../data/tax/us/brackets_single_",
                        $year,
                        ".yaml"
                    )),
                    include_str!(concat!("../../../../data/tax/ca/brackets_", $year, ".yaml")),
                    include_str!(concat!("../../../../data/tax/bc/brackets_", $year, ".yaml")),
                ]
                .map(|yaml| Document::of(yaml, $year)),
            )
        })
    };
}

static TABLES: [LazyLock<Table>; YEARS.len()] = [table!(2025), table!(2026), table!(2027)];

/// A vendored table, whose amounts are whole dollars and whose rates are
/// fractions of one.
struct Document(Value);

impl Document {
    fn of(yaml: &str, year: i32) -> Self {
        let table: Value = serde_yaml::from_str(yaml).expect("a vendored table");
        assert_eq!(table["base_year"], Value::from(year), "a table's year");
        Self(table)
    }

    /// The entry at a path of keys, if the table states it.
    fn get(&self, path: &str) -> Option<&Value> {
        path.split('.').try_fold(&self.0, |at, key| at.get(key))
    }

    fn at(&self, path: &str) -> &Value {
        self.get(path)
            .unwrap_or_else(|| panic!("a table without {path}"))
    }

    fn number(&self, path: &str) -> u128 {
        let whole = self.at(path).as_u64();
        whole
            .unwrap_or_else(|| panic!("{path} is not a whole number"))
            .into()
    }

    /// Cents.
    fn amount(&self, path: &str) -> u128 {
        self.number(path) * 100
    }

    fn rate(&self, path: &str) -> u128 {
        millionths(Deserialize::deserialize(self.at(path)).expect("a rate"))
    }

    fn schedule(&self, path: &str) -> Schedule {
        schedule(&Vec::deserialize(self.at(path)).expect("brackets"))
    }

    fn tapered(&self, path: &str) -> Tapered {
        Tapered {
            amount: self.amount(&format!("{path}.amount")),
            start: self.amount(&format!("{path}.phaseout_start")),
            rate: self.rate(&format!("{path}.phaseout_rate")),
        }
    }

    fn fraction(&self, path: &str) -> Fraction {
        Fraction {
            num: self.number(&format!("{path}.numerator")),
            den: self.number(&format!("{path}.denominator")),
        }
    }

    /// The figures both of Canada's returns have.
    fn part(&self) -> Part {
        let none = Tapered {
            amount: 0,
            start: 0,
            rate: 0,
        };
        Part {
            schedule: self.schedule("brackets"),
            basic: 0,
            basic_cut: 0,
            basic_from: 0,
            basic_width: 0,
            age: self.tapered("age_amount"),
            // s. 118(3): $2,000.
            pension: self.amount("pension_amount"),
            employment: 0,
            reduction: none,
            other_credit: self.fraction("dividend_credit_on_gross_up.non_eligible"),
            eligible_credit: self.fraction("dividend_credit_on_gross_up.eligible"),
            // s. 118.1(3), B, and BC ITA s. 4.4(2), B: $200.
            gift_rate: self.rate("charitable_credit_mid_rate"),
            gift_first: self.amount("charitable_credit_first_tier_threshold"),
        }
    }
}

/// A bracket: the income its marginal rate starts from.
#[derive(Deserialize)]
struct Bracket {
    threshold: u64,
    marginal_rate: Decimal,
}

/// Brackets as the engine's schedule, whose bands' widths add up to the
/// thresholds exactly.
fn schedule(brackets: &[Bracket]) -> Schedule {
    let top = brackets.last().expect("a bracket");
    assert_eq!(brackets[0].threshold, 0, "brackets start from zero");
    let band = |pair: &[Bracket]| {
        assert!(pair[0].threshold < pair[1].threshold, "thresholds rise");
        Band {
            width: u128::from(pair[1].threshold - pair[0].threshold) * 100,
            rate: millionths(pair[0].marginal_rate),
        }
    };
    Schedule {
        bands: brackets.windows(2).map(band).collect(),
        top: millionths(top.marginal_rate),
    }
}

/// A rate from 0 to 100% in millionths, of which it is a whole number.
pub(crate) fn millionths(rate: Decimal) -> u128 {
    let millionths = rate * Decimal::from(1_000_000);
    assert!(
        millionths.is_integer() && rate <= Decimal::ONE,
        "{rate} is not a whole number of millionths up to 100%"
    );
    millionths.to_u128().expect("a rate of zero or more")
}

fn read([joint, separate, single, federal, province]: [Document; 5]) -> Table {
    fn per_filing<T>(returns: [&Document; 3], figure: impl Fn(&Document) -> T) -> PerFiling<T> {
        let [joint, separate, other] = returns.map(figure);
        PerFiling {
            joint,
            separate,
            other,
        }
    }
    let returns = [&joint, &separate, &single];
    let mut unstated = Vec::new();
    // IRC §§ 219(b)(5), 402(g), 414(v): read only for contributions and
    // deferrals, which a year's assessment never makes.
    let limits = joint.get("retirement_limits");
    if limits.is_none() {
        unstated.push("the retirement limits");
    }
    let limit =
        |name: &str| limits.map_or(0, |_| joint.amount(&format!("retirement_limits.{name}")));
    let mut federal_or_none = |path: &str, name| match federal.get(path) {
        Some(_) => federal.amount(path),
        None => {
            unstated.push(name);
            0
        }
    };
    // ITA s. 146(1): read only for the room carried out.
    let rrsp_limit = federal_or_none("rrsp_dollar_limit", "the RRSP dollar limit");
    // ITA s. 156.1(1), "instalment threshold", (b): $3,000, read only for the
    // next year's instalments.
    let instalment_threshold = federal_or_none("instalment_threshold", "the instalment threshold");
    let basic = |figure: &str| federal.amount(&format!("basic_personal_amount.{figure}"));
    let us = Figures {
        ordinary: per_filing(returns, |t| t.schedule("brackets")),
        capital_gains: per_filing(returns, |t| t.schedule("ltcg_brackets")),
        basic_deduction: per_filing(returns, |t| t.amount("standard_deduction")),
        aged_deduction: per_filing(returns, |t| t.amount("aged_deduction")),
        senior: joint.amount("senior_deduction.amount"),
        exemption: per_filing(returns, |t| Exemption {
            amount: t.amount("minimum_tax.exemption"),
            phase_out_from: t.amount("minimum_tax.phaseout_start"),
        }),
        phase_out: joint.rate("minimum_tax_phaseout_rate"),
        // IRC §55(b)(1)(A). The rate changes at an indexed breakpoint.
        minimum: per_filing(returns, |t| Schedule {
            bands: vec![Band {
                width: t.amount("minimum_tax.breakpoint"),
                rate: 260_000,
            }],
            top: 280_000,
        }),
        limits: Limits {
            deferral: limit("deferral"),
            catch_up: limit("catch_up"),
            catch_up_at60: limit("catch_up_at_60"),
            roth_catch_up: limit("roth_catch_up"),
            ira: limit("ira"),
            ira_catch_up: limit("ira_catch_up"),
        },
    };
    let year = federal.number("base_year") as i32;
    let canada = canada::Rates {
        rrsp_limit,
        federal: Part {
            basic: basic("max"),
            basic_cut: basic("max") - basic("min"),
            basic_from: basic("phaseout_start"),
            basic_width: basic("phaseout_end") - basic("phaseout_start"),
            employment: federal.amount("employment_amount"),
            ..federal.part()
        },
        province: Part {
            basic: province.amount("basic_personal_amount"),
            reduction: province.tapered("tax_reduction"),
            ..province.part()
        },
        payroll: payroll::in_force(year),
        oas_threshold: federal.amount("oas_recovery_threshold"),
        minimum_exemption: federal.amount("minimum_tax_exemption"),
        instalment_threshold,
    };
    Table {
        figures: Stated {
            us,
            canada,
            unstated,
        },
        senior_through: joint
            .get("senior_deduction.through_year")
            .map(|_| joint.number("senior_deduction.through_year") as i32),
    }
}

/// The figures assessing `year` on the tables of `table`, Canada's in Canadian
/// cents. The senior deduction is a nominal amount with an enacted end, and
/// the payroll row is the year's own or the latest before it, continued.
fn on(table: i32, year: i32) -> Result<Stated, EngineError> {
    let at = YEARS.iter().position(|y| *y == table && table <= year);
    let read = &TABLES[at.ok_or(EngineError::NoTable(table, year))?];
    let mut figures = read.figures.clone();
    match read.senior_through {
        Some(last) if year > last => figures.us.senior = 0,
        None if year > table => figures.unstated.push("when the senior deduction ends"),
        _ => {}
    }
    figures.canada.payroll = payroll::in_force(year);
    Ok(figures)
}

/// Both countries' figures for `year` on the tables of `table`, a vendored
/// year no later than `year`: a simulated run's, the year it opens in, which
/// never reads a later vendored year's. The US's figures, and Canada's in
/// Canadian cents. Tables leaving a figure unstated are refused.
pub fn tables_on(table: i32, year: i32) -> Result<(Figures, canada::Rates), EngineError> {
    let figures = on(table, year)?;
    if !figures.unstated.is_empty() {
        return Err(EngineError::Unstated(table, figures.unstated.join(", ")));
    }
    Ok((figures.us, figures.canada))
}

/// Both countries' figures for `year`, Canada's in US cents at `usd_per_cad`:
/// from its own tables, or the newest for a later year. A year before the
/// first vendored one has none.
pub fn stated(year: i32, usd_per_cad: Decimal) -> Result<Stated, EngineError> {
    let table = YEARS.into_iter().rev().find(|table| *table <= year);
    let mut figures = on(table.ok_or(EngineError::NoTables(year))?, year)?;
    let (num, den) = quote(usd_per_cad)?;
    figures.canada = taxes::currency::canada_at(&figures.canada, num, den);
    Ok(figures)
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

/// Whole cents of `dollars`, rounded to the nearest cent; nothing below zero.
pub(super) fn cents(dollars: Decimal) -> u128 {
    signed_cents(dollars).max(0).unsigned_abs()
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Brackets the specification's schedule cannot hold: out of order, two at
    /// one threshold, not from zero, or a rate outside 0 to 100%.
    #[test]
    fn malformed_brackets_stop_the_program() {
        let read = |rows: &[(i64, &str)]| {
            let row = |(at, rate): &(i64, &str)| {
                format!("- {{threshold: {at}, marginal_rate: {rate}}}\n")
            };
            let yaml: String = rows.iter().map(row).collect();
            std::panic::catch_unwind(|| {
                Document(serde_yaml::from_str(&format!("brackets:\n{yaml}")).unwrap())
                    .schedule("brackets")
            })
        };
        let read_back = read(&[(0, "0.0"), (10, "1.0")]).unwrap();
        assert_eq!(
            (read_back.bands[0].width, read_back.top),
            (1_000, 1_000_000)
        );
        for refused in [
            &[(0, "0.1"), (30, "0.5"), (20, "0.2")][..],
            &[(0, "0.1"), (10, "0.2"), (10, "0.3")],
            &[(10, "0.1")],
            &[(-10, "0.1")],
            &[(0, "-0.1")],
            &[(0, "1.5")],
            &[(0, "0.1234567")],
        ] {
            assert!(read(refused).is_err(), "{refused:?}");
        }
    }
}
