//! Dated employee contribution parameters outside Quebec.
//! Base amounts are Canadian dollars. Apply table indices and FX only once,
//! at the point that constructs the tax return. See data/tax/ca/cpp_ei_2025.yaml
//! and data/tax/ca/cpp_ei_2026.yaml.

use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::sync::LazyLock;

/// A year's row.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Schedule {
    pub year: i32,
    pub exemption: u32,
    pub ympe: u32,
    pub yampe: u32,
    pub cpp_ppm: u32,
    pub first_ppm: u32,
    pub cpp2_ppm: u32,
    pub ei_ppm: u32,
    pub insurable: u32,
}

impl Schedule {
    /// The row in nominal Canadian cents, as the proved payroll code reads it
    /// (`taxes::payroll`): what an employer deducts from each payment and
    /// the year's maxima. The same figures as the ITA § 118.7 credit and
    /// § 60(e.1) deduction use.
    pub fn nominal(&self) -> taxes::canada::Payroll {
        let cents = |cad: u32| u128::from(cad) * 100;
        taxes::canada::Payroll {
            exemption: cents(self.exemption),
            contributory: cents(self.ympe - self.exemption),
            additional: cents(self.yampe - self.ympe),
            insurable: cents(self.insurable),
            base: (self.cpp_ppm - self.first_ppm).into(),
            first: self.first_ppm.into(),
            second: self.cpp2_ppm.into(),
            ei: self.ei_ppm.into(),
        }
    }
}

#[derive(Deserialize)]
struct Table {
    base_year: i32,
    cpp: Cpp,
    ei: Ei,
    first_additional: Decimal,
    changes: Vec<Change>,
}
#[derive(Deserialize)]
struct Cpp {
    basic_exemption: u32,
    ympe: u32,
    yampe: u32,
    rate_employee: Decimal,
    cpp2_rate_employee: Decimal,
}
#[derive(Deserialize)]
struct Ei {
    maximum_insurable_earnings: u32,
    rate_employee: Decimal,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Change {
    year: i32,
    cpp_employee: Option<Decimal>,
    ei_employee: Option<Decimal>,
    insurable: Option<u32>,
    ympe: Option<u32>,
    yampe: Option<u32>,
}

fn ppm(rate: Decimal) -> u32 {
    let v = rate * Decimal::from(1_000_000);
    assert!(v.fract().is_zero() && v > Decimal::ZERO && rate <= Decimal::ONE);
    v.to_u32().unwrap()
}

fn rows(t: Table) -> Vec<Schedule> {
    let mut row = Schedule {
        year: t.base_year,
        exemption: t.cpp.basic_exemption,
        ympe: t.cpp.ympe,
        yampe: t.cpp.yampe,
        cpp_ppm: ppm(t.cpp.rate_employee),
        first_ppm: ppm(t.first_additional),
        cpp2_ppm: ppm(t.cpp.cpp2_rate_employee),
        ei_ppm: ppm(t.ei.rate_employee),
        insurable: t.ei.maximum_insurable_earnings,
    };
    let mut all = vec![row];
    for change in t.changes {
        assert!(change.year > row.year, "payroll years must increase");
        row.year = change.year;
        row.ympe = change.ympe.unwrap_or(row.ympe);
        row.yampe = change.yampe.unwrap_or(row.yampe);
        row.cpp_ppm = change.cpp_employee.map(ppm).unwrap_or(row.cpp_ppm);
        row.ei_ppm = change.ei_employee.map(ppm).unwrap_or(row.ei_ppm);
        row.insurable = change.insurable.unwrap_or(row.insurable);
        all.push(row);
    }
    for p in &all {
        assert!(p.exemption < p.ympe && p.ympe < p.yampe && p.insurable > 0);
        assert!(p.first_ppm < p.cpp_ppm);
    }
    all
}

fn table(yaml: &str) -> Vec<Schedule> {
    rows(serde_yaml::from_str(yaml).expect("invalid Canadian contribution schedule"))
}

/// Employee schedules for the ITA § 118.7 credit and § 60(e.1) deduction:
/// the 2026 table, from which later years are projected, and its changes.
pub fn schedule() -> &'static [Schedule] {
    static TABLE: LazyLock<Vec<Schedule>> =
        LazyLock::new(|| table(include_str!("../../../../data/tax/ca/cpp_ei_2026.yaml")));
    &TABLE
}

/// Every row, oldest first: each earlier year's own table, then [`schedule`]
/// (ITA § 118.7).
pub fn rows_by_year() -> &'static [Schedule] {
    static ALL: LazyLock<Vec<Schedule>> = LazyLock::new(|| {
        let mut all = table(include_str!("../../../../data/tax/ca/cpp_ei_2025.yaml"));
        all.extend_from_slice(schedule());
        assert!(all.windows(2).all(|w| w[0].year < w[1].year));
        all
    });
    &ALL
}

/// The row in force for `year` (ITA § 118.7): its own, or the latest before
/// it, continued. A year before the first row has none.
pub fn in_force(year: i32) -> Option<&'static Schedule> {
    rows_by_year().iter().rev().find(|row| row.year <= year)
}

/// [`in_force`] for a year that has a row (ITA § 118.7).
pub fn projected(year: i32) -> &'static Schedule {
    in_force(year).unwrap_or_else(|| panic!("no payroll table for {year} or before"))
}
