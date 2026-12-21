//! Dated employee contribution and standard benefit parameters outside Quebec.
//! Base amounts are Canadian dollars. Apply table indices and FX only once,
//! at the point that constructs the tax return. See data/tax/ca/cpp_ei_2025.yaml
//! and data/tax/ca/cpp_ei_2026.yaml.

use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::sync::LazyLock;

/// A year's row. `None` is a figure the year's sources do not state: CPP2's
/// ceiling (`yampe`) and rate, the first additional rate within `cpp_ppm`, and
/// EI's standard benefit rate. Such a row assesses no wages above the basic
/// exemption, where the unstated figures would apply.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Schedule {
    pub year: i32,
    pub exemption: u32,
    pub ympe: u32,
    pub yampe: Option<u32>,
    pub cpp_ppm: u32,
    pub first_ppm: Option<u32>,
    pub cpp2_ppm: Option<u32>,
    pub ei_ppm: u32,
    pub insurable: u32,
    pub replacement_ppm: Option<u32>,
    pub weekly: Option<u32>,
}

impl Schedule {
    /// The row in nominal Canadian cents, as the proved payroll code reads it
    /// (`taxes::payroll`), if it states every figure: what an employer
    /// deducts from each payment, the year's maxima and the weekly benefit.
    /// The same figures as the ITA § 118.7 credit and § 60(e.1) deduction use.
    pub fn stated(&self) -> Option<taxes::canada::Payroll> {
        let cents = |cad: u32| u128::from(cad) * 100;
        let (yampe, first, second) = (self.yampe?, self.first_ppm?, self.cpp2_ppm?);
        Some(taxes::canada::Payroll {
            exemption: cents(self.exemption),
            contributory: cents(self.ympe - self.exemption),
            additional: cents(yampe - self.ympe),
            insurable: cents(self.insurable),
            base: (self.cpp_ppm - first).into(),
            first: first.into(),
            second: second.into(),
            ei: self.ei_ppm.into(),
        })
    }

    /// [`Self::stated`] of a row that states every figure (ITA § 118.7).
    pub fn nominal(&self) -> taxes::canada::Payroll {
        self.stated()
            .unwrap_or_else(|| panic!("the {} payroll row leaves figures unstated", self.year))
    }

    /// EI Act ss. 14 and 17 (`taxes::payroll::weekly_benefit`). Benefits enter income under ITA § 56(1)(a)(iv).
    /// The projection uses level weekly pay. Earnings here are annual CAD cents; the benefit is whole dollars.
    pub fn standard_weekly(&self, annual_cents: u64) -> u32 {
        let replacement = self
            .replacement_ppm
            .unwrap_or_else(|| panic!("the {} payroll row states no benefit rate", self.year));
        let weekly = taxes::payroll::weekly_benefit(
            &self.nominal(),
            replacement.into(),
            annual_cents.into(),
        );
        u32::try_from(weekly).expect("a weekly benefit fits in whole dollars")
    }
}

#[derive(Deserialize)]
struct Table {
    base_year: i32,
    cpp: Cpp,
    ei: Ei,
    first_additional: Option<Decimal>,
    standard_replacement: Option<Decimal>,
    changes: Vec<Change>,
}
#[derive(Deserialize)]
struct Cpp {
    basic_exemption: u32,
    ympe: u32,
    yampe: Option<u32>,
    rate_employee: Decimal,
    cpp2_rate_employee: Option<Decimal>,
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
        first_ppm: t.first_additional.map(ppm),
        cpp2_ppm: t.cpp.cpp2_rate_employee.map(ppm),
        ei_ppm: ppm(t.ei.rate_employee),
        insurable: t.ei.maximum_insurable_earnings,
        replacement_ppm: t.standard_replacement.map(ppm),
        weekly: None,
    };
    let mut all = vec![row];
    for change in t.changes {
        assert!(change.year > row.year, "payroll years must increase");
        row.year = change.year;
        row.ympe = change.ympe.unwrap_or(row.ympe);
        row.yampe = change.yampe.or(row.yampe);
        row.cpp_ppm = change.cpp_employee.map(ppm).unwrap_or(row.cpp_ppm);
        row.ei_ppm = change.ei_employee.map(ppm).unwrap_or(row.ei_ppm);
        row.insurable = change.insurable.unwrap_or(row.insurable);
        all.push(row);
    }
    for p in &mut all {
        assert!(p.exemption < p.ympe && p.yampe.is_none_or(|y| p.ympe < y) && p.insurable > 0);
        assert!(p.first_ppm.is_none_or(|f| f < p.cpp_ppm));
        if p.replacement_ppm.is_some() && p.stated().is_some() {
            p.weekly = Some(p.standard_weekly(u64::MAX));
        }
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
