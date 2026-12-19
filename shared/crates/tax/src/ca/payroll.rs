//! Dated employee contribution and standard benefit parameters outside Quebec.
//! Base amounts are Canadian dollars. Apply table indices and FX only once,
//! at the point that constructs the tax return. See data/tax/ca/cpp_ei_2026.yaml.

use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::sync::LazyLock;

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
    pub replacement_ppm: u32,
    pub weekly: u32,
}

impl Schedule {
    /// The row in nominal Canadian cents, as the proved payroll code reads it
    /// (`taxes::payroll`): what an employer deducts from each payment, the
    /// year's maxima and the weekly benefit. The same figures as the
    /// ITA § 118.7 credit and § 60(e.1) deduction use.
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

    /// EI Act ss. 14 and 17 (`taxes::payroll::weekly_benefit`). Benefits enter income under ITA § 56(1)(a)(iv).
    /// The projection uses level weekly pay. Earnings here are annual CAD cents; the benefit is whole dollars.
    pub fn standard_weekly(&self, annual_cents: u64) -> u32 {
        let weekly = taxes::payroll::weekly_benefit(
            &self.nominal(),
            self.replacement_ppm.into(),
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
    first_additional: Decimal,
    standard_replacement: Decimal,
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
        replacement_ppm: ppm(t.standard_replacement),
        weekly: 0,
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
    for p in &mut all {
        assert!(p.exemption < p.ympe && p.ympe < p.yampe && p.insurable > 0);
        assert!(p.first_ppm < p.cpp_ppm);
        p.weekly = p.standard_weekly(u64::MAX);
    }
    all
}

/// Employee schedules for the ITA § 118.7 credit and § 60(e.1) deduction.
pub fn schedule() -> &'static [Schedule] {
    static TABLE: LazyLock<Vec<Schedule>> = LazyLock::new(|| {
        let yaml = include_str!("../../../../data/tax/ca/cpp_ei_2026.yaml");
        rows(serde_yaml::from_str(yaml).expect("invalid Canadian contribution schedule"))
    });
    &TABLE
}

/// Continue the latest known row. Earlier simulated periods use the model's
/// base year, as with the other projected return tables (ITA § 118.7).
pub fn projected(year: i32) -> &'static Schedule {
    let entries = schedule();
    entries
        .iter()
        .rev()
        .find(|row| row.year <= year)
        .unwrap_or(&entries[0])
}
