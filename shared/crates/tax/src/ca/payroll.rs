//! Dated employee contribution parameters outside Quebec, from
//! `data/tax/ca/cpp_ei_2025.yaml` and `data/tax/ca/cpp_ei_2026.yaml`, as the
//! proved engine reads them (`taxes::canada::payroll::Payroll`), in Canadian cents.

use crate::engine::figures::millionths;
use rust_decimal::Decimal;
use serde::Deserialize;
use std::sync::LazyLock;
use taxes::canada::payroll::Payroll;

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
/// What a later year changes of the one before it.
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

/// Every year with a row of its own (ITA § 118.7), oldest first: 2025's table,
/// then 2026's with its changes, from which later years are projected.
pub static ROWS: LazyLock<Vec<(i32, Payroll)>> = LazyLock::new(|| {
    let mut rows = Vec::new();
    for yaml in [
        include_str!("../../../../data/tax/ca/cpp_ei_2025.yaml"),
        include_str!("../../../../data/tax/ca/cpp_ei_2026.yaml"),
    ] {
        let t: Table = serde_yaml::from_str(yaml).expect("a vendored payroll table");
        let cents = |cad: u32| u128::from(cad) * 100;
        let exemption = cents(t.cpp.basic_exemption);
        let (mut ympe, mut yampe) = (cents(t.cpp.ympe), cents(t.cpp.yampe));
        let first = millionths(t.first_additional);
        let mut row = Payroll {
            exemption,
            contributory: ympe - exemption,
            additional: yampe - ympe,
            insurable: cents(t.ei.maximum_insurable_earnings),
            base: millionths(t.cpp.rate_employee) - first,
            first,
            second: millionths(t.cpp.cpp2_rate_employee),
            ei: millionths(t.ei.rate_employee),
        };
        rows.push((t.base_year, row));
        for change in t.changes {
            ympe = change.ympe.map_or(ympe, cents);
            yampe = change.yampe.map_or(yampe, cents);
            row.contributory = ympe - exemption;
            row.additional = yampe - ympe;
            row.insurable = change.insurable.map_or(row.insurable, cents);
            row.base = change
                .cpp_employee
                .map_or(row.base, |r| millionths(r) - first);
            row.ei = change.ei_employee.map_or(row.ei, millionths);
            rows.push((change.year, row));
        }
    }
    assert!(rows.is_sorted_by(|a, b| a.0 < b.0), "payroll years rise");
    rows
});

/// The row in force for `year` (ITA § 118.7): its own, or the latest before
/// it, continued.
pub fn in_force(year: i32) -> Payroll {
    let row = ROWS.iter().rev().find(|(from, _)| *from <= year);
    row.unwrap_or_else(|| panic!("no payroll table for {year} or before"))
        .1
}
