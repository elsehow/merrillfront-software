//! Which figures assess a year. That each vendored year's own are the
//! specification's is `tax_schedules.rs` and `payroll_schedule.rs`.

use rust_decimal::Decimal;
use tax::engine::figures::{YEAR, stated, tables_on};

/// A run's tables are a vendored year's, no later than the year assessed, and
/// a run opening in 2026 assesses every later year on 2026's.
#[test]
fn a_run_reads_only_its_opening_years_tables() {
    for (table, year) in [(2024, 2026), (2027, 2026), (2028, 2030)] {
        assert!(tables_on(table, year).is_err());
    }
    assert_ne!(
        tables_on(2026, 2027).unwrap(),
        tables_on(2027, 2027).unwrap()
    );
    let later = stated(YEAR + 1, Decimal::ONE).unwrap();
    assert_eq!(tables_on(YEAR, YEAR + 1).unwrap(), (later.us, later.canada));
}

/// The deduction for seniors ends after 2028; no other US figure changes.
#[test]
fn the_senior_deduction_ends_after_2028() {
    let of = |year| tables_on(2026, year).unwrap().0;
    let mut expected = of(2026);
    assert_eq!(expected.senior, 600_000);
    assert_eq!(of(2028), expected);
    expected.senior = 0;
    for year in [2029, 2055] {
        assert_eq!(of(year), expected);
    }
}

/// Canada Pension Plan, Schedule 1 as amended by 2026 c. 22, ss. 42–43: a run
/// opening in 2026 pays 2027's enacted contributions from 2027 on.
#[test]
fn cpp_and_ei_follow_the_enacted_year() {
    let of = |year| tables_on(2026, year).unwrap().1.payroll;
    assert_ne!(of(2026), of(2027));
    assert_eq!(of(2027), of(2030));
    assert_eq!(of(2027), tables_on(2027, 2027).unwrap().1.payroll);
}

/// Every Canadian amount is converted at the quote, a reciprocal's held to 18
/// digits; no rate is. What is not a positive quote is refused.
#[test]
fn canadian_amounts_move_with_the_quote() {
    let at = |quote| stated(2026, quote).map(|s| s.canada);
    let cad = at(Decimal::ONE).unwrap();
    let half = at(Decimal::new(5, 1)).unwrap();
    assert_eq!(half.federal.basic * 2, cad.federal.basic);
    assert_eq!(half.payroll.exemption * 2, cad.payroll.exemption);
    assert_eq!(half.federal.schedule.top, cad.federal.schedule.top);
    let usd = at(Decimal::ONE / Decimal::new(137, 2)).unwrap();
    let insurable = cad.payroll.insurable;
    assert_eq!(usd.payroll.insurable, (insurable * 100 + 68) / 137);
    for refused in [Decimal::ZERO, Decimal::NEGATIVE_ONE] {
        assert!(at(refused).is_err());
    }
}
