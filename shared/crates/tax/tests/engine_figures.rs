//! Which figures assess a year. That each vendored year's own are the
//! specification's is `tax_schedules.rs` and `payroll_schedule.rs`.

use rust_decimal::Decimal;
use tax::engine::figures::stated;

/// The deduction for seniors ends after 2028; no other US figure changes.
#[test]
fn the_senior_deduction_ends_after_2028() {
    let of = |year| stated(year, Decimal::ONE).unwrap().us;
    let mut expected = of(2027);
    assert_eq!(expected.senior, 600_000);
    assert_eq!(of(2028), expected);
    expected.senior = 0;
    for year in [2029, 2055] {
        assert_eq!(of(year), expected);
    }
}

/// Canada Pension Plan, Schedule 1 as amended by 2026 c. 22, ss. 42–43: 2027's
/// enacted contributions are paid from 2027 on.
#[test]
fn cpp_and_ei_follow_the_enacted_year() {
    let of = |year| stated(year, Decimal::ONE).unwrap().canada.payroll;
    assert_ne!(of(2026), of(2027));
    assert_eq!(of(2027), of(2030));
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
