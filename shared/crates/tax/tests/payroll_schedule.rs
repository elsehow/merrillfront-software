//! Cross-check the data used by the executable, the Decimal API and Lean.
#[path = "../examples/support/payroll.rs"]
mod payroll;
use tax::ca::payroll::projected;

#[test]
fn the_lean_inputs_match_the_employee_schedule() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Payroll.lean");
    let expected = payroll::lean();
    assert!(
        source.contains(&expected),
        "Review the dated examples and regenerate the marked block with payroll_schedule --lean:\n{expected}"
    );
}

#[test]
fn the_2025_lean_inputs_match_that_year_s_row() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Payroll.lean");
    let expected = payroll::lean_of(2025);
    assert!(
        source.contains(&expected),
        "Regenerate the marked block with payroll_schedule --lean 2025:\n{expected}"
    );
}

#[test]
fn standard_ei_claims_round_at_half_dollars() {
    // EI Act ss. 6(2), 14. $10 per week × 55% is exactly $5.50.
    let p = projected(2026);
    assert_eq!(p.standard_weekly(51_999), 5);
    assert_eq!(p.standard_weekly(52_000), 6);
    assert_eq!(p.standard_weekly(u64::MAX), 729);
    assert_eq!(projected(2027).standard_weekly(u64::MAX), 749);
}

#[test]
fn the_2027_row_gives_the_published_maxima_and_a_worked_payment() {
    // CRA T4127, 124th Edition, effective January 1, 2027: $4,209.00, $428.00 and $1,161.12.
    use taxes::payroll::{Sofar, max_cpp, max_cpp2, max_ei, pay};
    let p = projected(2027).nominal();
    assert_eq!(
        (max_cpp(&p), max_cpp2(&p), max_ei(&p)),
        (420_900, 42_800, 116_112)
    );
    // An invented semi-monthly payment of $4,000.00, the year's first:
    // 5.75% of (4,000.00 - 145.83) is 221.614775, and 1.64% of 4,000.00 is 65.60.
    let none = Sofar {
        paid: 0,
        cpp: 0,
        cpp2: 0,
        ei: 0,
    };
    let after = pay(&p, 24, &none, 400_000);
    assert_eq!((after.cpp, after.cpp2, after.ei), (22_161, 0, 6_560));
}

#[test]
fn employee_premiums_at_the_insurable_limit() {
    use taxes::payroll::max_ei;
    // CEIC announced non-Quebec rates. 68,900 × 1.63% and 70,800 × 1.64%.
    for (year, cents) in [(2026, 112_307), (2027, 116_112)] {
        assert_eq!(max_ei(&projected(year).nominal()), cents);
    }
    // Projections explicitly continue the last row.
    assert_eq!(projected(2030).year, 2027);
}

#[test]
fn employee_cpp_at_both_2027_ceilings() {
    // CRA 2027 YMPE and YAMPE. ($76,700 - $3,500) × 5.75% = $4,209.
    // The next $10,700 × 4% adds $428.
    use taxes::payroll::{max_cpp, max_cpp2};
    let p = projected(2027).nominal();
    assert_eq!((max_cpp(&p), max_cpp2(&p)), (420_900, 42_800));
    assert_eq!(max_cpp(&p) + max_cpp2(&p), 463_700);
}
