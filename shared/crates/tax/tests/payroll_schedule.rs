//! Cross-check the data used by the executable, the Decimal API and Lean.
#[path = "../examples/support/payroll.rs"]
mod payroll;
use domain::currency::Currency;
use rust_decimal::Decimal;
use tax::ca::{cpp_ei, payroll::projected};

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
fn employee_premiums_at_and_above_the_insurable_limit() {
    // CEIC announced non-Quebec rates. 68,900 × 1.63% and 70,800 × 1.64%.
    for (year, limit, cents) in [(2026, 68_900, 112_307), (2027, 70_800, 116_112)] {
        for wage in [limit, limit + 1] {
            let paid = cpp_ei::ei_employee(Currency::new(Decimal::from(wage)), year).unwrap();
            assert_eq!(paid.contribution.amount(), Decimal::new(cents, 2));
        }
    }
    // Projections explicitly continue the last row. Exact-year lookups do not.
    assert_eq!(projected(2030).year, 2027);
    assert!(cpp_ei::ei_employee(Currency::new(Decimal::ONE), 2030).is_err());
}

#[test]
fn employee_cpp_at_both_2027_ceilings() {
    // CRA 2027 YMPE and YAMPE. ($76,700 - $3,500) × 5.75% = $4,209.
    // The next $10,700 × 4% adds $428. Only the original 4.75% is credited.
    for (wage, cents) in [(76_700, 420_900), (87_400, 463_700), (90_000, 463_700)] {
        let paid = cpp_ei::cpp_employee(Currency::new(Decimal::from(wage)), 2027).unwrap();
        assert_eq!(paid.contribution.amount(), Decimal::new(cents, 2));
        assert_eq!(paid.credit_base.amount(), Decimal::new(347_700, 2));
        assert_eq!(paid.deduction.amount(), Decimal::new(cents - 347_700, 2));
    }
}
