//! Cross-check the data used by the executable, the Decimal API and Lean.
#[path = "../examples/support/payroll.rs"]
mod payroll;
use tax::ca::payroll::in_force;

#[test]
fn the_lean_inputs_match_the_employee_schedule() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Payroll.lean");
    let expected = payroll::lean();
    assert!(
        source.contains(&expected),
        "Review the dated examples and regenerate the marked block with payroll_schedule:\n{expected}"
    );
}

#[test]
fn the_2025_lean_inputs_match_that_year_s_row() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Payroll.lean");
    let expected = payroll::lean_of(2025);
    assert!(
        source.contains(&expected),
        "Regenerate the marked block with payroll_schedule 2025:\n{expected}"
    );
}

#[test]
fn a_year_s_contributions_stop_at_the_published_maxima() {
    use taxes::canada::payroll::contributions;
    // CPP to the first ceiling, CPP2 to the second, and EI. 2026: CRA; CEIC. 2027: CRA T4127,
    // 124th Edition: $4,209.00, $428.00 and $1,161.12.
    for (year, first, second, cpp, cpp2, ei) in [
        (2026, 7_460_000, 8_500_000, 423_045, 41_600, 112_307),
        (2027, 7_670_000, 8_740_000, 420_900, 42_800, 116_112),
    ] {
        let p = in_force(year);
        // What tops up a parent's benefit is wages for the CPP, and not for EI.
        assert_eq!(contributions(&p, first, first), cpp);
        assert_eq!(contributions(&p, second, second), cpp + cpp2);
        assert_eq!(contributions(&p, second + 1_000_000, 0), cpp + cpp2 + ei);
    }
    // Projections explicitly continue the last row.
    assert_eq!(in_force(2030), in_force(2027));
}
