//! The readable 2026 Lean figures and the Rust assessment share their data.
//! Independent worked returns remain in the Rust and Lean suites.

#[path = "../examples/support/schedules.rs"]
mod schedules;

#[test]
fn canadian_lean_figures_match_the_assessment_inputs() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Rates.lean");
    let expected = schedules::canada();
    assert!(
        source.contains(&expected),
        "Regenerate the marked block with tax_schedules canada:\n{expected}"
    );
}

#[test]
fn us_lean_figures_match_the_assessment_inputs() {
    let source = include_str!("../../../spec/Merrillfront/Law/US/Rates.lean");
    let expected = schedules::us();
    assert!(
        source.contains(&expected),
        "Regenerate the marked block with tax_schedules us:\n{expected}"
    );
}

#[test]
fn canadian_2025_lean_figures_match_the_assessment_inputs() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Rates.lean");
    let expected = schedules::canada_of(2025);
    assert!(
        source.contains(&expected),
        "Regenerate the marked block with tax_schedules canada 2025:\n{expected}"
    );
}

#[test]
fn us_2025_lean_figures_match_the_assessment_inputs() {
    let source = include_str!("../../../spec/Merrillfront/Law/US/Rates.lean");
    let expected = schedules::us_of(2025);
    assert!(
        source.contains(&expected),
        "Regenerate the marked block with tax_schedules us 2025:\n{expected}"
    );
}
