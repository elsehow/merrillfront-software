//! The readable Lean figures of every vendored year and the Rust assessment
//! share their data. Independent worked returns remain in the Rust and Lean
//! suites.

use tax::engine::figures::YEARS;

#[path = "../examples/support/schedules.rs"]
mod schedules;

#[test]
fn canadian_lean_figures_match_the_assessment_inputs() {
    let source = include_str!("../../../spec/Merrillfront/Law/Canada/Rates.lean");
    for year in YEARS {
        let expected = schedules::canada(year);
        assert!(
            source.contains(&expected),
            "Regenerate the marked block with tax_schedules canada {year}:\n{expected}"
        );
    }
}

#[test]
fn us_lean_figures_match_the_assessment_inputs() {
    let source = include_str!("../../../spec/Merrillfront/Law/US/Rates.lean");
    for year in YEARS {
        let expected = schedules::us(year);
        assert!(
            source.contains(&expected),
            "Regenerate the marked block with tax_schedules us {year}:\n{expected}"
        );
    }
}
