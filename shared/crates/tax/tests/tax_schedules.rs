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

// Some statutory rules occur in proofs, not in the annual rate tables.
// Check their public Decimal counterparts on amounts with no fractional cent.
#[test]
fn canadian_inclusion_rate_agrees_with_the_statutory_rule() {
    use rust_decimal::Decimal;
    use tax::ca::cap_gains;
    use taxes::canada;
    let cash = 1_000_000;
    assert_eq!(
        Decimal::from(cash) * cap_gains::inclusion_rate(2026).unwrap(),
        Decimal::from(canada::taxable_capital_gain(cash))
    );
}

#[test]
fn investment_surtax_parameters_agree_at_each_filing_status() {
    use rust_decimal::Decimal;
    use tax::us::{federal::FilingStatus::*, niit::parameters};
    use taxes::us::{self, Filing};
    let dollars = |cents: u128| Decimal::from(cents) / Decimal::ONE_HUNDRED;
    for (status, filing) in [
        (Single, Filing::Other),
        (HeadOfHousehold, Filing::Other),
        (MarriedSeparate, Filing::Separate),
        (MarriedJoint, Filing::Joint),
        (QualifyingSurvivingSpouse, Filing::Joint),
    ] {
        let (threshold, rate) = parameters(status);
        let cents = us::threshold(filing);
        assert_eq!(threshold, dollars(cents), "{status:?}");
        let investment = 1_000_000;
        assert_eq!(
            rate * dollars(investment),
            dollars(us::niit(filing, cents + investment, investment)),
            "{status:?}"
        );
    }
}
