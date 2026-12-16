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
fn canadian_inclusion_and_dividend_rates_agree_with_the_statutory_rules() {
    use rust_decimal::Decimal;
    use tax::ca::{bc, cap_gains, dividends};
    use tax::{engine::figures, income, numeraire::TableIndices};
    use taxes::canada::{self, Income};
    let cash = 1_000_000;
    let i = Income {
        eligible: cash,
        other: cash,
        gains: cash,
        employment: 0,
        pension: 0,
        arrangement: 0,
        cpp: 0,
        oas: 0,
        social_security: 0,
        rrsp: 0,
        rrif: 0,
        interest: 0,
        losses: 0,
        parental_ei: 0,
        top_up: 0,
    };
    let unit = Decimal::from(cash);
    assert_eq!(
        unit * cap_gains::inclusion_rate(2026).unwrap(),
        Decimal::from(canada::taxable_capital_gain(i.gains))
    );
    assert_eq!(
        unit * income::CA_MINIMUM_TAX_RATE,
        Decimal::from(canada::MINIMUM_RATE)
    );
    let eligible = canada::eligible_up(&i);
    let other = canada::other_up(&i);
    assert_eq!(
        dividends::eligible_dividend_grossed_up(unit, 2026).unwrap(),
        Decimal::from(cash + eligible)
    );
    assert_eq!(
        dividends::non_eligible_dividend_grossed_up(unit, 2026).unwrap(),
        Decimal::from(cash + other)
    );

    // The annual return applies exact fractions to the gross-up itself.
    // The separate credit API quotes a rounded rate on the grossed-up total.
    let rates = figures::canada_rates(TableIndices::BASE, Decimal::ONE).unwrap();
    let rate = |part: &canada::Part, other, eligible| {
        let credit = canada::dividend_credit(part, other, eligible);
        Decimal::from(credit) / Decimal::from(1_000_000 * (cash + other + eligible))
    };
    let one = Decimal::ONE;
    assert_eq!(
        dividends::eligible_dividend_tax_credit(one, 2026).unwrap(),
        rate(&rates.federal, 0, eligible).round_dp(6)
    );
    assert_eq!(
        dividends::non_eligible_dividend_tax_credit(one, 2026).unwrap(),
        rate(&rates.federal, other, 0).round_dp(6)
    );
    assert_eq!(
        bc::eligible_dividend_tax_credit(one, 2026).unwrap(),
        rate(&rates.province, 0, eligible).round_dp(4)
    );
    assert_eq!(
        bc::non_eligible_dividend_tax_credit(one, 2026).unwrap(),
        rate(&rates.province, other, 0).round_dp(4)
    );
}

#[test]
fn investment_surtax_agrees_at_each_filing_threshold_and_above_it() {
    use domain::currency::Currency;
    use rust_decimal::Decimal;
    use tax::us::{federal::FilingStatus::*, niit::compute_niit};
    use taxes::us::{self, Filing};
    let dollars = |cents: u128| Decimal::from(cents) / Decimal::ONE_HUNDRED;
    for (status, filing) in [
        (Single, Filing::Other),
        (HeadOfHousehold, Filing::Other),
        (MarriedSeparate, Filing::Separate),
        (MarriedJoint, Filing::Joint),
        (QualifyingSurvivingSpouse, Filing::Joint),
    ] {
        let threshold = us::threshold(filing);
        let investment = 1_000_000;
        for magi in [
            threshold - 1,
            threshold,
            threshold + investment / 2,
            threshold + 2 * investment,
        ] {
            let actual = compute_niit(
                Currency::new(dollars(magi)),
                Currency::new(dollars(investment)),
                status,
                2026,
            )
            .unwrap();
            assert_eq!(
                actual.amount(),
                dollars(us::niit(filing, magi, investment)),
                "{status:?} at {magi} cents"
            );
        }
    }
}
