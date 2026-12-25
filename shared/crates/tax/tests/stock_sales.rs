//! Invented cross-border dispositions. All amounts supplied to the trial
//! are dollars. Each linked row supplies both book gains in common cents.
use chrono::NaiveDate;
use rust_decimal::Decimal;
use tax::engine::facet::TaxFacet::*;
use tax::engine::{
    Sale, Sources,
    trial::{Trial, TrialPerson, TrialYear, trial_with_sales},
};

fn run(rows: Vec<Sale>, bank: i64) -> (TrialYear, Sources) {
    let money = |n: i128| Decimal::from_i128_with_scale(n, 2);
    let us = rows.iter().map(|s| s.us).sum();
    let ca = rows.iter().map(|s| s.canada).sum();
    let wage = Decimal::from(200_000);
    let t = Trial {
        year: 2026,
        joint: false,
        usd_per_cad: Decimal::ONE,
        us_losses: Default::default(),
        people: vec![TrialPerson {
            born: NaiveDate::from_ymd_opt(1980, 1, 1).unwrap(),
            us: vec![(EmploymentSalary, wage), (RealizedLTCGUS, money(us))],
            canada: vec![(EmploymentSalary, wage), (RealizedGainCA, money(ca))],
            canada_losses: Decimal::from(bank),
        }],
    };
    let (year, sources) = trial_with_sales(&t, &[rows]).unwrap();
    (year, sources[0])
}

#[test]
fn a_penny_of_net_gain_cannot_reclassify_an_offset_portfolio() {
    let close = |cent: i128| {
        run(
            vec![
                Sale::projection(10_000_000 + cent, 0, 10_000_000 + cent),
                Sale::projection(-10_000_000, -1_000_000, -10_000_000),
            ],
            0,
        )
    };
    let (flat, losses) = close(0);
    assert_eq!(
        (losses.treaty_gain, losses.foreign_loss),
        (10_000_000, 10_000_000)
    );
    for cent in [-1, 1] {
        let (year, sources) = close(cent);
        assert_eq!(sources.canadian_gain, 0);
        assert_eq!(sources.treaty_gain, (10_000_000 + cent) as u128);
        for change in [
            year.us_credit - flat.us_credit,
            year.us_minimum - flat.us_minimum,
            year.tax - flat.tax,
        ] {
            assert!(change.abs() <= Decimal::new(5, 2), "{change}");
        }
    }
}

#[test]
fn allocate_once_by_positive_canadian_gain_after_losses() {
    let a = Sale::projection(1_000_000, 2_000_000, 1_000_000);
    let b = Sale::projection(1_000_000, 10_000, 1_000_000);
    let (year, mixed) = run(vec![a, b], 0);
    assert_eq!(
        (mixed.canadian_gain, mixed.treaty_gain, mixed.estimated),
        (1_000_000, 1_000_000, 2)
    );
    let (reversed, other) = run(vec![b, a], 0);
    assert_eq!(mixed, other);
    assert_eq!(year, reversed);
    let (_, banked) = run(vec![a, b], 20_000);
    assert_eq!(banked.treaty_gain, 2_000_000);
    let (_, offset) = run(vec![a, b, Sale::projection(-100, -2_010_000, -100)], 0);
    assert_eq!((offset.treaty_gain, offset.foreign_loss), (2_000_000, 100));
}

#[test]
fn capital_gain_limit_examples_before_rate_adjustments() {
    // Reg. §1.904(b)-1(a)(4), Examples 1–3. The other category's net
    // loss does not by itself limit a positive category.
    use taxes::returns::{canadian_part, stock_reduction};
    assert_eq!(6000 - stock_reduction(6000, 3000, 2000), 4000);
    let admitted = 500 - stock_reduction(500, 0, 150 - 50);
    let first = canadian_part(admitted, 300, 500);
    assert_eq!((first, admitted - first), (240, 160));
    assert_eq!(4000 - stock_reduction(4000, 6000, 0), 4000);
    assert_eq!(canadian_part(1, 1, 2), 0);
    assert_eq!(canadian_part(0, 0, 0), 0);
}

#[test]
fn the_two_credit_limits_use_their_own_tax_and_the_same_sources() {
    // At $280,000 gross, a $5,000 US-only book gain occupies 1/56 of
    // both limits. No Canadian tax is allocated to that treaty basket.
    // The remaining $5,000 of gains has the full Canadian inclusion.
    let wage = Decimal::from(250_000);
    let dividends = Decimal::from(20_000);
    let t = Trial {
        year: 2026,
        joint: false,
        usd_per_cad: Decimal::ONE,
        us_losses: Default::default(),
        people: vec![TrialPerson {
            born: NaiveDate::from_ymd_opt(1980, 1, 1).unwrap(),
            us: vec![
                (EmploymentSalary, wage),
                (QualifiedDividendUS, dividends),
                (RealizedLTCGUS, Decimal::from(10_000)),
            ],
            canada: vec![
                (EmploymentSalary, wage),
                (QualifiedDividendUS, dividends),
                (RealizedGainCA, Decimal::from(10_000)),
            ],
            canada_losses: Decimal::ZERO,
        }],
    };
    let (year, rows) = trial_with_sales(
        &t,
        &[vec![
            Sale::projection(500_000, 1_000_000, 500_000),
            Sale::projection(500_000, 0, 500_000),
        ]],
    )
    .unwrap();
    assert_eq!(rows[0].treaty_gain, 500_000);
    // Regular schedule on $233,900 plus 15% on $30,000.
    let regular = Decimal::from(55_804);
    // 26% on ($250,000 - $90,100) plus 15% on $30,000.
    let tentative = Decimal::from(46_074);
    assert_eq!(year.us_regular, regular);
    // The return is not eligible to elect out of the rate differential
    // adjustment: taxable income less the gain passes §1's 32% band. The
    // limit's whole counts the $30,000 of gain and dividends at 15/37 of
    // itself, so the wages' basket bears more of the regular tax and its
    // Canadian tax credits more. Without the adjustment the regular tax left
    // was the dividends' $3,000 and 1/56 of the regular tax, $3,996.50.
    assert_eq!(regular - year.us_credit, Decimal::new(98653, 2));
    // The minimum tax credit excludes the regular treaty offset, and its own
    // limit adjusts too: the excess less the gain is within the 26% band, but
    // the regular adjustment exception fails. Its whole counts the $30,000 at
    // 15/28, $266,071.42; the wages' basket bears $250,000 of it and the
    // treaty basket $2,678.57 of its $5,000, crediting $43,291 and $463.83 of
    // the tentative tax. Counted whole, the US share was 5/56 of it.
    assert_eq!(
        regular - year.us_credit + year.us_minimum,
        tentative - Decimal::new(4_375_483, 2)
    );
    assert_eq!(year.us_niit, Decimal::from(1140));
}
