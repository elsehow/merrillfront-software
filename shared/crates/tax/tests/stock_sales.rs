//! Invented cross-border sales. All amounts supplied to the trial are
//! dollars; each sale's gains are given in cents, the US's and Canada's.
//!
//! §865(g)(2) asks of each sale whether at least 10% tax was paid abroad on it.
//! The law here asks it once of a person's gains of the year together
//! (`Member.gainsArise`), so where Canada counts some of a year's gains and not
//! others the tax can be below the statute's, which stands beside each figure.
use chrono::NaiveDate;
use rust_decimal::Decimal;
use tax::engine::facet::TaxFacet::*;
use tax::engine::trial::{Trial, TrialPerson, TrialYear, assess};

/// A year with wages, dividends and sales, and Canadian losses carried in.
fn year(wage: i64, dividends: i64, sales: &[(i64, i64)], bank: i64) -> TrialYear {
    let cents = |n: i64| Decimal::new(n, 2);
    let (wage, dividends) = (Decimal::from(wage), Decimal::from(dividends));
    let paid = [(EmploymentSalary, wage), (QualifiedDividendUS, dividends)];
    let (mut us, mut canada) = (paid.to_vec(), paid.to_vec());
    us.extend(sales.iter().map(|s| (RealizedLTCGUS, cents(s.0))));
    canada.extend(sales.iter().map(|s| (RealizedGainCA, cents(s.1))));
    assess(&Trial {
        year: 2026,
        joint: false,
        usd_per_cad: Decimal::ONE,
        us_losses: Default::default(),
        people: vec![TrialPerson {
            born: NaiveDate::from_ymd_opt(1980, 1, 1).unwrap(),
            us,
            canada,
            canada_losses: Decimal::from(bank),
        }],
    })
    .unwrap()
}

fn sold(sales: &[(i64, i64)], bank: i64) -> TrialYear {
    year(200_000, 0, sales, bank)
}

#[test]
fn a_penny_of_net_gain_cannot_reclassify_an_offset_portfolio() {
    let close = |cent: i64| sold(&[(10_000_000 + cent, 0), (-10_000_000, -1_000_000)], 0);
    let flat = close(0);
    // The statute's, too: Canada taxes neither sale.
    assert_eq!(flat.tax, Decimal::new(7_597_034, 2));
    for cent in [-1, 1] {
        let year = close(cent);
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
fn gains_arise_where_the_tax_on_all_of_them_says() {
    let (a, b) = ((1_000_000, 2_000_000), (1_000_000, 10_000));
    let mixed = sold(&[a, b], 0);
    // Canada's tax is above 10% of both sales' gain together, and not of the
    // second's: asked of each sale, $69,906.06.
    assert_eq!(mixed.tax, Decimal::new(6_911_823, 2));
    assert_eq!(mixed, sold(&[b, a], 0));
    // Canadian losses carried in leave nothing to tax, so both arise in the US;
    // so do a year's own, while the US's loss of $1 is foreign. The statute's,
    // too.
    assert_eq!(sold(&[a, b], 20_000).tax, Decimal::new(6_612_077, 2));
    let offset = sold(&[a, b, (-100, -2_010_000)], 0);
    assert_eq!(offset.tax, Decimal::new(6_809_780, 2));
}

#[test]
fn capital_gain_limit_examples_before_rate_adjustments() {
    // Reg. §1.904(b)-1(a)(4), Examples 1–3. The other category's net
    // loss does not by itself limit a positive category.
    use taxes::{schedule::share, us::stock_sales::stock_reduction};
    assert_eq!(6000 - stock_reduction(6000, 3000, 2000), 4000);
    let admitted = 500 - stock_reduction(500, 0, 150 - 50);
    let first = share(admitted, 300, 500);
    assert_eq!((first, admitted - first), (240, 160));
    assert_eq!(4000 - stock_reduction(4000, 6000, 0), 4000);
    assert_eq!(share(1, 1, 2), 0);
    assert_eq!(share(0, 0, 0), 0);
}

#[test]
fn the_two_credit_limits_use_their_own_tax_and_the_same_sources() {
    let year = year(250_000, 20_000, &[(500_000, 1_000_000), (500_000, 0)], 0);
    // Regular schedule on $233,900 plus 15% on $30,000.
    let regular = Decimal::from(55_804);
    // 26% on ($250,000 - $90,100) plus 15% on $30,000.
    let tentative = Decimal::from(46_074);
    assert_eq!(year.us_regular, regular);
    // The return is not eligible to elect out of the rate differential
    // adjustment: taxable income less the gain passes §1's 32% band. The
    // limit's whole counts the $30,000 of gain and dividends at 15/37 of
    // itself, $246,062.16 of taxable income; the wages' basket bears $235,625
    // of it and the gains', all arising in Canada, $3,479.05, crediting
    // $53,436.97 and $789 of the regular tax. The treaty credits what the
    // dividends' 1/14 of that tax is above 15% of them, $986.
    assert_eq!(regular - year.us_credit, Decimal::new(59_203, 2));
    // The minimum tax credit excludes the regular treaty offset, and its own
    // limit adjusts too: the excess less the gain is within the 26% band, but
    // the regular adjustment exception fails. Its whole counts the $30,000 at
    // 15/28, $266,071.42; the wages' basket bears $250,000 of it and the
    // gains' $5,357.14, crediting $43,291 and $927.66 of the tentative tax.
    assert_eq!(
        regular - year.us_credit + year.us_minimum,
        tentative - Decimal::new(4_421_866, 2)
    );
    // Asked of each sale, the second's gain arises in the US: $99,106.90.
    assert_eq!(year.tax, Decimal::new(9_864_307, 2));
    assert_eq!(year.us_niit, Decimal::from(1140));
}
