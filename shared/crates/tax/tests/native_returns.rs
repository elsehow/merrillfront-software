//! Invented production comparisons for the dated returns in CurrencyReturns.lean.
use cashflow::{
    CashflowEvent, CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet,
    SocialInsuranceFacet, TaxFacet,
};
use domain::{currency::Currency, id::MemberId, time::Date};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use tax::{
    engine::{
        Carried, Household,
        native::{NativeSettlement, Observation, Rate, TaxDates, TaxEvidence, Year, assess},
    },
    numeraire::TableIndices,
};

fn date(year: i32, month: u32, day: u32) -> Date {
    Date::from_ymd(year, month, day).unwrap()
}

fn observation(
    member: MemberId,
    facet: TaxFacet,
    currency: CurrencyFacet,
    amount: i64,
    at: Date,
    rate: Decimal,
) -> Observation {
    Observation {
        event: CashflowEvent::IncomeObserved {
            id: format!("{facet:?}").into(),
            category: "invented".into(),
            member,
            amount: Currency::new(Decimal::from(amount)),
            at,
            facets: FacetBag {
                category: CategoryFacet::Income,
                currency,
                path_dependence: PathDependenceFacet::Nominal,
                tax: facet,
                social_insurance: if facet == TaxFacet::EmploymentSalary {
                    SocialInsuranceFacet::CaCppEiEmployee
                } else {
                    SocialInsuranceFacet::None
                },
            },
        },
        usd_per_cad: Some(rate),
    }
}

#[test]
fn dated_views_match_the_lean_wage_and_cash_gain_example() {
    let member = MemberId::new();
    let household = Household::born_on(&[member], date(1990, 3, 2));
    let carried = Carried::none(1);
    let at = date(2026, 10, 5);
    let tax_date = date(2027, 4, 15);
    let spot = Decimal::new(75, 2);
    let observations = [
        observation(
            member,
            TaxFacet::EmploymentSalary,
            CurrencyFacet::Cad,
            80_000,
            at,
            spot,
        ),
        observation(
            member,
            TaxFacet::CurrencyInvestmentGainUS,
            CurrencyFacet::Usd,
            -500,
            at,
            spot,
        ),
        observation(
            member,
            TaxFacet::CurrencyCapitalGainCA,
            CurrencyFacet::Cad,
            150,
            at,
            spot,
        ),
        observation(
            member,
            TaxFacet::CurrencyCapitalGainCA,
            CurrencyFacet::Cad,
            150,
            at,
            spot,
        ),
    ];
    let mut tax = TaxEvidence {
        dates: BTreeMap::from([(
            member,
            TaxDates {
                us: tax_date,
                canada: tax_date,
                elects_payment_rate: false,
            },
        )]),
        spot_usd_per_cad: BTreeMap::from([(
            tax_date,
            Rate {
                numerator: 3,
                denominator: 4,
            },
        )]),
        average_usd_per_cad: Some(Rate {
            numerator: 7,
            denominator: 10,
        }),
    };
    let run = |tax: &TaxEvidence, observations: &[Observation]| {
        assess(
            &household,
            &Year {
                year: 2026,
                joint: false,
                joint_before: false,
                indices: TableIndices::BASE,
                observations,
                tax,
            },
            &carried,
        )
    };
    let assessed = run(&tax, &observations).unwrap();
    let us = &assessed.assessed.year.us[0];
    let ca = &assessed.assessed.year.canada[0];
    assert_eq!(us.agi, 5_950_000);
    assert_eq!(us.years[0].1.currency_loss, 50_000);
    assert_eq!(
        (ca.filed.income.employment, ca.filed.income.gains),
        (8_000_000, 10_000)
    );
    assert!(assessed.canada_due.amount() > Decimal::ZERO);

    // The tax payment quote is independent of the payment's source quote
    // and the annual average used for §986(a).
    let quote = tax.settlement_quote(tax_date, spot).unwrap();
    assert_eq!(
        NativeSettlement::at_payment_quote(Currency::new(Decimal::from(100)), quote)
            .unwrap()
            .amount(),
        Decimal::from(75)
    );
    assert!(tax.settlement_quote(at, spot).is_err());
    assert_eq!(
        NativeSettlement::at_payment_quote(
            Currency::new(Decimal::new(3, 2)),
            Rate {
                numerator: 5,
                denominator: 6,
            }
        )
        .unwrap()
        .amount(),
        Decimal::new(3, 2),
    );
    tax.average_usd_per_cad = Some(Rate {
        numerator: 1,
        denominator: 100,
    });
    let low_average = run(&tax, &observations).unwrap();
    assert!(low_average.us_due > assessed.us_due);
    assert_eq!(low_average.canada_due, assessed.canada_due);
    tax.dates.get_mut(&member).unwrap().elects_payment_rate = true;
    let elects_spot = run(&tax, &observations).unwrap();
    assert!(elects_spot.us_due < low_average.us_due);
    assert_eq!(elects_spot.canada_due, assessed.canada_due);

    let wrong = observation(
        member,
        TaxFacet::RealizedGainCA,
        CurrencyFacet::Usd,
        100,
        at,
        spot,
    );
    assert!(run(&tax, &[wrong]).is_err());
    let undated_basis = observation(member, TaxFacet::LTCG, CurrencyFacet::Usd, 100, at, spot);
    assert!(run(&tax, &[undated_basis]).is_err());
    let unsourced_interest = observation(
        member,
        TaxFacet::OrdinaryInterest,
        CurrencyFacet::Usd,
        100,
        at,
        spot,
    );
    assert!(
        run(&tax, &[unsourced_interest])
            .unwrap_err()
            .to_string()
            .contains("source evidence")
    );

    let mut fica = observations[0].clone();
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut fica.event {
        facets.social_insurance = SocialInsuranceFacet::UsFica;
    }
    assert!(
        run(&tax, &[fica])
            .unwrap_err()
            .to_string()
            .contains("US FICA")
    );

    let mut repriced = observations.to_vec();
    repriced[0] = observation(
        member,
        TaxFacet::EmploymentSalary,
        CurrencyFacet::Cad,
        40_000,
        at,
        Decimal::new(6, 1),
    );
    repriced.push(observation(
        member,
        TaxFacet::EmploymentSalary,
        CurrencyFacet::Cad,
        40_000,
        date(2026, 12, 12),
        Decimal::new(8, 1),
    ));
    let native = run(&tax, &repriced).unwrap();
    assert_eq!(native.assessed.year.us[0].agi, 5_550_000);
    assert_eq!(
        native.assessed.year.canada[0].filed.income.employment,
        8_000_000
    );
}

#[test]
fn the_annual_threshold_cannot_certify_two_individual_sales() {
    use tax::engine::native::assess_with_sale_taxes;

    let member = MemberId::new();
    let household = Household::born_on(&[member], date(1990, 3, 2));
    let carried = Carried::none(1);
    let at = date(2026, 10, 5);
    let paid = date(2027, 4, 15);
    let rate = Rate {
        numerator: 3,
        denominator: 4,
    };
    let tax = TaxEvidence {
        dates: BTreeMap::from([(
            member,
            TaxDates {
                us: paid,
                canada: paid,
                elects_payment_rate: true,
            },
        )]),
        spot_usd_per_cad: BTreeMap::from([(paid, rate)]),
        average_usd_per_cad: None,
    };
    let mut observations = [
        (TaxFacet::EmploymentSalary, CurrencyFacet::Cad, 200_000),
        (TaxFacet::RealizedLTCGUS, CurrencyFacet::Usd, 150),
        (TaxFacet::RealizedSTCGUS, CurrencyFacet::Usd, 450),
        (TaxFacet::RealizedGainCA, CurrencyFacet::Cad, 1_000),
    ]
    .map(|(facet, currency, amount)| {
        observation(member, facet, currency, amount, at, Decimal::new(75, 2))
    });
    let check = |rows: &[Observation], sales: &[(&str, u64)]| {
        let year = Year {
            year: 2026,
            joint: false,
            joint_before: false,
            indices: TableIndices::BASE,
            observations: rows,
            tax: &tax,
        };
        let payments = sales
            .iter()
            .map(|(id, paid)| (id.to_string(), *paid))
            .collect();
        assess_with_sale_taxes(&household, &year, &carried, &payments)
    };
    let (a, b) = ("RealizedLTCGUS", "RealizedSTCGUS");
    // CAD 80 converts to USD 60 in both cases. Each sale needs at least
    // 10% individually. Moving CAD 1 to the first disqualifies the second.
    let both = check(&observations, &[(a, 2_000), (b, 6_000)]).unwrap();
    let mixed = check(&observations, &[(a, 2_100), (b, 5_900)]).unwrap();
    assert_eq!(both.sources[0].canadian_gain, 60_000);
    assert_eq!(mixed.sources[0].canadian_gain, 15_000);
    assert_eq!(mixed.sources[0].treaty_gain, 45_000);
    assert_eq!(mixed.sources[0].estimated, 0);
    assert_eq!(both.us_before_credits, mixed.us_before_credits);
    assert_eq!(both.canada_due, mixed.canada_due);
    assert!(check(&observations, &[(a, 2_000)]).is_err());
    assert!(check(&observations, &[(a, 2_000), (b, 6_000), ("extra", 0)]).is_err());
    assert!(check(&observations, &[(a, 2_000), (b, 100_000_000)]).is_err());
    observations[2] = observations[1].clone();
    assert!(check(&observations, &[(a, 2_000)]).is_err());
}

#[test]
fn linked_stock_loss_has_its_own_test_and_needs_no_tax_payment() {
    use tax::engine::{
        LossRule,
        native::{SaleEvidence, SaleFact, assess_with_sale_evidence},
    };
    let member = MemberId::new();
    let at = date(2026, 8, 31);
    let when = date(2027, 4, 15);
    let rate = Decimal::new(75, 2);
    let household = Household::citizens_in_canada(&[(member, date(1984, 2, 1), None)]);
    let carried = Carried::opening(&household, &BTreeMap::new(), Decimal::ZERO, Decimal::ZERO);
    let tax = TaxEvidence {
        dates: BTreeMap::from([(
            member,
            TaxDates {
                us: when,
                canada: when,
                elects_payment_rate: true,
            },
        )]),
        spot_usd_per_cad: BTreeMap::from([(
            when,
            Rate {
                numerator: 3,
                denominator: 4,
            },
        )]),
        average_usd_per_cad: None,
    };
    let mut rows = [
        observation(
            member,
            TaxFacet::RealizedLTCGUS,
            CurrencyFacet::Usd,
            150,
            at,
            rate,
        ),
        observation(
            member,
            TaxFacet::RealizedSTCGUS,
            CurrencyFacet::Usd,
            -150,
            at,
            rate,
        ),
        observation(
            member,
            TaxFacet::RealizedGainCA,
            CurrencyFacet::Cad,
            -240,
            at,
            rate,
        ),
        observation(
            member,
            TaxFacet::RealizedGainCA,
            CurrencyFacet::Cad,
            240,
            at,
            rate,
        ),
    ];
    for (i, r) in rows.iter_mut().enumerate() {
        if let CashflowEvent::IncomeObserved { id, .. } = &mut r.event {
            *id = format!("s{i}").into();
        }
    }
    let year = Year {
        year: 2026,
        joint: false,
        joint_before: false,
        indices: TableIndices::BASE,
        observations: &rows,
        tax: &tax,
    };
    let check = |taxable_abroad, highest_rate_ppm, loss_id: &str| {
        let evidence = BTreeMap::from([
            (
                "s0".to_owned(),
                SaleEvidence {
                    canadian_id: "s3".into(),
                    fact: SaleFact::Gain { paid_cad: 0 },
                },
            ),
            (
                "s1".to_owned(),
                SaleEvidence {
                    canadian_id: loss_id.into(),
                    fact: SaleFact::Loss(LossRule {
                        taxable_abroad,
                        highest_rate_ppm,
                    }),
                },
            ),
        ]);
        assess_with_sale_evidence(&household, &year, &carried, &evidence)
    };
    let row = check(true, 100_000, "s2").unwrap().sources[0];
    assert_eq!(
        (row.treaty_gain, row.foreign_loss, row.estimated),
        (15_000, 15_000, 0)
    );
    assert_eq!(
        check(true, 99_999, "s2").unwrap().sources[0].domestic_loss,
        15_000
    );
    assert_eq!(
        check(false, 300_000, "s2").unwrap().sources[0].domestic_loss,
        15_000
    );
    assert!(check(true, 100_000, "s3").is_err());
    assert!(check(true, 100_000, "missing").is_err());
}

#[test]
fn domestic_stock_does_not_unlock_a_treaty_carry() {
    let member = MemberId::new();
    let mut household = Household::born_on(&[member], date(1990, 3, 2));
    household.people[0].resident_in_canada = false;
    let mut carry = Carried::none(1);
    carry.0[0].foreign.passive.resourced.left[0] = 100_000;
    let at = date(2026, 8, 31);
    let rate = Decimal::new(75, 2);
    let mut wages = observation(
        member,
        TaxFacet::EmploymentSalary,
        CurrencyFacet::Usd,
        100_000,
        at,
        rate,
    );
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut wages.event {
        facets.social_insurance = SocialInsuranceFacet::UsFica;
    }
    let observations = [
        wages,
        observation(
            member,
            TaxFacet::RealizedLTCGUS,
            CurrencyFacet::Usd,
            40_000,
            at,
            rate,
        ),
    ];
    let year = Year {
        year: 2026,
        joint: false,
        joint_before: false,
        indices: TableIndices::BASE,
        observations: &observations,
        tax: rate,
    };
    let run = |before| tax::engine::native::assess_modeled(&household, &year, before).unwrap();
    let no_credit = Carried::none(1);
    let empty = run(&no_credit);
    let seeded = run(&carry);
    assert!(seeded.assessed.year.canada.is_empty());
    assert_eq!(seeded.us_due, empty.us_due);
    assert_eq!(seeded.sources[0].treaty_gain, 0);
    assert_eq!(seeded.sources[0].canadian_gain, 0);
}

#[test]
fn canadian_minimum_tax_excludes_the_decedent_only_in_the_death_year() {
    let member = MemberId::new();
    let mut household = Household::born_on(&[member], date(1990, 3, 2));
    let carry = Carried::none(1);
    let at = date(2026, 8, 31);
    let rate = Decimal::new(75, 2);
    let observations = [observation(
        member,
        TaxFacet::RealizedGainCA,
        CurrencyFacet::Cad,
        1_000_000,
        at,
        rate,
    )];
    let year = Year {
        year: 2026,
        joint: false,
        joint_before: false,
        indices: TableIndices::BASE,
        observations: &observations,
        tax: rate,
    };
    let mut due = Vec::new();
    for death in [None, Some(date(2027, 1, 1)), Some(date(2026, 12, 31))] {
        household.people[0].died = death;
        let r = tax::engine::native::assess_modeled(&household, &year, &carry).unwrap();
        let final_year = death.is_some_and(|d| d.year() == 2026);
        assert_eq!(r.assessed.year.canada[0].filed.death_year, final_year);
        assert_eq!(r.carried.0[0].minimum.iter().sum::<u128>() == 0, final_year);
        due.push(r.canada_due.amount());
    }
    assert_eq!(due[0], due[1]);
    assert!(due[2] > Decimal::ZERO && due[2] < due[0]);
}
