use cashflow::{
    CashflowEvent, CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, TaxFacet,
};
use domain::{
    currency::{CAD, Currency, USD},
    id::MemberId,
    time::Date,
};
use rust_decimal::Decimal;
use tax::{
    Jurisdiction, TaxReturnProjection, TaxYear, lines,
    numeraire::{NominalReturnProjection, PriceLevel},
};

fn fact(member: MemberId, year: i32, amount: i64) -> CashflowEvent {
    CashflowEvent::IncomeObserved {
        id: "qualified-currency-disposition".into(),
        category: "investment".into(),
        member,
        amount: Currency::<USD>::new(Decimal::from(amount)),
        at: Date::from_ymd(year, 10, 2).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::TaxObservation,
            path_dependence: PathDependenceFacet::Nominal,
            tax: TaxFacet::CurrencyCapitalGainCA,
            social_insurance: Default::default(),
            currency: CurrencyFacet::Cad,
        },
    }
}
fn gain(p: &TaxReturnProjection<CAD>, year: i32) -> Decimal {
    let ret = p.return_for_year(TaxYear(year));
    ret.line(
        ret.jurisdiction
            .resolve_line_key(TaxFacet::CurrencyCapitalGainCA)
            .as_str(),
    )
    .amount()
}

#[test]
fn annual_net_reverses_prior_inclusion_and_does_not_exempt_stock_gains() {
    let member = MemberId::new();
    for jurisdiction in [Jurisdiction::Ca, Jurisdiction::Bc] {
        let mut p = TaxReturnProjection::<CAD>::new_for_member(jurisdiction, member);
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        for (amount, expected) in [(150, 0), (100, 50), (-75, 0), (-500, -125)] {
            let event = fact(member, 2026, amount);
            p.observe(&event);
            us.observe(&event);
            assert_eq!(gain(&p, 2026), Decimal::from(expected));
        }
        let mut stock = fact(member, 2026, 1000);
        if let CashflowEvent::IncomeObserved { facets, .. } = &mut stock {
            facets.tax = TaxFacet::RealizedGainCA;
        }
        p.observe(&stock);
        assert_eq!(
            gain(&p, 2026),
            Decimal::from(if jurisdiction == Jurisdiction::Ca {
                875
            } else {
                -125
            })
        );
        if jurisdiction == Jurisdiction::Bc {
            assert_eq!(
                p.return_for_year(TaxYear(2026))
                    .line(
                        jurisdiction
                            .resolve_line_key(TaxFacet::RealizedGainCA)
                            .as_str()
                    )
                    .amount(),
                Decimal::from(1000)
            );
        }
        assert!(us.return_for_year(TaxYear(2026)).line_items.is_empty());
    }
}

#[test]
fn allowance_is_separate_per_person_and_year_even_in_an_aggregate_view() {
    let alice = MemberId::new();
    let bob = MemberId::new();
    let mut aggregate = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    let mut alice_only = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, alice);
    for event in [
        fact(alice, 2026, 250),
        fact(bob, 2026, 250),
        fact(alice, 2027, 150),
    ] {
        aggregate.observe(&event);
        alice_only.observe(&event);
    }
    assert_eq!(gain(&aggregate, 2026), Decimal::from(100));
    assert_eq!(gain(&alice_only, 2026), Decimal::from(50));
    assert_eq!(gain(&aggregate, 2027), Decimal::ZERO);
    let mut forecast = aggregate.clone();
    forecast.observe(&fact(alice, 2027, 100));
    assert_eq!(gain(&forecast, 2027), Decimal::from(50));
    assert_eq!(gain(&aggregate, 2027), Decimal::ZERO);
}

#[test]
fn source_nominal_units_apply_allowance_before_return_reexpression() {
    let member = MemberId::new();
    let mut p = NominalReturnProjection::new(TaxReturnProjection::<CAD>::new_for_member(
        Jurisdiction::Ca,
        member,
    ));
    let mut event = fact(member, 2026, 100);
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut event {
        facets.path_dependence = PathDependenceFacet::Independent;
    }
    p.observe_accounted(
        &event,
        cashflow::accounting::AccountingValuation::new(Decimal::from(3), Decimal::new(5, 1))
            .unwrap(),
    );
    let year = p.return_for_year(TaxYear(2026));
    assert_eq!(
        year.as_nominal().line(lines::CA_T1_LINE_12700).amount(),
        Decimal::from(100)
    );
    assert_eq!(
        year.at_index(PriceLevel::new(Decimal::from(2)).unwrap())
            .line(lines::CA_T1_LINE_12700)
            .amount(),
        Decimal::from(50)
    );
    let mut event = fact(member, 2026, -50);
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut event {
        facets.path_dependence = PathDependenceFacet::Independent;
    }
    p.observe_accounted(
        &event,
        cashflow::accounting::AccountingValuation::new(Decimal::from(2), Decimal::new(8, 1))
            .unwrap(),
    );
    assert_eq!(
        p.return_for_year(TaxYear(2026))
            .as_nominal()
            .line(lines::CA_T1_LINE_12700)
            .amount(),
        Decimal::ZERO
    );
}

#[test]
#[should_panic(expected = "currency gains require nominal tax accounting")]
fn unwrapped_real_dollars_cannot_consume_a_nominal_allowance() {
    let member = MemberId::new();
    let mut event = fact(member, 2026, 300);
    if let CashflowEvent::IncomeObserved { facets, .. } = &mut event {
        facets.path_dependence = PathDependenceFacet::Independent;
    }
    TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member).observe(&event);
}

#[test]
fn opening_year_currency_history_uses_the_same_annual_allowance() {
    let member = MemberId::new();
    let CashflowEvent::IncomeObserved { mut facets, .. } = fact(member, 2026, 0) else {
        unreachable!()
    };
    facets.path_dependence = PathDependenceFacet::Independent;
    let opening = CashflowEvent::TaxYearOpening {
        as_of: Date::from_ymd(2026, 10, 2).unwrap(),
        income: vec![cashflow::event::OpeningTaxIncome {
            member,
            usd: Currency::zero(),
            cad: Currency::new(Decimal::from(350)),
            facets,
        }],
        tax_paid_usd: Currency::zero(),
        tax_paid_cad: Default::default(),
        provenance: "synthetic nominal currency-history fixture".into(),
    };
    let mut p = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
    p.observe(&opening);
    assert_eq!(gain(&p, 2026), Decimal::from(150));
    p.observe(&fact(member, 2026, 250));
    assert_eq!(gain(&p, 2026), Decimal::from(400));
}

#[test]
fn proved_exchange_and_disposition_boundaries() {
    use taxes::currency::{canada_net, convert, proceeds, us_recognized};
    assert_eq!(proceeds(1, 1, 2), Some(0));
    assert_eq!(
        proceeds(u64::MAX, u32::MAX, u32::MAX),
        Some(u64::MAX.into())
    );
    assert_eq!(proceeds(1, 1, 0), None);
    assert_eq!(proceeds(1, 0, 1), None);
    assert_eq!(convert(1, 1, 2), Some(1));
    assert_eq!(convert(500_000, 7_400, 10_000), Some(370_000));
    assert_eq!(convert(u64::MAX, u32::MAX, u32::MAX), Some(u64::MAX.into()));
    assert_eq!(convert(1, 1, 0), None);
    assert_eq!(convert(1, 0, 1), None);
    for amount in [-20001, -20000, 0, 20000, 20001] {
        assert_eq!(us_recognized(false, amount), amount);
        assert_eq!(
            us_recognized(true, amount),
            if amount > 20000 { amount } else { 0 }
        );
        assert_eq!(
            canada_net(amount),
            amount.signum() * (amount.abs() - 20000).max(0)
        );
    }
}

#[test]
fn carry_translation_keeps_high_precision_quotes_and_refuses_invalid_rates() {
    use tax::engine::{Carried, figures::translate_cents};
    let above = Decimal::new(5_000_000_001, 10);
    let below = Decimal::new(4_999_999_999, 10);
    assert_eq!(translate_cents(1, above, false), Some(1));
    assert_eq!(
        tax::engine::figures::exchange_cents(1, above, false),
        Some(0)
    );
    assert_eq!(
        tax::engine::figures::exchange_cents(1, above, true),
        Some(1)
    );
    assert_eq!(translate_cents(1, below, false), Some(0));
    assert_eq!(translate_cents(3, Decimal::TWO, true), Some(2));
    assert_eq!(translate_cents(u128::MAX, Decimal::TWO, false), None);
    assert!(Carried(vec![]).in_us_cents(Decimal::ZERO).is_err());
    let mut carry = taxes::returns::carry_none(1);
    carry.owing = 3;
    carry.us_losses.short = 10;
    let converted = Carried(vec![carry])
        .in_us_cents(Decimal::new(5, 1))
        .unwrap();
    assert_eq!(converted[0].owing, 2);
    assert_eq!(converted[0].us_losses.short, 10);
}

#[test]
fn us_currency_results_are_ordinary_and_do_not_consume_capital_losses() {
    use tax::engine::trial::{Trial, TrialPerson, trial};
    let year = |net: i64, year: i32| {
        trial(&Trial {
            year,
            usd_per_cad: Decimal::new(8, 1),
            joint: false,
            people: vec![TrialPerson {
                born: Date::from_ymd(1955, 1, 1).unwrap(),
                us: vec![
                    (TaxFacet::EmploymentSalary, Decimal::from(65_000)),
                    (TaxFacet::CurrencyInvestmentGainUS, Decimal::from(net)),
                ],
                canada: vec![],
                canada_losses: Decimal::ZERO,
            }],
            us_losses: (Decimal::ZERO, Decimal::from(10_000)),
        })
        .unwrap()
    };
    let wages = year(0, 2028);
    let loss = year(-5_000, 2028);
    let gain = year(5_000, 2028);
    assert_eq!(wages.us_agi, Decimal::from(62_000));
    assert_eq!(loss.us_agi, Decimal::from(57_000));
    assert_eq!(gain.us_agi, Decimal::from(67_000));
    assert_eq!(loss.us_losses, wages.us_losses);
    assert_eq!(gain.us_losses, wages.us_losses);
    assert_eq!(gain.us_losses.1, Decimal::from(7_000));
    assert_eq!(gain.canada[0].tax, wages.canada[0].tax);
    assert!(gain.us_before_credits > wages.us_before_credits);
    assert!(loss.us_before_credits < wages.us_before_credits);
    // Same bracket and age deduction, but the $6,000 senior deduction
    // expires after 2028. The entire difference is taxed at 12%.
    assert_eq!(
        year(0, 2029).us_regular - wages.us_regular,
        Decimal::from(720)
    );
}
