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
