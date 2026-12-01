//! Folds CashflowEvent::IncomeObserved into AnnualReturn line items
//! per jurisdiction.

use cashflow::{CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use tax::annual::{Jurisdiction, TaxYear};
use tax::projection::TaxReturnProjection;

fn make_income(amount_dollars: i64, facet: TaxFacet, year: i32) -> CashflowEvent {
    CashflowEvent::IncomeObserved {
        id: "test_income".into(),
        category: "income".into(),
        member: MemberId::new(),
        amount: Currency::<USD>::new(Decimal::new(amount_dollars, 0)),
        at: Date::from_ymd(year, 6, 15).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: facet,
            social_insurance: cashflow::SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

#[test]
fn self_employment_event_populates_us_sch_c() {
    let mut proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    proj.observe(&make_income(135_000, TaxFacet::SelfEmploymentNet, 2026));
    let ret = proj.return_for_year(TaxYear(2026));
    let line = ret
        .line_items
        .get("us_1040_sch_c_net_profit")
        .unwrap()
        .amount();
    assert_eq!(line, Decimal::new(135_000, 0));
}

#[test]
fn salary_event_populates_ca_t1_line_10100() {
    let mut proj = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    proj.observe(&make_income(80_000, TaxFacet::EmploymentSalary, 2026));
    let ret = proj.return_for_year(TaxYear(2026));
    let line = ret.line_items.get("ca_t1_line_10100").unwrap().amount();
    // ADR 0045 §2: USD-source income converts USD→CAD at entry on the CA
    // return. $80,000 USD / 0.73 (pinned_cad_usd()) = $109,589.04... CAD.
    let expected = tax::fx::usd_to_cad(Currency::<USD>::new(Decimal::new(80_000, 0))).amount();
    assert!((line - expected).abs() < Decimal::new(1, 2));
}

#[test]
fn two_events_same_year_accumulate() {
    let mut proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    proj.observe(&make_income(50_000, TaxFacet::EmploymentSalary, 2026));
    proj.observe(&make_income(75_000, TaxFacet::EmploymentSalary, 2026));
    let ret = proj.return_for_year(TaxYear(2026));
    let line = ret.line_items.get("us_1040_line_1a").unwrap().amount();
    assert_eq!(line, Decimal::new(125_000, 0));
}

#[test]
fn two_years_kept_separate() {
    let mut proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    proj.observe(&make_income(100_000, TaxFacet::EmploymentSalary, 2026));
    proj.observe(&make_income(110_000, TaxFacet::EmploymentSalary, 2027));
    let r26 = proj.return_for_year(TaxYear(2026));
    let r27 = proj.return_for_year(TaxYear(2027));
    assert_eq!(
        r26.line_items.get("us_1040_line_1a").unwrap().amount(),
        Decimal::new(100_000, 0)
    );
    assert_eq!(
        r27.line_items.get("us_1040_line_1a").unwrap().amount(),
        Decimal::new(110_000, 0)
    );
}
