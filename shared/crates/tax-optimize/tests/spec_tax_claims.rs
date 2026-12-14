//! Does a whole year's household tax keep the claims proved in `shared/spec`?
//!
//! `shared/spec/Merrillfront/Law/Schedule.lean` proves, for every bracket
//! schedule, that tax on no income is zero, that more income never means less
//! tax, and that a raise never adds more tax than the raise.
//! `crates/tax/tests/spec_tax_agreement.rs` checks production's schedules
//! against it. A year's settlement is more than a schedule: deductions, the
//! basic personal credits and their phase-out, Canadian and US payroll
//! contributions, dividend gross-up and credit, the donation credit, and the
//! treaty credit between the two returns. The specification does not model
//! these, so this file checks the three claims on production's settlement as
//! properties, on invented households, one kind of income at a time.
//!
//! The claims do not hold for every household, and should not: the law breaks
//! them for Canadian eligible dividends, and for US income once a gift reaches
//! the deduction limit. The property tests leave those out; the tests at the
//! end pin each, with an invented example.

use std::collections::{BTreeMap, BTreeSet};

use cashflow::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::annual::{Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::us::federal::FilingStatus;
use tax::us::loss_carryover::UsCapitalLossCarryover;
use tax_optimize::YearSettlement;
use tax_optimize::settle::settle_year_at_fx;

const YEAR: i32 = 2026;

/// One line of income: whose, how many cents, its tax character, and its
/// payroll regime.
type Item = (MemberId, i64, TaxFacet, SocialInsuranceFacet);

fn income_event(index: usize, &(member, cents, tax, social_insurance): &Item) -> CashflowEvent {
    CashflowEvent::IncomeObserved {
        id: format!("item_{index}").into(),
        category: "income".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(cents, 2)),
        at: Date::from_ymd(YEAR, 12, 31).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

/// An invented household: two members, one joint US return and one Canadian
/// return each, as the simulation files them.
#[derive(Debug, Clone)]
struct Household {
    members: [MemberId; 2],
    filing: FilingStatus,
    items: Vec<Item>,
    /// Canadian net capital losses carried in by the first member, in cents.
    bank: i64,
}

impl Household {
    fn settle(&self) -> YearSettlement {
        let year = TaxYear(YEAR);
        let mut us = tax::projection::TaxReturnProjection::new(Jurisdiction::Us);
        for (index, item) in self.items.iter().enumerate() {
            us.observe(&income_event(index, item));
        }
        let mut ca = BTreeMap::new();
        for member in self.members {
            let mut own =
                tax::projection::TaxReturnProjection::new_for_member(Jurisdiction::Ca, member);
            for (index, item) in self.items.iter().enumerate() {
                own.observe(&income_event(index, item));
            }
            ca.insert(member, own.return_for_year(year));
        }
        let banks = BTreeMap::from([(
            self.members[0],
            CaLossCarryforward::new(Currency::new(Decimal::new(self.bank, 2))),
        )]);
        settle_year_at_fx(
            // 60 at the end of the year.
            &tax::engine::Household::born_on(
                &self.members,
                Date::from_ymd(YEAR - 60, 1, 1).unwrap(),
            ),
            &us.return_for_year(year),
            &ca,
            banks,
            UsCapitalLossCarryover::new(Currency::zero(), Currency::zero()),
            &BTreeSet::new(),
            self.filing,
            tax::fx::pinned_cad_usd(),
        )
        .expect("vendored tax data loads")
        .settlement
    }

    fn with(&self, item: Item) -> Self {
        let mut more = self.clone();
        more.items.push(item);
        more
    }
}

/// The three amounts checked: the household's total, what is paid to the US,
/// and the US and Canadian taxes before their credits. All in dollars. What the
/// US is paid after its credits can fall as income rises: the US credits
/// Canada's tax on income arising in Canada, which rises with it.
fn amounts(settled: &YearSettlement) -> [(&'static str, Decimal); 3] {
    [
        ("household total", settled.total().amount()),
        ("US tax", settled.us_tax.amount()),
        ("Canadian tax", settled.ca_tax.amount()),
    ]
}

/// Every kind of taxable income the settlement takes, with the payroll regime
/// it is earned under, except Canadian eligible dividends: see the end.
const KINDS: [(TaxFacet, SocialInsuranceFacet); 18] = [
    (
        TaxFacet::EmploymentSalary,
        SocialInsuranceFacet::CaCppEiEmployee,
    ),
    (
        TaxFacet::SelfEmploymentNet,
        SocialInsuranceFacet::CaCppSelfEmployed,
    ),
    (TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None),
    (TaxFacet::OIDAccrual, SocialInsuranceFacet::None),
    (TaxFacet::OrdinaryDividendUS, SocialInsuranceFacet::None),
    (TaxFacet::QualifiedDividendUS, SocialInsuranceFacet::None),
    (TaxFacet::NonEligibleDividendCA, SocialInsuranceFacet::None),
    (
        TaxFacet::ForeignDividendWithheld,
        SocialInsuranceFacet::None,
    ),
    (
        TaxFacet::ForeignDividendQualified,
        SocialInsuranceFacet::None,
    ),
    (TaxFacet::UcrpPension, SocialInsuranceFacet::None),
    (TaxFacet::Plan457bDistribution, SocialInsuranceFacet::None),
    (TaxFacet::RrspDistribution, SocialInsuranceFacet::None),
    (
        TaxFacet::TraditionalIraDistribution,
        SocialInsuranceFacet::None,
    ),
    (TaxFacet::Plan401kDistribution, SocialInsuranceFacet::None),
    (
        TaxFacet::NonQualifiedAnnuityPayout,
        SocialInsuranceFacet::None,
    ),
    (TaxFacet::LTCG, SocialInsuranceFacet::None),
    (TaxFacet::STCG, SocialInsuranceFacet::None),
    (
        TaxFacet::CapitalGainDistributionUS,
        SocialInsuranceFacet::None,
    ),
];

prop_compose! {
    /// Salaries for both members, and interest, a gain or loss, and a capital
    /// loss bank for the first. No Canadian eligible dividends and no gifts:
    /// see the end.
    fn household()(
        single in any::<bool>(),
        first_salary in 0i64..30_000_000,
        second_salary in 0i64..30_000_000,
        interest in 0i64..10_000_000,
        gain in -5_000_000i64..40_000_000,
        bank in 0i64..20_000_000,
    ) -> Household {
        let members = [MemberId::new(), MemberId::new()];
        let [first, second] = members;
        Household {
            members,
            filing: if single { FilingStatus::Single } else { FilingStatus::MarriedJoint },
            items: vec![
                (first, first_salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
                (second, second_salary, TaxFacet::EmploymentSalary, SocialInsuranceFacet::CaCppEiEmployee),
                (first, interest, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None),
                (first, gain, TaxFacet::LTCG, SocialInsuranceFacet::None),
            ],
            bank,
        }
    }
}

/// A raise in cents: one cent, one dollar, or anything up to $100,000.
fn raise() -> impl Strategy<Value = i64> {
    prop_oneof![Just(1i64), Just(100i64), 1i64..10_000_000]
}

#[test]
fn a_household_with_no_income_owes_nothing() {
    for filing in [FilingStatus::MarriedJoint, FilingStatus::Single] {
        let none = Household {
            members: [MemberId::new(), MemberId::new()],
            filing,
            items: Vec::new(),
            bank: 0,
        };
        for (what, amount) in amounts(&none.settle()) {
            assert_eq!(amount, Decimal::ZERO, "{filing:?}: {what}");
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// More of any kind of income, earned by either member, never lowers the
    /// household's tax, the US tax or the Canadian tax, and never adds more
    /// tax than the raise.
    #[test]
    fn more_income_never_lowers_tax_or_costs_more_than_itself(
        household in household(),
        kind in 0..KINDS.len(),
        second in any::<bool>(),
        raise in raise(),
    ) {
        let (tax, social_insurance) = KINDS[kind];
        let earner = household.members[usize::from(second)];
        let before = household.settle();
        let after = household.with((earner, raise, tax, social_insurance)).settle();
        for ((what, before), (_, after)) in amounts(&before).into_iter().zip(amounts(&after)) {
            // Each return's parts round down to a cent apiece, so across them a
            // raise of a cent can move the tax a few cents either way.
            prop_assert!(
                before <= after + Decimal::new(5, 2),
                "{what} falls from {before} to {after} when {tax:?} rises by {raise} cents"
            );
            prop_assert!(
                after - before <= Decimal::new(raise + 5, 2),
                "{what} rises from {before} to {after} when {tax:?} rises by {raise} cents"
            );
        }
    }

    /// With a gift, the Canadian tax never rises by more than the raise. It
    /// can fall: the gifts a return claims are limited to 75% of its income
    /// (s. 118.1(1)), so a raise lets more of a large gift be credited, at
    /// the federal and BC gift rates, than the raise itself is taxed.
    #[test]
    fn a_gift_does_not_break_the_claims_for_canadian_tax(
        household in household(),
        gift in 0i64..60_000_000,
        kind in 0..KINDS.len(),
        raise in raise(),
    ) {
        let (tax, social_insurance) = KINDS[kind];
        let giver = household.members[0];
        let giving =
            household.with((giver, gift, TaxFacet::CharitableContribution, SocialInsuranceFacet::None));
        let before = giving.settle().ca_tax.amount();
        let after = giving.with((giver, raise, tax, social_insurance)).settle().ca_tax.amount();
        prop_assert!(
            after - before <= Decimal::new(raise + 5, 2),
            "rises from {before} to {after}: {tax:?} up {raise}"
        );
    }
}

// --- Where the law breaks the claims ----------------------------------------

/// One member earning `salary` dollars, filing jointly.
fn earner(salary: i64) -> (Household, MemberId) {
    let members = [MemberId::new(), MemberId::new()];
    let household = Household {
        members,
        filing: FilingStatus::MarriedJoint,
        items: vec![(
            members[0],
            salary * 100,
            TaxFacet::EmploymentSalary,
            SocialInsuranceFacet::CaCppEiEmployee,
        )],
        bank: 0,
    };
    (household, members[0])
}

/// Canada taxes an eligible dividend on a grossed-up amount and then credits
/// back more than the lowest rates take on it. So at a low income, more
/// dividends mean less Canadian tax: here, $1,000 of eligible dividends on a
/// $20,000 salary lower it by about $53, and the household's total with it.
/// (Production's own return took about $102; the engine has BC's low-income
/// tax reduction, BC ITA s. 4.73, which the grossed-up $1,380 phases down by
/// 3.56%, about $49.)
/// This is the law, not a slip, so the claims are not made for this kind of
/// income.
#[test]
fn eligible_canadian_dividends_lower_tax_at_a_low_income() {
    let (household, member) = earner(20_000);
    let before = household.settle();
    let after = household
        .with((
            member,
            100_000,
            TaxFacet::EligibleDividendCanadian,
            SocialInsuranceFacet::None,
        ))
        .settle();
    let fall = before.ca_tax.amount() - after.ca_tax.amount();
    assert!(
        fall > Decimal::from(50) && fall < Decimal::from(55),
        "Canadian tax fell by {fall}"
    );
    assert_eq!(
        before.total().amount() - after.total().amount(),
        fall,
        "the US takes nothing at this income, so the household pays the Canadian tax"
    );
}
