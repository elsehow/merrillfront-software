//! Does a whole year's household tax keep the claims proved in `shared/spec`?
//!
//! `shared/spec/Merrillfront/Law/Schedule.lean` proves, for every bracket
//! schedule, that tax on no income is zero, that more income never means less
//! tax, and that a raise never adds more tax than the raise.
//! `crates/tax/tests/spec_tax_agreement.rs` checks production's schedules
//! against it. A year's settlement includes credits
//! and deductions. In particular the US sources a resident's gain
//! differently when Canadian tax allocated to it reaches 10% (IRC §865(g)(2)).
//! Reassigning an existing gain to a different foreign credit basket can
//! change the total abruptly. We check pre-credit taxes even across that
//! boundary and pin the change in credit on the cent that crosses it.
//!
//! Eligible Canadian dividends and gifts can also break the schedule bounds.

use std::collections::{BTreeMap, BTreeSet};

use cashflow::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use proptest::prelude::*;
use rust_decimal::Decimal;
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::engine::{self, taxes::Source};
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

/// Two members filing jointly or separately in the US and individually in Canada.
#[derive(Debug, Clone)]
struct Household {
    members: [MemberId; 2],
    filing: FilingStatus,
    items: Vec<Item>,
    /// Canadian net capital losses carried in by the first member, in cents.
    bank: i64,
}

impl Household {
    fn returns(&self) -> (AnnualReturn<USD>, BTreeMap<MemberId, AnnualReturn<CAD>>) {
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
        (us.return_for_year(year), ca)
    }

    fn people(&self) -> engine::Household {
        let mut household =
            engine::Household::born_on(&self.members, Date::from_ymd(YEAR - 60, 1, 1).unwrap());
        if self.filing == FilingStatus::Single {
            household.spouses = None;
        }
        household
    }

    /// Only the first member has a gain before a raise. Read its source
    /// directly from the engine and check that we reproduced the settlement.
    fn gain_source(&self, settlement: &YearSettlement) -> Option<Source> {
        let (us, ca) = self.returns();
        let people = self.people();
        let joint = self.filing == FilingStatus::MarriedJoint;
        let losses = BTreeMap::from([(self.members[0], Decimal::new(self.bank, 2))]);
        let result = engine::assess(
            &people,
            &engine::Year {
                year: YEAR,
                us: &us,
                ca: &ca,
                joint,
                joint_before: joint,
                usd_per_cad: tax::fx::pinned_cad_usd().rate(),
                indices: tax::numeraire::TableIndices::BASE,
            },
            &engine::Carried::opening(&people, &losses, Decimal::ZERO, Decimal::ZERO),
        )
        .unwrap();
        assert_eq!(settlement.total().amount(), result.us + result.canada);
        result
            .assessed
            .year
            .us
            .iter()
            .flat_map(|r| &r.years)
            .find(|(p, y)| *p == 0 && (y.income.gains.resourced > 0 || y.income.gains.canada > 0))
            .map(|(_, y)| y.gain_at)
    }

    fn settle(&self) -> YearSettlement {
        let (us, ca) = self.returns();
        let banks = BTreeMap::from([(
            self.members[0],
            CaLossCarryforward::new(Currency::new(Decimal::new(self.bank, 2))),
        )]);
        settle_year_at_fx(
            &self.people(),
            &us,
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
        let settled = none.settle();
        assert_eq!(settled.us_tax.amount(), Decimal::ZERO);
        assert_eq!(settled.ca_tax.amount(), Decimal::ZERO);
        assert_eq!(settled.total().amount(), Decimal::ZERO);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// The schedule bounds for each country before credits, and for
    /// household tax while gains stay in the same credit baskets.
    #[test]
    fn income_bounds_before_credits_and_with_unchanged_gain_sources(
        household in household(),
        kind in 0..KINDS.len(),
        second in any::<bool>(),
        raise in raise(),
    ) {
        let (tax, social_insurance) = KINDS[kind];
        let earner = household.members[usize::from(second)];
        let before = household.settle();
        let more = household.with((earner, raise, tax, social_insurance));
        let after = more.settle();
        // Each component rounds separately to cents.
        let bounded = |delta: Decimal| {
            (-Decimal::new(5, 2)..=Decimal::new(raise + 5, 2)).contains(&delta)
        };
        let us = after.us_tax.amount() - before.us_tax.amount();
        let ca = after.ca_tax.amount() - before.ca_tax.amount();
        let total = after.total().amount() - before.total().amount();
        prop_assert!(bounded(us), "US tax changed by {us} for {raise} cents of {tax:?}");
        prop_assert!(bounded(ca), "Canadian tax changed by {ca} for {raise} cents of {tax:?}");
        if !bounded(total) {
            let sources = (household.gain_source(&before), more.gain_source(&after));
            prop_assert!(matches!(sources,
                (Some(Source::Canada), Some(Source::Resourced)) |
                (Some(Source::Resourced), Some(Source::Canada))
            ), "household tax changed by {total} for {raise} cents of {tax:?}, sources {sources:?}");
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

fn source_example(bank: i64, interest: i64) -> (Household, Household) {
    let [a, b] = [
        MemberId::from_path_local(1, 1),
        MemberId::from_path_local(1, 2),
    ];
    let h = Household {
        members: [a, b],
        filing: FilingStatus::Single,
        items: vec![
            (
                a,
                2_509_748,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
            (
                a,
                interest,
                TaxFacet::OrdinaryInterest,
                SocialInsuranceFacet::None,
            ),
            (a, 9_419_636, TaxFacet::LTCG, SocialInsuranceFacet::None),
        ],
        bank,
    };
    let more = h.with((a, 1, TaxFacet::OrdinaryInterest, SocialInsuranceFacet::None));
    (h, more)
}

/// The old allocation assigned $9,419.63 and $9,419.64 of Canadian tax
/// to a gain with only six cents left after carried losses. The credit
/// jumped $4,791.09. Neither return reaches the threshold on the net gain.
#[test]
fn carried_losses_keep_the_almost_sheltered_gain_below_the_threshold() {
    let (h, more) = source_example(6_451_797, 10_220_329);
    let before = h.settle();
    let after = more.settle();
    assert_eq!(h.gain_source(&before), Some(Source::Resourced));
    assert_eq!(more.gain_source(&after), Some(Source::Resourced));
    assert_eq!(before.total().amount(), Decimal::new(5_165_775, 2));
    assert_eq!(after.total().amount(), Decimal::new(5_165_776, 2));
}

/// A smaller loss leaves enough taxable gain to cross §865(g)(2)'s
/// threshold. The change in credit still accounts for the fall in tax.
#[test]
fn one_cent_can_move_a_gain_between_foreign_tax_credit_baskets() {
    let (h, more) = source_example(1_000_000, 3_481_149);
    let before = h.settle();
    let after = more.settle();
    let cents = |n| Decimal::new(n, 2);
    assert_eq!(h.gain_source(&before), Some(Source::Resourced));
    assert_eq!(more.gain_source(&after), Some(Source::Canada));
    assert_eq!(after.us_tax.amount(), before.us_tax.amount());
    assert_eq!(after.ca_tax.amount() - before.ca_tax.amount(), cents(1));
    assert_eq!(after.ftc.amount() - before.ftc.amount(), cents(176_152));
    assert_eq!(before.total().amount(), cents(2_711_108));
    assert_eq!(after.total().amount(), cents(2_534_957));
}
