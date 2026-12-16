//! Production's settlement against the proved tax engine, figure by figure,
//! on invented households: the same run record (each member's income, gains
//! and gifts as `IncomeObserved` events, folded by the return projection) is
//! settled by `settle_year_at_fx` and assessed by `tax::engine::assess`.
//!
//! The engine is the specification, so where the two differ production is
//! wrong unless the difference is an input production does not yet pass. Each
//! household's differences, and their causes, are pinned below.

use cashflow::{
    CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::engine::{self, Carried, Household};
use tax::numeraire::TableIndices;
use tax::projection::TaxReturnProjection;
use tax::us::federal::FilingStatus;

const YEAR: i32 = 2030;

fn d(y: i32, m: u32, day: u32) -> Date {
    Date::from_ymd(y, m, day).unwrap()
}

fn member(n: u64) -> MemberId {
    MemberId::from_path_local(99, n)
}

/// One payment, gain or gift to a member in `YEAR`, in US dollars.
fn event(m: MemberId, tax: TaxFacet, dollars: i64) -> CashflowEvent {
    let social_insurance = if tax == TaxFacet::EmploymentSalary {
        SocialInsuranceFacet::CaCppEiEmployee
    } else {
        SocialInsuranceFacet::None
    };
    CashflowEvent::IncomeObserved {
        id: "invented".into(),
        category: "invented".into(),
        member: m,
        amount: Currency::<USD>::new(Decimal::from(dollars)),
        at: d(YEAR, 6, 30),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

struct Case {
    name: &'static str,
    /// Each member with their date of birth and, if they die, the day.
    people: Vec<(MemberId, Date, Option<Date>)>,
    events: Vec<CashflowEvent>,
    /// Canadian net capital losses carried in (CAD, at the inclusion rate)
    /// and US capital losses carried in (short, long).
    ca_banks: BTreeMap<MemberId, Decimal>,
    us_carry: (Decimal, Decimal),
}

/// Each figure as production and the engine give it, in US dollars.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Figures {
    us: Decimal,
    ca: Decimal,
    total: Decimal,
}

fn returns(case: &Case) -> (AnnualReturn<USD>, BTreeMap<MemberId, AnnualReturn<CAD>>) {
    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ca: BTreeMap<_, _> = case
        .people
        .iter()
        .map(|(m, _, _)| {
            (
                *m,
                TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, *m),
            )
        })
        .collect();
    for e in &case.events {
        us.observe(e);
        for p in ca.values_mut() {
            p.observe(e);
        }
    }
    (
        us.return_for_year(TaxYear(YEAR)),
        ca.into_iter()
            .map(|(m, p)| (m, p.return_for_year(TaxYear(YEAR))))
            .collect(),
    )
}

fn filing(case: &Case) -> FilingStatus {
    if case.people.len() >= 2 {
        FilingStatus::MarriedJoint
    } else {
        FilingStatus::Single
    }
}

/// Production's settlement, which since the switch is the engine's: the
/// household's facts given to `settle_household`.
fn production(case: &Case) -> Figures {
    let (us, ca) = returns(case);
    let household = Household::citizens_in_canada(&case.people);
    let carried = Carried::opening(&household, &case.ca_banks, case.us_carry.0, case.us_carry.1);
    let out = tax_optimize::settle::settle_household(
        &household,
        &us,
        &ca,
        &carried,
        filing(case),
        filing(case) == FilingStatus::MarriedJoint,
        tax::fx::pinned_cad_usd(),
        TableIndices::BASE,
    )
    .unwrap()
    .settlement;
    Figures {
        us: out.us_paid.amount(),
        ca: out.ca_paid.amount(),
        total: out.total().amount(),
    }
}

fn engine(case: &Case) -> (Figures, engine::Settled) {
    let (us, ca) = returns(case);
    let household = Household::citizens_in_canada(&case.people);
    let carried = Carried::opening(&household, &case.ca_banks, case.us_carry.0, case.us_carry.1);
    let joint = filing(case) == FilingStatus::MarriedJoint;
    let s = engine::assess(
        &household,
        &engine::Year {
            year: YEAR,
            us: &us,
            ca: &ca,
            joint,
            joint_before: joint,
            usd_per_cad: tax::fx::pinned_cad_usd().rate(),
            indices: TableIndices::BASE,
        },
        &carried,
    )
    .unwrap();
    (
        Figures {
            us: s.us,
            ca: s.canada,
            total: s.us + s.canada,
        },
        s,
    )
}

fn cases() -> Vec<Case> {
    use TaxFacet::*;
    let (a, b) = (member(1), member(2));
    let couple = |born_a, born_b| vec![(a, born_a, None), (b, born_b, None)];
    vec![
        Case {
            name: "wages, interest, dividends and gains",
            people: couple(d(1985, 3, 1), d(1987, 9, 1)),
            events: vec![
                event(a, EmploymentSalary, 120_000),
                event(b, EmploymentSalary, 60_000),
                event(a, OrdinaryInterest, 2_000),
                event(a, QualifiedDividendUS, 5_000),
                event(b, RealizedLTCGUS, 10_000),
                event(b, RealizedGainCA, 12_000),
            ],
            ca_banks: BTreeMap::new(),
            us_carry: (Decimal::ZERO, Decimal::ZERO),
        },
        Case {
            name: "retired: IRA and RRSP withdrawals, US and Canadian dividends",
            people: couple(d(1963, 2, 1), d(1966, 5, 1)),
            events: vec![
                event(a, TraditionalIraDistribution, 40_000),
                event(b, RrspDistribution, 30_000),
                event(a, QualifiedDividendUS, 15_000),
                event(b, EligibleDividendCanadian, 8_000),
            ],
            ca_banks: BTreeMap::new(),
            us_carry: (Decimal::ZERO, Decimal::ZERO),
        },
        Case {
            name: "single: a pension, losses carried and a gift",
            people: vec![(a, d(1960, 1, 1), None)],
            events: vec![
                event(a, UcrpPension, 50_000),
                event(a, OrdinaryInterest, 3_000),
                event(a, RealizedLTCGUS, -20_000),
                event(a, RealizedGainCA, -15_000),
                event(a, CharitableContribution, 10_000),
            ],
            ca_banks: BTreeMap::from([(a, Decimal::from(4_000))]),
            us_carry: (Decimal::ZERO, Decimal::from(5_000)),
        },
        Case {
            name: "a death: the deemed disposition",
            people: vec![
                (a, d(1958, 4, 1), None),
                (b, d(1956, 8, 1), Some(d(YEAR, 7, 15))),
            ],
            events: vec![
                event(a, EmploymentSalary, 90_000),
                event(b, Plan401kDistribution, 20_000),
                event(b, DeemedDispositionGain, 200_000),
                event(a, RealizedLTCGUS, 5_000),
                event(a, RealizedGainCA, 5_000),
            ],
            ca_banks: BTreeMap::from([(b, Decimal::from(30_000))]),
            us_carry: (Decimal::ZERO, Decimal::ZERO),
        },
        Case {
            name: "single, 50: an early IRA withdrawal",
            people: vec![(a, d(YEAR - 50, 6, 1), None)],
            events: vec![
                event(a, EmploymentSalary, 40_000),
                event(a, TraditionalIraDistribution, 30_000),
            ],
            ca_banks: BTreeMap::new(),
            us_carry: (Decimal::ZERO, Decimal::ZERO),
        },
    ]
}

/// What each household's year comes to, in US dollars: production's
/// settlement before it was switched to the engine (US paid, Canada paid,
/// total; measured with the old `settle_year_at_fx` at commit 65e38d7), the
/// engine's, and why they differ.
///
/// Common to every household:
///
/// * **Which country credits which tax.** Production lets Canada credit all
///   of the US tax (`min(us_tax, ca_income_tax)`), the US crediting nothing.
///   Under the treaty for a US citizen resident in Canada (Art. XXIV(4) to
///   (6)), Canada credits only the US tax on US-source income, up to what
///   the US could take of a non-citizen, and the US credits Canada's tax on
///   the rest (§901, §904). So the engine's US tax is small and its Canadian
///   tax large; the household's total moves much less than either.
/// * **Canada's credits production does not have.** The Canada employment
///   amount (s. 118(10)), BC's credit for CPP and EI (BC ITA s. 4.66), the
///   age amount (s. 118(2)) and BC's; production credits CPP and EI federally
///   only.
///
/// These returns are for 2030. IRC §151(d)(5)(C) ended after 2028.
/// The historical column predates the 2027 CPP and EI changes. At USD
/// 0.73 per CAD, the new first CPP band ends at $55,991 and the second
/// ends at $63,802. The $60,000 wage falls inside the second band.
///
/// Check the shift from the previous projection, which had the new rates
/// but still used the old ceilings. On each wage over $55,991, the 4.75%
/// base contribution rises $72.82, credited at 14% federally and 5.6% in BC.
/// The deductible enhancement on wages of $90,000 and $120,000 rises
/// ($2,100 × 1% + $300 × 4%) × 0.73 = $24.09. On $60,000 of pay, $1,533
/// moves from 4% to 1%, lowering the deduction by $45.99. After income tax
/// the totals for the working couple and the death case rise by about
/// $98 and $73 respectively. The $40,000 wage is below both old and new
/// ceilings and the two households without wages are also unchanged.
///
/// Removing $6,000 per eligible member raises regular US tax at 12% by
/// $720, $720 and $1,440 in the three older households. After credits the
/// US takes $425.81, $679.24 and $250.44 more respectively. Canada takes
/// exactly that much less in each case, leaving each combined total intact.
const EXPECTED: [(&str, [&str; 6], &str); 5] = [
    (
        "wages, interest, dividends and gains",
        [
            "24630.00", "30238.56", "54868.56", "625.14", "53533.13", "54158.27",
        ],
        "The US's regular tax is the same, $24,630. The engine's total is $710 \
         lower: the employment amount ($1,501 CAD at 14%, each earner) and \
         BC's CPP and EI credit, and the 2027 payroll changes.",
    ),
    (
        "retired: IRA and RRSP withdrawals, US and Canadian dividends",
        [
            "5000.00", "7668.32", "12668.32", "2272.16", "9847.47", "12119.63",
        ],
        "US regular tax $5,000 against $3,842: the engine adds the aged \
         deduction ($1,650, member 67) and \
         reads the Canadian dividends as qualified (§1(h)(11)(C)(i)(II)), \
         which production taxes as ordinary. Canada's age amount for the \
         member over 65.",
    ),
    (
        "single: a pension, losses carried and a gift",
        [
            "3820.00", "813.61", "4633.61", "3574.00", "654.41", "4228.41",
        ],
        "US regular tax $3,820 against $3,574: the aged ($2,050) \
         deduction. The $3,000 allowable stock loss exhausts the $3,000 \
         passive interest base, leaving no US credit. Canada's age amount. \
         The gift is credited in \
         Canada by both; neither deducts it in the US (production itemizes \
         only above the standard deduction; the engine has no itemized \
         deductions). The engine credits the first CAD 200 of it at the \
         lowest rates (s. 118.1(3); BC ITA s. 4.4(2)), USD 146 at 0.73: $54 \
         fewer than at a USD 200 tier, each at 26.2 points more (29% and \
         16.8% against 14% and 5.6%), $14.15 less Canadian tax.",
    ),
    (
        "a death: the deemed disposition",
        [
            "8840.00", "39482.90", "48322.90", "1468.53", "46523.45", "47991.98",
        ],
        "US regular tax $8,840 against $8,444: both spouses are over 65 \
         (aged deductions, $3,300 in all). The deemed gain is \
         Canada's alone in both. The dead spouse's $30,000 CAD of losses is \
         under the gain's taxable half, so production's terminal rule \
         (s. 111(2)) changes nothing here. One earner has the 2027 payroll changes.",
    ),
    (
        "single, 50: an early IRA withdrawal",
        [
            "6570.00", "9822.96", "16392.96", "5815.72", "13226.53", "19042.25",
        ],
        "§72(t)'s additional 10% on a withdrawal before 59½, $3,000, which \
         production does not have; less the employment amount and BC's CPP \
         and EI credit and the net payroll savings.",
    ),
];

#[test]
fn production_against_the_engine() {
    let mut table = String::new();
    for (case, (name, want, _why)) in cases().into_iter().zip(EXPECTED) {
        assert_eq!(case.name, name);
        let p = production(&case);
        let (e, settlement) = engine(&case);
        if name == "single: a pension, losses carried and a gift" {
            let r = &settlement.assessed.year.us[0];
            assert_eq!(r.owed.credit, 0);
            assert_eq!(r.owed.regular, 357_400);
            assert_eq!(settlement.assessed.carried[0].us_losses.long, 2_200_000);
        }
        assert_eq!(p, e, "{name}: production settles by the engine");
        let got = [e.us, e.ca, e.total].map(|x| format!("{:.2}", x.round_dp(2)));
        table.push_str(&format!(
            "{name}: before the switch {:?}, engine {got:?}\n",
            &want[..3]
        ));
        assert_eq!(got[..], want[3..], "{name}");
    }
    println!("{table}");
}
