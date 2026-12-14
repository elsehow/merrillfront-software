//! What a completed path reports: the essential spending left unpaid and the
//! flexible spending paid against its budget.
//!
//! The spec's scorecard (`Simulator/Score/Spec.lean`) is gone: the spec has no
//! scoring, and production no longer scores goals. What a path reports is
//! still read from each month's withdrawal less what its funding left unpaid
//! (`SimView::collect_withdrawals_by_month`, `WithdrawalDecision::less_unpaid`),
//! and these tests keep the claims that reading rests on, against an order
//! rule transcribed here: what was paid goes to the parts of a withdrawal in
//! order, essential, then flexible, then discretionary, each taking what it
//! set out to spend or what is left, whichever is less (`allot`).
//!
//! 1. `less_unpaid` against `allot` over the three parts of a withdrawal.
//! 2. A completed path, built as a log: its essential shortfall and its
//!    flexible spending paid against the budget, given more paid and more
//!    unpaid; and, when the household set out to spend what it planned, every
//!    unpaid dollar shows as essential shortfall or flexible budget unpaid.
//! 3. The expected shortfall of essentials across paths, given less paid on
//!    any path.
//!
//! Amounts are whole cents. Production holds dollars in `f64`, so its amounts
//! are compared within a millionth of a dollar.

use cashflow::CashflowState;
use cashflow::codec::encode as cf_encode;
use cashflow::event::{CashflowEvent, Period};
use cashflow::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
use domain::country::CountryCode;
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::time::{Date, TimeRange, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use market::MarketState;
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use preference::PreferenceSnapshot;
use proptest::prelude::*;
use rust_decimal::Decimal;
use sim::action::{Action, WithdrawalDecision};
use sim::unpaid_spending::UnpaidSpending;
use sim::view::SimView;
use sim::{HouseholdSnapshot, PortfolioState};

/// Within a millionth of a dollar.
const CLOSE: f64 = 1e-6;

/// The order rule, transcribed: give `paid` to the parts in order, each
/// taking what it set out to spend or what is left, whichever is less.
fn allot(planned: &[u64], paid: u64) -> Vec<u64> {
    let mut left = paid;
    planned
        .iter()
        .map(|&wanted| {
            let given = wanted.min(left);
            left -= given;
            given
        })
        .collect()
}

fn dollars(cents: u64) -> f64 {
    cents as f64 / 100.0
}

fn usd(cents: u64) -> Currency<USD> {
    Currency::new(Decimal::new(cents as i64, 2))
}

// ---------------------------------------------------------------------------
// 1. What a withdrawal paid
// ---------------------------------------------------------------------------

/// The parts of a withdrawal the spec pays in order, and what is left unpaid.
fn paid_parts(essential: u64, flexible: u64, discretionary: u64, unpaid: u64) -> Vec<u64> {
    let due = essential + flexible + discretionary;
    allot(
        &[essential, flexible, discretionary],
        due.saturating_sub(unpaid),
    )
}

fn less_unpaid(
    essential: u64,
    flexible: u64,
    discretionary: u64,
    unpaid: u64,
) -> WithdrawalDecision {
    WithdrawalDecision::single_account_default(usd(essential), usd(flexible), usd(discretionary))
        .less_unpaid(usd(unpaid))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// What is unpaid comes off discretionary spending, then flexible, then
    /// essential: each part is what `allot` gives it of what was paid.
    #[test]
    fn what_is_unpaid_comes_off_the_last_part_first(
        essential in 0u64..=500_000,
        flexible in 0u64..=500_000,
        discretionary in 0u64..=200_000,
        unpaid in 0u64..=1_300_000,
    ) {
        let spent = less_unpaid(essential, flexible, discretionary, unpaid);
        let spec = paid_parts(essential, flexible, discretionary, unpaid);
        prop_assert_eq!(spent.essential, usd(spec[0]));
        prop_assert_eq!(spent.flexible, usd(spec[1]));
        prop_assert_eq!(spent.discretionary, usd(spec[2]));
    }

    /// More unpaid never leaves more of any part paid.
    #[test]
    fn more_unpaid_never_pays_a_part_more(
        essential in 0u64..=500_000,
        flexible in 0u64..=500_000,
        discretionary in 0u64..=200_000,
        unpaid in 0u64..=1_300_000,
        more in 0u64..=500_000,
    ) {
        let fewer = less_unpaid(essential, flexible, discretionary, unpaid);
        let worse = less_unpaid(essential, flexible, discretionary, unpaid + more);
        prop_assert!(worse.essential <= fewer.essential);
        prop_assert!(worse.flexible <= fewer.flexible);
        prop_assert!(worse.discretionary <= fewer.discretionary);
    }
}

// ---------------------------------------------------------------------------
// 2. A completed path
// ---------------------------------------------------------------------------

/// An invented household's year, January to December 2026: one member, an
/// essential need and a flexible budget, in cents a month.
#[derive(Debug, Clone)]
struct Plan {
    need: u64,
    flexible: u64,
}

/// One month of the path: the withdrawal the household set out to make, and
/// what its funding left unpaid.
#[derive(Debug, Clone)]
struct Month {
    essential: u64,
    flexible: u64,
    discretionary: u64,
    unpaid: u64,
}

/// What production reports for a completed path: the essential shortfall, and
/// the flexible budget and what was paid toward it.
#[derive(Debug)]
struct Reported {
    essential_shortfall: f64,
    flexible_planned: f64,
    flexible_paid: f64,
}

fn month_start(m: usize) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(2026, m as u32 + 1, 1).unwrap())
}

fn facets(category: CategoryFacet) -> FacetBag {
    FacetBag {
        category,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: cashflow::SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    }
}

/// The year's log: the household, its plan's lines, and each month's
/// withdrawal and unpaid receipt, as the runner logs them.
fn year_log(lines: &[(&str, CategoryFacet, u64)], months: &[Month]) -> EventLog {
    let founded = month_start(0);
    let household = HouseholdId::new();
    let member = MemberId::new();
    let ingest = Actor::System(SystemActor::InitialPlanIngest);
    let strategy = Actor::System(SystemActor::Strategy(StrategyId("spec".into())));
    let mut log = EventLog::in_memory();
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: household,
            founding_member: member,
        },
        EventId::new(),
        founded,
        ingest.clone(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: member,
            dob: Date::from_ymd(1970, 1, 1).unwrap(),
            citizenship: vec![CountryCode::US],
            sex: Sex::Female,
        },
        EventId::new(),
        founded,
        ingest.clone(),
    ))
    .unwrap();
    for &(name, category, cents) in lines {
        log.append(cf_encode(
            &CashflowEvent::RecurringExpenseStarted {
                id: RecurringId::new(),
                category: name.into(),
                payer: member,
                amount_per_period: usd(cents),
                period: Period::Monthly,
                start: Date::from_ymd(2026, 1, 1).unwrap(),
                end: Some(Date::from_ymd(2026, 12, 31).unwrap()),
                condition: cashflow::Condition::MemberAlive(member),
                facets: facets(category),
            },
            EventId::new(),
            founded,
            founded,
            ingest.clone(),
        ))
        .unwrap();
    }
    for (m, month) in months.iter().enumerate() {
        let at = month_start(m);
        log.append(sim::action::codec::encode(
            &Action::Withdrawal(WithdrawalDecision::single_account_default(
                usd(month.essential),
                usd(month.flexible),
                usd(month.discretionary),
            )),
            EventId::new(),
            at,
            at,
            strategy.clone(),
        ))
        .unwrap();
        if let Some(receipt) = UnpaidSpending::new(dollars(month.unpaid)) {
            log.append(receipt.encode(EventId::new(), at, strategy.clone()))
                .unwrap();
        }
    }
    log
}

/// Read a log of a year the way `finplan score` does.
fn report_log(log: &EventLog) -> Reported {
    let cashflow = CashflowState::from_log(log);
    let portfolio = PortfolioState::new(100_000.0, 0.6);
    let market = MarketState::empty();
    let household = HouseholdSnapshot::from_log(log).unwrap();
    let horizon = TimeRange::new(month_start(0), 12);
    let preferences = PreferenceSnapshot::default();
    let tax = sim::TaxState::default();
    let view = SimView::new(
        log,
        &portfolio,
        &market,
        &cashflow,
        &preferences,
        &household,
        &tax,
        &horizon,
    );
    assert_eq!(
        scoring::lived_months(&view),
        12,
        "the household lives the whole year"
    );
    let (flexible_planned, flexible_paid) =
        scoring::monthly_profile_from_view(&view).flexible_planned_and_paid();
    Reported {
        essential_shortfall: scoring::score_path(&view).essential_shortfall,
        flexible_planned,
        flexible_paid,
    }
}

fn report_year(plan: &Plan, months: &[Month]) -> Reported {
    let lines = [
        ("rent", CategoryFacet::Essential, plan.need),
        ("travel", CategoryFacet::Discretionary, plan.flexible),
    ];
    report_log(&year_log(&lines, months))
}

/// What the order rule reports for the same year: the essential shortfall,
/// and the flexible budget and what was paid toward it, in cents.
fn ruled_year(plan: &Plan, months: &[Month]) -> (u64, u64, u64) {
    let mut shortfall = 0;
    let mut paid = 0;
    for month in months {
        let parts = paid_parts(
            month.essential,
            month.flexible,
            month.discretionary,
            month.unpaid,
        );
        shortfall += plan.need - allot(&[plan.need], parts[0])[0];
        paid += parts[1].min(plan.flexible);
    }
    (shortfall, 12 * plan.flexible, paid)
}

fn same_year(plan: &Plan, months: &[Month]) -> Result<Reported, String> {
    let reported = report_year(plan, months);
    let (shortfall, planned, paid) = ruled_year(plan, months);
    if (reported.essential_shortfall - dollars(shortfall)).abs() > CLOSE {
        return Err(format!(
            "essential shortfall: production {}, the rule {shortfall} cents",
            reported.essential_shortfall
        ));
    }
    if (reported.flexible_planned - dollars(planned)).abs() > CLOSE
        || (reported.flexible_paid - dollars(paid)).abs() > CLOSE
    {
        return Err(format!(
            "flexible: production {} of {}, the rule {paid} of {planned} cents",
            reported.flexible_paid, reported.flexible_planned
        ));
    }
    Ok(reported)
}

fn plan_strategy() -> impl Strategy<Value = Plan> {
    (100_000u64..=300_000, 0u64..=160_000).prop_map(|(need, flexible)| Plan { need, flexible })
}

/// A year in which the household sets out to spend around its plan, with
/// something left unpaid in some months.
fn year_strategy(need: u64, flexible: u64) -> impl Strategy<Value = Vec<Month>> {
    let month = (
        0u64..=need * 5 / 4,
        0u64..=flexible * 5 / 4 + 1,
        prop_oneof![2 => Just(0u64), 1 => 0u64..=50_000],
        prop_oneof![1 => Just(0u64), 1 => 0u64..=need + flexible],
    )
        .prop_map(|(essential, flexible, discretionary, unpaid)| Month {
            essential,
            flexible,
            discretionary,
            // Funding never leaves more unpaid than was due.
            unpaid: unpaid.min(essential + flexible + discretionary),
        });
    proptest::collection::vec(month, 12)
}

fn plan_and_year() -> impl Strategy<Value = (Plan, Vec<Month>)> {
    plan_strategy().prop_flat_map(|plan| {
        let year = year_strategy(plan.need, plan.flexible);
        (Just(plan), year)
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// A completed path reports what the order rule gives: the essential
    /// shortfall, and the flexible budget paid, each month at most its budget.
    #[test]
    fn a_completed_path_reports_what_the_order_rule_gives((plan, months) in plan_and_year()) {
        same_year(&plan, &months).map_err(TestCaseError::fail)?;
    }

    /// Unpaid spending never reports better. With the same withdrawals and
    /// more left unpaid in some months, the essential shortfall is never
    /// smaller and no more of the flexible budget is paid.
    #[test]
    fn more_unpaid_never_reports_better(
        (plan, months) in plan_and_year(),
        more in proptest::collection::vec(0u64..=200_000, 12),
    ) {
        let worse: Vec<Month> = months
            .iter()
            .zip(&more)
            .map(|(m, more)| Month {
                unpaid: (m.unpaid + more).min(m.essential + m.flexible + m.discretionary),
                ..m.clone()
            })
            .collect();
        let (before, after) = (report_year(&plan, &months), report_year(&plan, &worse));
        prop_assert!(after.essential_shortfall >= before.essential_shortfall - CLOSE);
        prop_assert!(after.flexible_paid <= before.flexible_paid + CLOSE);
    }

    /// More money never reports worse. With nothing left unpaid, a household
    /// that spends at least as much on essentials and on the flexible budget
    /// in every month has no larger an essential shortfall, and no less of
    /// the budget paid.
    #[test]
    fn more_paid_never_reports_worse(
        (plan, months) in plan_and_year(),
        extra in proptest::collection::vec((0u64..=100_000, 0u64..=100_000), 12),
    ) {
        let paid: Vec<Month> = months.iter().map(|m| Month { unpaid: 0, ..m.clone() }).collect();
        let richer: Vec<Month> = paid
            .iter()
            .zip(&extra)
            .map(|(m, (e, f))| Month {
                essential: m.essential + e,
                flexible: m.flexible + f,
                ..m.clone()
            })
            .collect();
        let (before, after) = (report_year(&plan, &paid), report_year(&plan, &richer));
        prop_assert!(after.essential_shortfall <= before.essential_shortfall + CLOSE);
        prop_assert!(after.flexible_paid >= before.flexible_paid - CLOSE);
    }

    /// Unpaid spending always shows. When the household sets out to spend
    /// what it plans, every unpaid dollar is a dollar of essential shortfall
    /// or of the flexible budget left unpaid.
    #[test]
    fn every_unpaid_dollar_shows(
        plan in plan_strategy(),
        unpaid in proptest::collection::vec(prop_oneof![1 => Just(0u64), 2 => 0u64..=400_000], 12),
    ) {
        let due = plan.need + plan.flexible;
        let months: Vec<Month> = unpaid
            .iter()
            .map(|&u| Month {
                essential: plan.need,
                flexible: plan.flexible,
                discretionary: 0,
                unpaid: u.min(due),
            })
            .collect();
        let reported = same_year(&plan, &months).map_err(TestCaseError::fail)?;
        let short = reported.essential_shortfall + reported.flexible_planned - reported.flexible_paid;
        let unpaid: u64 = months.iter().map(|m| m.unpaid).sum();
        prop_assert!((short - dollars(unpaid)).abs() < CLOSE, "{} shown, {} unpaid", short, dollars(unpaid));
    }
}

/// $2,900 planned a month: $2,000 of need and a $900 flexible budget above it.
/// In March the household sets out to spend it all and $1,200 is left unpaid:
/// the $900 of flexible spending goes unpaid first, then $300 of the need.
/// The path reports a $300 essential shortfall, and $9,900 of the $10,800
/// flexible budget paid.
#[test]
fn an_unpaid_month_shows_in_the_report() {
    let plan = Plan {
        need: 200_000,
        flexible: 90_000,
    };
    let mut months: Vec<Month> = (0..12)
        .map(|_| Month {
            essential: 200_000,
            flexible: 90_000,
            discretionary: 0,
            unpaid: 0,
        })
        .collect();
    months[2].unpaid = 120_000;
    let reported = same_year(&plan, &months).unwrap();
    assert!((reported.essential_shortfall - 300.0).abs() < CLOSE);
    assert!((reported.flexible_planned - 10_800.0).abs() < CLOSE);
    assert!((reported.flexible_paid - 9_900.0).abs() < CLOSE);
}

/// The same path always reports the same. A completed path's log gets fresh
/// event ids each time it is built; two logs of the same invented year, one
/// with a month left short, report the same to the bit.
#[test]
fn the_same_path_always_reports_the_same() {
    let plan = Plan {
        need: 200_000,
        flexible: 90_000,
    };
    let months: Vec<Month> = (0..12)
        .map(|m| Month {
            essential: 200_000,
            flexible: 90_000,
            discretionary: 10_000,
            unpaid: if m == 5 { 150_000 } else { 0 },
        })
        .collect();
    let (first, second) = (report_year(&plan, &months), report_year(&plan, &months));
    assert_eq!(
        first.essential_shortfall.to_bits(),
        second.essential_shortfall.to_bits()
    );
    assert_eq!(
        first.flexible_paid.to_bits(),
        second.flexible_paid.to_bits()
    );
}

// ---------------------------------------------------------------------------
// 3. Across paths
// ---------------------------------------------------------------------------

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// The expected shortfall of the paths' essential shortfalls: a larger
    /// shortfall on any path never lowers it.
    #[test]
    fn a_larger_shortfall_on_any_path_never_lowers_the_expected_shortfall(
        losses in proptest::collection::vec(0u64..=1_000_000, 1..40),
        more in proptest::collection::vec(0u64..=500_000, 40),
        tail in 1u32..=100,
    ) {
        let tail_alpha = f64::from(tail) / 100.0;
        let before: Vec<f64> = losses.iter().map(|&l| dollars(l)).collect();
        let after: Vec<f64> = losses.iter().zip(&more).map(|(&l, &m)| dollars(l + m)).collect();
        let (b, a) = (
            scoring::expected_shortfall(&before, tail_alpha),
            scoring::expected_shortfall(&after, tail_alpha),
        );
        prop_assert!(a >= b - CLOSE, "{} became {}", b, a);
    }
}
