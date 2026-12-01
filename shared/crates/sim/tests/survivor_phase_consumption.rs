//! Integration test (tmkt, interim slice of ADR 0048): survivor-phase
//! consumption survives the primary's death THROUGH the runner.
//!
//! A two-adult household carries (a) a SHARED essential expense
//! (`Condition::AnyMemberAlive([a, b])` — what the plan-loader now emits
//! for unset-member expenses) and (b) a PERSONAL expense of the primary
//! (`Condition::MemberAlive(a)`). The primary's death is pinned via a
//! `MockSampler`. Folding the COMPLETED path log (plan events + the
//! runner-appended `MemberDeceased`) through the cashflow projection —
//! the same single fold every strategy's targets and the tax materializer
//! read — must show:
//!
//!   - the shared essential CONTINUES through the survivor phase (pre-tmkt
//!     it died with the primary: the survivor consumed ~$0 for decades,
//!     inflating bequest and erasing survivor essential risk);
//!   - the primary's personal expense STOPS at the death;
//!   - after the survivor's death, everything stops.
//!
//! "Bequest reflects survivor spending" follows: strategies consume these
//! schedule targets, so a continuing essential target keeps the survivor
//! withdrawing; the Phase-4 canonical re-run quantifies the bequest delta.

use cashflow::event::Period;
use cashflow::facet::{
    CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use cashflow::{Condition, schedule_from_log};
use domain::YearMonth;
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, StrategyId, SystemActor};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use rust_decimal::Decimal;
use sim::{Action, MCRunner, MockSampler, MockStrategy, WithdrawalDecision};

use test_support::ts;
fn ingest() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

fn no_op_withdrawal() -> Action {
    Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ))
}

fn essential_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Essential,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        currency: CurrencyFacet::Usd,
    }
}

fn deceased(member: MemberId, household: HouseholdId, t: Timestamp) -> events::EventEnvelope {
    build_event(
        &HouseholdEvent::MemberDeceased {
            household,
            member,
            wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
        },
        EventId::new(),
        t,
        Actor::System(SystemActor::Sampler(events::SamplerId("mortality".into()))),
    )
}

/// Two-adult household with a shared essential (`AnyMemberAlive([a, b])`,
/// the plan-loader's unset-member compilation) and a personal expense of
/// the primary (`MemberAlive(a)`).
fn two_adult_household_with_expenses() -> (EventLog, MemberId, MemberId, HouseholdId) {
    let mut prior = EventLog::in_memory();
    let hh = HouseholdId::new();
    let a = MemberId::new();
    let b = MemberId::new();
    let at = ts(2026, 1);

    prior
        .append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: a,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_person_event(
            &PersonEvent::Birthed {
                id: a,
                dob: Date::from_ymd(1960, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh,
                member: b,
                role: domain::household::HouseholdRole::Partner,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();
    prior
        .append(build_person_event(
            &PersonEvent::Birthed {
                id: b,
                dob: Date::from_ymd(1962, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            at,
            ingest(),
        ))
        .unwrap();

    let shared = cashflow::event::CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "living_expenses".into(),
        payer: a,
        amount_per_period: Currency::<USD>::new(Decimal::new(6_000, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(2026, 1, 1).unwrap(),
        end: Some(Date::from_ymd(2080, 12, 31).unwrap()),
        facets: essential_facets(),
        condition: Condition::AnyMemberAlive(vec![a, b]),
    };
    prior
        .append(cashflow::codec::encode(
            &shared,
            EventId::new(),
            at,
            at,
            ingest(),
        ))
        .unwrap();

    let personal = cashflow::event::CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "a_personal".into(),
        payer: a,
        amount_per_period: Currency::<USD>::new(Decimal::new(1_000, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(2026, 1, 1).unwrap(),
        end: Some(Date::from_ymd(2080, 12, 31).unwrap()),
        facets: essential_facets(),
        condition: Condition::MemberAlive(a),
    };
    prior
        .append(cashflow::codec::encode(
            &personal,
            EventId::new(),
            at,
            at,
            ingest(),
        ))
        .unwrap();

    (prior, a, b, hh)
}

#[test]
fn survivor_phase_essentials_continue_through_runner() {
    let (prior, a, b, hh) = two_adult_household_with_expenses();

    // A dies at 2027-01; B dies at 2029-01; run through 2029-06.
    let sampler = MockSampler::new(vec![
        deceased(a, hh, ts(2027, 1)),
        deceased(b, hh, ts(2029, 1)),
    ]);
    let strategy = MockStrategy::new(StrategyId("survivor-test".into()), no_op_withdrawal());
    let turns: Vec<Timestamp> = (0..42u32)
        .map(|i| ts(2026i32 + (i / 12) as i32, 1 + (i % 12)))
        .collect();
    let runner = MCRunner::with_strategy_from_log(sampler, strategy, turns, &prior)
        .expect("with_strategy_from_log");
    let result = runner.run_path(&prior, 0);

    // Fold the COMPLETED path log through the projection (the single fold
    // every strategy target and tax materializer reads).
    let s = schedule_from_log(&result.log, Date::from_ymd(2080, 12, 31).unwrap());
    let essential_total = |y: i32, m: u32| -> Decimal {
        s.flows_at(YearMonth::new(y, m).unwrap())
            .iter()
            .filter(|f| f.facets.category == CategoryFacet::Essential)
            .map(|f| f.amount.amount())
            .sum()
    };

    // Both alive: shared + personal.
    assert_eq!(
        essential_total(2026, 6),
        Decimal::new(7_000, 0),
        "both streams pay while both adults live"
    );
    // Survivor phase: shared continues, personal stopped with A.
    assert_eq!(
        essential_total(2027, 6),
        Decimal::new(6_000, 0),
        "survivor phase: shared essential continues for B; A's personal expense stopped \
         (pre-tmkt this was $0 — the survivor consumed nothing)"
    );
    assert_eq!(
        essential_total(2028, 12),
        Decimal::new(6_000, 0),
        "survivor phase persists until the last death"
    );
    // After the last death: nothing.
    assert_eq!(
        essential_total(2029, 1),
        Decimal::ZERO,
        "last death stops household consumption"
    );
    assert_eq!(
        essential_total(2030, 6),
        Decimal::ZERO,
        "no post-household consumption"
    );
}
