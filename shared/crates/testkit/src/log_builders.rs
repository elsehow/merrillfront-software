//! Event-log append primitives: the household / cashflow / market event
//! boilerplate the per-test fixture builders share. Each appends EXACTLY the
//! event the hand-rolled copies appended (same fields, same order discipline —
//! callers control ordering by call order).

use cashflow::{CashflowEvent, FacetBag, Period};
use domain::currency::{Currency, USD};
use domain::household::HouseholdRole;
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::rate::ReturnRate;
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, SystemActor};
use market::MarketEvent;
use rust_decimal::Decimal;

/// `Actor::System(SystemActor::InitialPlanIngest)` — the plan-ingest actor the
/// household fixtures stamp.
pub fn ingest_actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}

/// `Actor::System(SystemActor::Sampler(..))` — the probe-sampler actor the
/// injected-effect fixtures stamp.
pub fn sampler_actor(id: &str) -> Actor {
    Actor::System(SystemActor::Sampler(SamplerId(id.into())))
}

/// `Date` from a `(y, m, d)` tuple (the per-test DOB constants). Tuple-const
/// convenience over [`test_support::ymd`].
pub fn ymd(d: (i32, u32, u32)) -> Date {
    test_support::ymd(d.0, d.1, d.2)
}

pub fn append_founded(
    log: &mut EventLog,
    hh: HouseholdId,
    founding_member: MemberId,
    at: Timestamp,
    actor: &Actor,
) {
    log.append(plan::build_event(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member,
        },
        EventId::new(),
        at,
        actor.clone(),
    ))
    .unwrap();
}

pub fn append_birthed(
    log: &mut EventLog,
    member: MemberId,
    dob: Date,
    sex: Sex,
    at: Timestamp,
    actor: &Actor,
) {
    log.append(plan::build_person_event(
        &plan::PersonEvent::Birthed {
            id: member,
            dob,
            citizenship: vec![],
            sex,
        },
        EventId::new(),
        at,
        actor.clone(),
    ))
    .unwrap();
}

/// Each of `members` born on their date: the tax engine reads every
/// member's age, so a log the settlement reads must give it. For a log
/// whose household is already founded.
pub fn append_births(log: &mut EventLog, members: &[(MemberId, Date)], at: Timestamp) {
    for (i, &(member, dob)) in members.iter().enumerate() {
        let sex = if i % 2 == 0 { Sex::Male } else { Sex::Female };
        append_birthed(log, member, dob, sex, at, &ingest_actor());
    }
}

/// A household of `members`, each born on their date: the first founds it,
/// the others join as partners ([`append_births`] for an already founded
/// one).
pub fn append_dated_household(log: &mut EventLog, members: &[(MemberId, Date)], at: Timestamp) {
    let hh = HouseholdId::new();
    if let Some(&(first, _)) = members.first() {
        append_founded(log, hh, first, at, &ingest_actor());
    }
    for &(member, _) in members.iter().skip(1) {
        append_partner_added(log, hh, member, at, &ingest_actor());
    }
    append_births(log, members, at);
}

/// `MemberAdded { role: Partner }` — the projection registers members from
/// Founded / MemberAdded, not `PersonEvent::Birthed`.
pub fn append_partner_added(
    log: &mut EventLog,
    hh: HouseholdId,
    member: MemberId,
    at: Timestamp,
    actor: &Actor,
) {
    log.append(plan::build_event(
        &plan::HouseholdEvent::MemberAdded {
            household: hh,
            member,
            role: HouseholdRole::Partner,
        },
        EventId::new(),
        at,
        actor.clone(),
    ))
    .unwrap();
}

/// `MarriageRecorded` — so the runner's spousal-rollover / `surviving_spouse_of`
/// paths resolve a surviving spouse at the first death.
pub fn append_marriage(
    log: &mut EventLog,
    hh: HouseholdId,
    members: (MemberId, MemberId),
    at: Timestamp,
    actor: &Actor,
) {
    log.append(plan::build_event(
        &plan::HouseholdEvent::MarriageRecorded {
            household: hh,
            members,
        },
        EventId::new(),
        at,
        actor.clone(),
    ))
    .unwrap();
}

/// A monthly `RecurringExpenseStarted` conditioned on the payer being alive
/// (every fixture expense uses `Condition::MemberAlive(payer)`).
pub struct MonthlyExpense<'a> {
    pub payer: MemberId,
    pub amount: i64,
    pub category: &'a str,
    pub start: Date,
    pub end: Option<Date>,
    pub facets: FacetBag,
}

pub fn append_recurring_expense(
    log: &mut EventLog,
    e: MonthlyExpense,
    at: Timestamp,
    actor: &Actor,
) {
    let ev = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: e.category.into(),
        payer: e.payer,
        amount_per_period: Currency::<USD>::new(Decimal::new(e.amount, 0)),
        period: Period::Monthly,
        start: e.start,
        end: e.end,
        condition: cashflow::Condition::MemberAlive(e.payer),
        facets: e.facets,
    };
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        at,
        at,
        actor.clone(),
    ))
    .unwrap();
}

/// A monthly `RecurringIncomeStarted` (the salary-stream fixture).
pub struct MonthlyIncome<'a> {
    pub id: RecurringId,
    pub member: MemberId,
    pub amount: i64,
    pub category: &'a str,
    pub start: Date,
    pub end: Option<Date>,
    pub facets: FacetBag,
}

pub fn append_recurring_income(log: &mut EventLog, i: MonthlyIncome, at: Timestamp, actor: &Actor) {
    let ev = CashflowEvent::RecurringIncomeStarted {
        id: i.id,
        category: i.category.into(),
        member: i.member,
        amount_per_period: Currency::<USD>::new(Decimal::new(i.amount, 0)),
        period: Period::Monthly,
        start: i.start,
        end: i.end,
        facets: i.facets,
    };
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        at,
        at,
        actor.clone(),
    ))
    .unwrap();
}

/// A market `ReturnsObserved` line (the hand-built FX / rate-leg market logs).
pub fn append_returns_observed(
    log: &mut EventLog,
    symbol: &str,
    value: f64,
    at: Timestamp,
    actor: &Actor,
) {
    let ev = MarketEvent::ReturnsObserved {
        symbol: Symbol::new(symbol),
        return_: ReturnRate::new(Decimal::from_f64_retain(value).unwrap()),
    };
    log.append(market::codec::encode(
        &ev,
        EventId::new(),
        at,
        at,
        actor.clone(),
    ))
    .unwrap();
}
