//! Household event-log fixtures: the salaried / essential / retired /
//! CAD-income households the hazard + intervention harnesses run on.

use cashflow::{
    CashflowEvent, CategoryFacet, FacetBag, PathDependenceFacet, Period, SocialInsuranceFacet,
    TaxFacet,
};
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::time::Date;
use events::{Actor, EventLog, SystemActor};
use rust_decimal::Decimal;

use crate::time::ts;
use crate::{SALARY, START};

/// Essential / Independent / TaxFree / no-SI / USD — the recurring-essential
/// facet bag the fixture expenses share.
pub fn essential_usd_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Essential,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        currency: cashflow::CurrencyFacet::Usd,
    }
}

/// Income / EmploymentSalary / CA-CPP-EI facets in the given currency — the
/// salary-stream facet bag, parameterized for CAD-earner fixtures.
pub fn salary_facets_in(currency: cashflow::CurrencyFacet) -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::EmploymentSalary,
        social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
        currency,
    }
}

pub fn income_facets() -> FacetBag {
    salary_facets_in(cashflow::CurrencyFacet::Usd)
}

/// A single-member, working-age, SALARIED household — the fixture that makes
/// disability/unemployment income shocks actually bite (vs. the existing
/// aged/no-salary chains). `member` is `age` at the 2026-01 horizon start and
/// earns `SALARY`/mo for the whole horizon. Returns the log + ids.
pub struct SalariedHousehold {
    pub log: EventLog,
    pub household: HouseholdId,
    pub member: MemberId,
    /// Id of the salary stream's `RecurringIncomeStarted` event. CAUTION: for
    /// the no-salary [`retired_no_salary_household`] fixture this id is
    /// DANGLING (a fresh id matching no event in the log) and must not be used
    /// to target the salary stream.
    pub salary_id: RecurringId,
}

pub fn salaried_household(age: u32, sex: Sex) -> SalariedHousehold {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = ts(START.0, START.1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let salary_id = RecurringId::new();
    let dob = Date::from_ymd(START.0 - age as i32, 1, 1).unwrap();

    log.append(plan::build_event(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    log.append(plan::build_person_event(
        &plan::PersonEvent::Birthed {
            id: member,
            dob,
            citizenship: vec![],
            sex,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    // Salary runs past the horizon end so the control earns every month.
    let ev = CashflowEvent::RecurringIncomeStarted {
        id: salary_id,
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::new(SALARY, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: Some(Date::from_ymd(START.0 + 50, 1, 1).unwrap()),
        facets: income_facets(),
    };
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        founding_ts,
        founding_ts,
        actor,
    ))
    .unwrap();

    SalariedHousehold {
        log,
        household: hh,
        member,
        salary_id,
    }
}

/// The default salaried fixture used by the properties: a working-age (40)
/// member, so natural mortality almost never fires across a 10y horizon —
/// income hazards dominate the wealth signal. Properties that need a real death
/// force the high-hazard table via `chain_with_toggles(.., force_death=true)`.
pub fn default_household() -> SalariedHousehold {
    salaried_household(40, Sex::Male)
}

/// A salaried household that ALSO carries a base recurring essential expense
/// (`Essential`-tagged) the household must fund every month. The disability
/// care expense ADDS to this target; when income drops the strategy can't fund
/// it from the depleting portfolio, so `essential_shortfall` (→ `ess_es`) bites.
/// This is the fixture for the disability essential-CVaR property (P1).
pub fn household_with_essential(age: u32, sex: Sex, base_essential: i64) -> SalariedHousehold {
    let mut hh = salaried_household(age, sex);
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let t0 = ts(START.0, START.1);
    let ev = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "household_essential".into(),
        payer: hh.member,
        amount_per_period: Currency::<USD>::new(Decimal::new(base_essential, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: Some(Date::from_ymd(START.0 + 50, 1, 1).unwrap()),
        condition: cashflow::Condition::MemberAlive(hh.member),
        facets: FacetBag {
            category: CategoryFacet::Essential,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    hh.log
        .append(cashflow::codec::encode(&ev, EventId::new(), t0, t0, actor))
        .unwrap();
    hh
}

/// The default income-dependent household for the essential-CVaR property:
/// working-age, salaried, with the base essential expense.
pub fn essential_household() -> SalariedHousehold {
    household_with_essential(40, Sex::Male, crate::BASE_ESSENTIAL)
}

/// A RETIRED, NO-SALARY single-member household with a base essential expense —
/// PURE decumulation (`age`, the member's only cashflow is the essential it must
/// fund). The fixture for the annuity longevity property (gr9g): with no salary
/// masking, the depleting portfolio cannot fund the essential over the horizon →
/// a genuine `essential_shortfall` (→ `ess_es`), which the SPIA payout (the only
/// income) then REDUCES. (The salaried fixtures' $10k/mo income fully covers the
/// essential, so `ess_es` is identically 0 there and the annuity signal is
/// invisible — see the gr9g design note.) Default age 70 so the annuitant is a
/// realistic SPIA buyer and most paths still survive the 10y horizon (longevity).
///
/// CAUTION: this fixture appends NO salary event, so the returned
/// `salary_id` is dangling (a fresh `RecurringId` matching no event in the
/// log) — it must not be used to target the salary stream.
pub fn retired_no_salary_household(age: u32, sex: Sex, base_essential: i64) -> SalariedHousehold {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding = ts(START.0, START.1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let dob = Date::from_ymd(START.0 - age as i32, 1, 1).unwrap();
    log.append(plan::build_event(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        founding,
        actor.clone(),
    ))
    .unwrap();
    log.append(plan::build_person_event(
        &plan::PersonEvent::Birthed {
            id: member,
            dob,
            citizenship: vec![],
            sex,
        },
        EventId::new(),
        founding,
        actor.clone(),
    ))
    .unwrap();
    // The base essential expense — the member's ONLY cashflow (no salary).
    let ev = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "household_essential".into(),
        payer: member,
        amount_per_period: Currency::<USD>::new(Decimal::new(base_essential, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: Some(Date::from_ymd(START.0 + 50, 1, 1).unwrap()),
        condition: cashflow::Condition::MemberAlive(member),
        facets: FacetBag {
            category: CategoryFacet::Essential,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Usd,
        },
    };
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        founding,
        founding,
        actor,
    ))
    .unwrap();
    SalariedHousehold {
        log,
        household: hh,
        member,
        salary_id: RecurringId::new(),
    }
}

/// A CAD-tagged-income household: a salaried member whose salary stream carries
/// `CurrencyFacet::Cad`. Under a non-parity `SYNTH_CADUSD` leg the live income
/// accessor converts this stream at the path FX rate (bead 1th / ADR 0054), so
/// the FX leg is observable through the joint chain. Returns the log + ids.
pub fn cad_income_household(age: u32, sex: Sex) -> SalariedHousehold {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = ts(START.0, START.1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let salary_id = RecurringId::new();
    let dob = Date::from_ymd(START.0 - age as i32, 1, 1).unwrap();
    log.append(plan::build_event(
        &plan::HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    log.append(plan::build_person_event(
        &plan::PersonEvent::Birthed {
            id: member,
            dob,
            citizenship: vec![],
            sex,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    let ev = CashflowEvent::RecurringIncomeStarted {
        id: salary_id,
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::new(SALARY, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(START.0, START.1, 1).unwrap(),
        end: Some(Date::from_ymd(START.0 + 50, 1, 1).unwrap()),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: SocialInsuranceFacet::None,
            currency: cashflow::CurrencyFacet::Cad,
        },
    };
    log.append(cashflow::codec::encode(
        &ev,
        EventId::new(),
        founding_ts,
        founding_ts,
        actor,
    ))
    .unwrap();
    SalariedHousehold {
        log,
        household: hh,
        member,
        salary_id,
    }
}
