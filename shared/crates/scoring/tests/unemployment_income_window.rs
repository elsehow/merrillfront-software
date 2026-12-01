//! Regression tests for two unemployment income-window bugs that could
//! incorrectly increase wealth after a job loss:
//!
//! - BUG #1 (`ms_original_end` returned `None`): a re-employment restart ran
//!   OPEN-ENDED to the horizon instead of terminating at the original stream's
//!   `end`. A single separation thus converted a finite-career salary into one
//!   paying decades of spurious post-retirement income.
//!
//! - BUG #2 (no active-window gate): every tracked member was marked `Employed`
//!   from month 0, so a member whose salary STARTS in the future (a child's
//!   materialized adult-phase income) could "separate" before it began and the
//!   restart pulled the income forward, before its real start.
//!
//! Both are asserted here on a single-member household with a salary occupying a
//! sub-window of the horizon, under a forced separation pin, by reading the
//! live `net_income_at_mfn` outside the salary window.

use testkit::*;

use cashflow::event::{CashflowEvent, Period};
use cashflow::facet::{
    CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use cashflow::{MfnWindow, YearMonth};
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::time::Date;
use events::{Actor, EventLog, SystemActor};
use rust_decimal::Decimal;
use sim::PortfolioState;
use sim::runner::{CompletedPathScratch, MCRunner, PathResult};

fn income_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Income,
        path_dependence: PathDependenceFacet::Independent,
        // Self-employed facet → no EI, so these salary-WINDOW assertions aren't
        // confounded by an EI benefit stream (EI is gated on the T4 facet). The
        // window behavior under test is independent of EI eligibility.
        tax: TaxFacet::SelfEmploymentNet,
        social_insurance: SocialInsuranceFacet::None,
        currency: CurrencyFacet::Usd,
    }
}

/// A single-member household whose $10k/mo salary is active only for the
/// calendar window `[START.0 + start_yr, START.0 + end_yr)` (both year offsets
/// from the horizon start). Everything outside that window must carry ZERO
/// salary income — including after an unemployment spell.
fn household_with_salary_window(start_yr: i32, end_yr: i32) -> (EventLog, MemberId) {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = ts(START.0, START.1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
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
            dob: Date::from_ymd(START.0 - 40, 1, 1).unwrap(),
            citizenship: vec![],
            sex: Sex::Male,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    let ev = CashflowEvent::RecurringIncomeStarted {
        id: RecurringId::new(),
        category: "salary".into(),
        member,
        amount_per_period: Currency::<USD>::new(Decimal::new(10_000, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(START.0 + start_yr, 1, 1).unwrap(),
        end: Some(Date::from_ymd(START.0 + end_yr, 1, 1).unwrap()),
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
    (log, member)
}

/// Run one path with unemployment FORCED (pin 1.0 → separation every employed
/// turn) and return the completed log's per-month live `net_income_at_mfn`.
fn forced_unemployment_income(log: &EventLog, member: MemberId) -> Vec<f64> {
    let mut chain = chain_with_toggles(member, &HazardToggles::unemployment_only(), false);
    chain.unemployment.set_separation_probability_pin(1.0);
    // Any strategy works: the income EVENTS are sampler-emitted into the log
    // regardless of the strategy; we read them back via `net_income_at_mfn`.
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        StaticWithdrawalStrategy::new(0.0),
        horizon_turns(),
        PortfolioState::new(INITIAL_BALANCE, STOCK_FRACTION as f32),
    );
    let result = runner.run_path(log, 7);
    let mut scratch = CompletedPathScratch::new();
    let view = completed_view(&result, &mut scratch);
    (0..HORIZON)
        .map(|m| {
            view.cashflow().net_income_at_mfn(MfnWindow {
                start_mfn: m,
                len: 1,
                origin: YearMonth::new(START.0, START.1).unwrap(),
            })[0]
        })
        .collect()
}

#[test]
fn restart_does_not_pay_past_original_end() {
    // BUG #1: salary active [year 1, year 5). A forced separation re-employs at
    // a scarred wage; that restart must STOP at year 5, not run to the horizon.
    let (log, member) = household_with_salary_window(1, 5);
    let income = forced_unemployment_income(&log, member);
    let end_month = 5 * 12;
    let leak: f64 = income[end_month..].iter().sum();
    assert!(
        leak < 1.0,
        "BUG #1: salary paid {leak:.0} after its original end (month {end_month}); \
         a re-employment restart must terminate at the original end, not the horizon"
    );
}

#[test]
fn no_income_before_salary_starts() {
    // BUG #2: salary active [year 4, horizon). With forced separation from month
    // 0, a pre-start "separation" must NOT restart the stream early — there is
    // no job to lose before it begins. Months before year 4 must be zero.
    let (log, member) = household_with_salary_window(4, 50);
    let income = forced_unemployment_income(&log, member);
    let start_month = 4 * 12;
    let early: f64 = income[..start_month].iter().sum();
    assert!(
        early < 1.0,
        "BUG #2: salary paid {early:.0} before its start (month {start_month}); \
         a member whose salary has not begun cannot 'separate' and restart early"
    );
}

// --- local helper: re-project a completed path's live view ---

fn completed_view<'a>(
    result: &'a PathResult,
    scratch: &'a mut CompletedPathScratch,
) -> sim::view::SimView<'a> {
    use cashflow::CashflowState;
    use market::MarketState;
    use sim::household_state::HouseholdSnapshot;
    use sim::tax_state::TaxState;
    scratch.market = MarketState::from_log(&result.log);
    scratch.cashflow = CashflowState::from_log(&result.log);
    scratch.preference = preference::PreferenceSnapshot::default();
    scratch.household =
        HouseholdSnapshot::from_log(&result.log).expect("household projection on path log");
    scratch.tax = TaxState::default();
    scratch.horizon = domain::time::TimeRange::new(ts(START.0, START.1), HORIZON as u32);
    sim::view::SimView::new(
        &result.log,
        &result.portfolio_state,
        &scratch.market,
        &scratch.cashflow,
        &scratch.preference,
        &scratch.household,
        &scratch.tax,
        &scratch.horizon,
    )
}
