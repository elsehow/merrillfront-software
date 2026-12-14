use super::*;
use cashflow::{
    CashflowEvent, CategoryFacet, Condition, CurrencyFacet, FacetBag, PathDependenceFacet, Period,
    SocialInsuranceFacet, TaxFacet,
};
use domain::{currency::Currency, id::RecurringId};
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

const BINDING: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

struct RoundTrip<'a> {
    chain: &'a JointMCSamplerChain,
    restore: bool,
    expect_disability: bool,
    initializations: Arc<AtomicUsize>,
}
impl RoundTrip<'_> {
    fn roundtrip(&self, state: &mut JointMCPathState, seed: u64, last: Option<Timestamp>) {
        if !self.restore {
            return;
        }
        let original = serde_json::to_vec(state).unwrap();
        let bytes = serde_json::to_vec(
            &self
                .chain
                .archive_state(state, BINDING, seed, last)
                .unwrap(),
        )
        .unwrap();
        let saved: archive::Archive = serde_json::from_slice(&bytes).unwrap();
        *state = self
            .chain
            .restore_state(&saved, BINDING, seed, last)
            .unwrap();
        assert_eq!(serde_json::to_vec(state).unwrap(), original);
    }
}
impl SamplerChain for RoundTrip<'_> {
    type PathState = (JointMCPathState, Option<Timestamp>);
    fn init_path(&self, view: &SimView, seed: u64) -> Self::PathState {
        self.initializations.fetch_add(1, Ordering::Relaxed);
        let mut state = self.chain.init_path(view, seed);
        assert!(
            !self.expect_disability
                || state
                    .disability
                    .episodes_by_member
                    .values()
                    .any(|episodes| !episodes.is_empty())
        );
        self.roundtrip(&mut state, seed, None);
        (state, None)
    }
    fn opening(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        self.roundtrip(&mut state.0, seed, state.1);
        self.chain.opening(view, &mut state.0, t, seed, counter)
    }
    fn fire(
        &self,
        view: &SimView,
        state: &mut Self::PathState,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        let events = self.chain.fire(view, &mut state.0, t, seed, counter);
        state.1 = Some(t);
        self.roundtrip(&mut state.0, seed, state.1);
        events
    }
}

fn young_household() -> (EventLog, MemberId) {
    let mut log = EventLog::in_memory();
    let member = MemberId::new();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: HouseholdId::new(),
            founding_member: member,
        },
        EventId::new(),
        ts(2026, 1),
        actor.clone(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
            id: member,
            dob: Date::from_ymd(1990, 1, 1).unwrap(),
            citizenship: vec![CountryCode::CA],
            sex: Sex::Female,
        },
        EventId::new(),
        ts(2026, 1),
        actor.clone(),
    ))
    .unwrap();
    let salary = CashflowEvent::RecurringIncomeStarted {
        id: RecurringId::new(),
        category: "salary".into(),
        member,
        amount_per_period: Currency::from_f64(5000.),
        period: Period::Monthly,
        start: Date::from_ymd(2026, 1, 1).unwrap(),
        end: None,
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
            currency: CurrencyFacet::Usd,
        },
    };
    let rent = CashflowEvent::RecurringExpenseStarted {
        id: RecurringId::new(),
        category: "housing_family".into(),
        payer: member,
        amount_per_period: Currency::from_f64(1000.),
        period: Period::Monthly,
        start: Date::from_ymd(2026, 1, 1).unwrap(),
        end: None,
        facets: FacetBag {
            category: CategoryFacet::Essential,
            path_dependence: PathDependenceFacet::Independent,
            tax: TaxFacet::TaxFree,
            social_insurance: SocialInsuranceFacet::None,
            currency: CurrencyFacet::Usd,
        },
        condition: Condition::AnyMemberAlive(vec![member]),
    };
    for event in [salary, rent] {
        log.append(cashflow::codec::encode(
            &event,
            EventId::new(),
            ts(2026, 1),
            ts(2026, 1),
            actor.clone(),
        ))
        .unwrap();
    }
    (log, member)
}

#[test]
fn sampler_restoration_preserves_native_event_stream_and_hazard_interactions() {
    let (log, member) = young_household();
    let mut chain = build_test_chain_with_forced_move(0.95);
    chain.mortality = chain.mortality.with_household_select_multiplier(0.);
    // Synthetic high incidence ensures the fixture exercises live disability
    // state; the production incidence bracket intentionally caps multipliers.
    let mut disability = chain.disability.data().clone();
    disability.incidence.annual_bound = [0.99, 0.999];
    chain.disability = crate::disability::DisabilitySampler::new(
        disability,
        events::SamplerId("checkpoint-synthetic-disability".into()),
    )
    .with_member_occupation(
        member,
        crate::disability::MemberOccupation::resilient_white_collar(1.),
    );
    chain.unemployment = chain.unemployment.with_separation_probability_pin(0.2);
    // Use the varying synthetic equity column for this test's rent-level driver.
    chain.forced_move = chain
        .forced_move
        .with_capgain_symbol(domain::symbol::Symbol::new("SYNTH_STOCKS"));
    let turns: Vec<_> = (0..120)
        .map(|m| ts(2026 + m / 12, 1 + (m % 12) as u32))
        .collect();
    let run = |restore| {
        let initialized = Arc::new(AtomicUsize::new(0));
        let runner = crate::MCRunner::new(
            RoundTrip {
                chain: &chain,
                restore,
                expect_disability: true,
                initializations: initialized.clone(),
            },
            turns.clone(),
        );
        let result = runner.run_path(&log, 42);
        assert_eq!(initialized.load(Ordering::Relaxed), 1);
        result
    };
    let control = run(false);
    let restored = run(true);
    assert_eq!(
        restored.log.iter().collect::<Vec<_>>(),
        control.log.iter().collect::<Vec<_>>()
    );
    assert_eq!(restored.portfolio_state, control.portfolio_state);
    assert_eq!(
        restored.realized_price_level_by_month,
        control.realized_price_level_by_month
    );
    let events = restored
        .log
        .iter()
        .filter(|e| e.actor != Actor::System(SystemActor::InitialPlanIngest))
        .collect::<Vec<_>>();
    let mut variants = std::collections::BTreeMap::new();
    for event in &events {
        *variants.entry(event.variant.as_str()).or_insert(0) += 1;
    }
    assert!(
        events
            .iter()
            .any(|e| e.variant == "CashflowEvent::RecurringIncomeModified"),
        "{variants:?}"
    );
    assert!(
        events
            .iter()
            .any(|e| e.variant == "CashflowEvent::RecurringIncomeStopped")
    );
    assert!(
        events
            .iter()
            .any(|e| e.variant == "CashflowEvent::RecurringExpenseModified")
    );
}

#[test]
fn sampler_restoration_preserves_native_mortality_and_terminal_boundary() {
    let chain = build_test_chain();
    let (log, _, _) = build_log(); // Older synthetic household, ordinary mortality table.
    let turns: Vec<_> = (0..120)
        .map(|m| ts(2026 + m / 12, 1 + (m % 12) as u32))
        .collect();
    let run = |restore| {
        let initialized = Arc::new(AtomicUsize::new(0));
        let runner = crate::MCRunner::new(
            RoundTrip {
                chain: &chain,
                restore,
                expect_disability: false,
                initializations: initialized.clone(),
            },
            turns.clone(),
        );
        let result = runner.run_path(&log, 42);
        assert_eq!(initialized.load(Ordering::Relaxed), 1);
        result
    };
    let control = run(false);
    let restored = run(true);
    assert_eq!(
        restored.log.iter().collect::<Vec<_>>(),
        control.log.iter().collect::<Vec<_>>()
    );
    assert_eq!(restored.portfolio_state, control.portfolio_state);
    assert!(
        restored
            .log
            .iter()
            .any(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
    );
}

#[test]
fn whole_runner_checkpoint_preserves_joint_world_and_terminal_events() {
    let runner = crate::MCRunner::new(
        build_test_chain(),
        (0..120)
            .map(|m| ts(2026 + m / 12, 1 + (m % 12) as u32))
            .collect(),
    );
    let (log, _, _) = build_log();
    let control = runner.run_path(&log, 42);
    let mut tax = crate::IdentityRewriter;
    let mut session = runner.begin_path_with_rewriter(&log, 42, &mut tax);
    loop {
        let checkpoint = session.checkpoint(BINDING).unwrap();
        drop(session);
        session = runner
            .restore_path_with_rewriter(checkpoint.bytes(), checkpoint.sha256(), BINDING, &mut tax)
            .unwrap();
        assert_eq!(
            session.checkpoint(BINDING).unwrap().bytes(),
            checkpoint.bytes()
        );
        if session.is_complete() {
            break;
        }
        session.advance(7).unwrap();
    }
    let resumed = session.finish().unwrap().0;
    assert_eq!(
        resumed.log.iter().collect::<Vec<_>>(),
        control.log.iter().collect::<Vec<_>>()
    );
    assert_eq!(resumed.portfolio_state, control.portfolio_state);
    assert_eq!(
        resumed.realized_price_level_by_month,
        control.realized_price_level_by_month
    );
    assert!(
        resumed
            .log
            .iter()
            .any(|e| e.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
    );
}

#[test]
fn sampler_archive_rejects_changed_identity_boundary_and_market_coordinates() {
    let chain = build_test_chain();
    let (log, _, _) = build_log();
    let household = HouseholdSnapshot::from_log(&log).unwrap();
    let portfolio = PortfolioState::new(500_000., 0.6);
    let market = MarketState::empty();
    let cash = CashflowState::empty();
    let preferences = PreferenceSnapshot::default();
    let tax = TaxState::default();
    let horizon = TimeRange::new(ts(2026, 1), 120);
    let view = SimView::new(
        &log,
        &portfolio,
        &market,
        &cash,
        &preferences,
        &household,
        &tax,
        &horizon,
    );
    let mut state = chain.init_path(&view, 42);
    chain.opening(&view, &mut state, ts(2026, 1), 42, &mut 0);
    chain.fire(&view, &mut state, ts(2026, 1), 42, &mut 0);
    let saved = chain
        .archive_state(&state, BINDING, 42, Some(ts(2026, 1)))
        .unwrap();
    assert!(
        chain
            .restore_state(&saved, &"b".repeat(64), 42, Some(ts(2026, 1)))
            .is_err()
    );
    assert!(
        chain
            .restore_state(&saved, BINDING, 43, Some(ts(2026, 1)))
            .is_err()
    );
    assert!(chain.restore_state(&saved, BINDING, 42, None).is_err());
    let value = serde_json::to_value(saved).unwrap();
    for (pointer, replacement) in [
        ("/schema_version", serde_json::json!(2)),
        ("/state/market/seed", serde_json::json!(43)),
        ("/state/market/indices/0", serde_json::json!(u32::MAX)),
        ("/state/market/prior", serde_json::Value::Null),
        ("/state/market/scratch", serde_json::json!([])),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        let saved: archive::Archive = serde_json::from_value(changed).unwrap();
        assert!(
            chain
                .restore_state(&saved, BINDING, 42, Some(ts(2026, 1)))
                .is_err(),
            "accepted {pointer}"
        );
    }
}
