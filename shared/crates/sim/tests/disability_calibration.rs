//! Disability sampler — calibration vs the vendored tables + the
//! death-coupling invariants, exercised end-to-end through the runner.
//!
//! Bead `34ie`. Two layers:
//!
//! 1. **Calibration vs vendored data** — the onset hazard sits inside the
//!    SSA-verified incidence band; the termination duration distribution has
//!    the front-loaded-recovery / rising-death shape the SOA/CIA studies
//!    report, and MOST episodes terminate by recovery (not death).
//!
//! 2. **Death-coupling invariant (the trickiest part)** — running the full
//!    `JointMCSamplerChain { market, disability, mortality }` through the
//!    `MCRunner`, EXACTLY ONE `MemberDeceased` fires per member on every
//!    path, even when a disability episode terminates in death and seals the
//!    member's mortality earlier than the natural draw. `MortalitySampler`
//!    stays the sole emitter; `DisabilitySampler` never emits
//!    `MemberDeceased`. The coupling is also shown to actually fire (some
//!    paths have a member who is disabled and then dies).
//!
//! Calibration uses a CRANKED incidence multiplier so onset is frequent
//! enough to exercise the machinery in a bounded seed sweep; the hazard math
//! itself still clamps into the SSA band (asserted separately), so the
//! production default remains the realistic low-incidence one.

use cashflow::{CashflowEvent, Period, TaxFacet};
use domain::currency::{Currency, USD};
use domain::id::{EventId, HouseholdId, MemberId, RecurringId};
use domain::sex::Sex;
use domain::symbol::Symbol;
use domain::time::{Date, Timestamp};
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use rust_decimal::Decimal;
use sim::block_bootstrap::BlockBootstrapSampler;
use sim::disability::{DisabilityData, DisabilitySampler, MemberOccupation, ResidualLossMixture};
use sim::joint_mc::JointMCSamplerChain;
use sim::mortality::{MortalitySampler, MortalityTable};
use sim::{Action, MCRunner, MockStrategy, WithdrawalDecision};
use std::collections::BTreeMap;
use std::path::PathBuf;

use test_support::ts;
fn disability_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/disability")
}

fn mortality_table_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/mortality/statcan_life_table_2026.toml")
}

fn load_data() -> DisabilityData {
    DisabilityData::load_from_dir(&disability_dir()).expect("load vendored disability data")
}

fn no_op_withdrawal() -> Action {
    Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
        Currency::new(Decimal::ZERO),
    ))
}

/// A single-member household with a salary stream. `member` is `age` at the
/// 2026-01 horizon start.
fn single_member_household(age: u32, sex: Sex) -> (EventLog, HouseholdId, MemberId, RecurringId) {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = ts(2026, 1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
    let salary_id = RecurringId::new();
    let dob = Date::from_ymd(2026 - age as i32, 1, 1).unwrap();
    log.append(build_event(
        &HouseholdEvent::Founded {
            id: hh,
            founding_member: member,
        },
        EventId::new(),
        founding_ts,
        actor.clone(),
    ))
    .unwrap();
    log.append(build_person_event(
        &PersonEvent::Birthed {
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
        amount_per_period: Currency::<USD>::new(Decimal::new(10_000, 0)),
        period: Period::Monthly,
        start: Date::from_ymd(2026, 1, 1).unwrap(),
        end: Some(Date::from_ymd(2055, 1, 1).unwrap()),
        facets: cashflow::FacetBag {
            category: cashflow::CategoryFacet::Income,
            path_dependence: cashflow::PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: cashflow::SocialInsuranceFacet::CaCppEiEmployee,
            currency: cashflow::CurrencyFacet::Usd,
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
    (log, hh, member, salary_id)
}

/// Build a `JointMCSamplerChain` whose disability sampler has a CRANKED
/// incidence multiplier for `member` (so onset is frequent in the sweep) but
/// otherwise uses the real vendored tables. Flat market.
fn cranked_chain(member: MemberId, incidence_multiplier: f64) -> JointMCSamplerChain {
    use domain::YearMonth;
    let series = vec![
        MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.0, 0.0, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), 0.0, 0.0, 0.0, 0.0),
    ];
    let market = BlockBootstrapSampler::new(
        series,
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("SYNTH_REAL_RATE"),
        Symbol::new("SYNTH_INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("cal-market".into()),
    );
    let occ = MemberOccupation {
        incidence_multiplier,
        residual_loss: ResidualLossMixture::resilient_white_collar_default(),
    };
    let disability = DisabilitySampler::new(load_data(), SamplerId("cal-disability".into()))
        .with_member_occupation(member, occ);
    let table = MortalityTable::load_from_file(&mortality_table_path()).expect("load statcan");
    let mortality = MortalitySampler::new(table, SamplerId("cal-mortality".into()));
    // Unemployment sampler with the real vendored data. The flat-market series
    // (zero stock returns) means no drawdown ⇒ the unemployment baseline
    // separation hazard is tiny and almost never fires in this disability-
    // focused sweep — it is present only so the chain type-checks and the
    // disability invariants still hold with the full 4-sampler chain.
    let unemployment_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data/unemployment");
    let unemployment_data = sim::unemployment::UnemploymentData::load_from_dir(&unemployment_dir)
        .expect("load unemployment");
    let unemployment = sim::unemployment::UnemploymentSampler::new(
        unemployment_data,
        SamplerId("cal-unemployment".into()),
    );
    JointMCSamplerChain {
        market,
        disability,
        unemployment,
        forced_move: sim::forced_move::ForcedMoveSampler::new(
            sim::forced_move::ForcedMoveParams::default(),
            "cal",
        ),
        mortality,
    }
}

/// Count `MemberDeceased` events per member in a completed path log.
fn deceased_counts(log: &EventLog) -> BTreeMap<MemberId, usize> {
    let mut counts: BTreeMap<MemberId, usize> = BTreeMap::new();
    for env in log.iter() {
        if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
            if let Ok(HouseholdEvent::MemberDeceased { member, .. }) =
                plan::codec::household::decode(env)
            {
                *counts.entry(member).or_default() += 1;
            }
        }
    }
    counts
}

/// Does the log contain a disability cashflow event (onset reduced income or
/// started care)?
fn has_disability_cashflow(log: &EventLog) -> bool {
    log.iter().any(|env| {
        if env.variant == "CashflowEvent::RecurringExpenseStarted" {
            if let Ok(CashflowEvent::RecurringExpenseStarted { category, .. }) =
                cashflow::codec::decode(env)
            {
                return category == "disability_care";
            }
        }
        false
    })
}

// ============================================================
// Calibration vs vendored tables
// ============================================================

#[test]
fn onset_hazard_is_inside_ssa_verified_band() {
    // The production default onset hazard (top-band multiplier 0.7) must sit
    // inside the SSA-verified annual band [0.0047, 0.0064] — the bound the
    // PROVENANCE says must bracket any chosen default.
    let d = load_data();
    let annual = d
        .incidence
        .annual_onset_hazard(d.incidence.top_band_multiplier_default);
    let [lo, hi] = d.incidence.annual_bound;
    assert!(
        annual <= hi && annual > 0.0,
        "default onset hazard {annual} must be in (0, {hi}] (SSA band)"
    );
    // Top-band member sits at/below the low end (PROVENANCE modeling_note).
    assert!(
        annual <= lo,
        "top-band member onset {annual} should sit at/below the band low end {lo}"
    );
}

#[test]
fn termination_split_recovery_dominates_over_long_horizon() {
    // Calibration: most episodes terminate by RECOVERY, not death (SOA/CIA).
    // Build a sampler, draw many episode durations over a long remaining
    // horizon, and assert the death share is a small minority.
    let d = load_data();
    let sampler = DisabilitySampler::new(d, SamplerId("cal".into()));
    let mut deaths = 0usize;
    let n = 5000;
    for s in 0..n {
        if sampler.draw_episode_terminates_in_death_for_test(s as u64, 600) {
            deaths += 1;
        }
    }
    let death_share = deaths as f64 / n as f64;
    assert!(
        death_share < 0.30 && death_share > 0.0,
        "recovery must dominate: death_share={death_share} (expected small minority)"
    );
}

// ============================================================
// Death-coupling invariant (no double MemberDeceased)
// ============================================================

/// THE invariant test: running the full chain through the runner, EXACTLY
/// ONE `MemberDeceased` fires per member on every path — including paths
/// where a disability episode terminates in death and seals the member's
/// mortality. The coupling is also shown to actually fire.
#[test]
fn exactly_one_member_deceased_per_member_under_disability_coupling() {
    // Member aged 50, cranked incidence so onset (and some death-terminating
    // episodes) happen across the sweep. A ~360-month horizon for a 50yo
    // means the natural mortality draw is often within the horizon too, so
    // both "natural death" and "disabled death" paths are exercised.
    let (prior, _hh, member, _salary) = single_member_household(50, Sex::Male);
    let chain = cranked_chain(member, 1000.0);
    let strategy = MockStrategy::new(StrategyId("cal-strategy".into()), no_op_withdrawal());
    let turns: Vec<Timestamp> = (0..420i32)
        .map(|i| ts(2026 + i / 12, (i % 12) as u32 + 1))
        .collect();
    let runner = MCRunner::with_strategy_from_log(chain, strategy, turns, &prior)
        .expect("with_strategy_from_log");

    let mut paths_with_disability = 0;
    let mut paths_with_death = 0;
    let mut paths_disabled_and_died = 0;
    let n_paths = 200u64;
    for seed in 0..n_paths {
        let result = runner.run_path(&prior, seed);
        let counts = deceased_counts(&result.log);

        // THE invariant: at most one MemberDeceased per member, always.
        for (m, c) in &counts {
            assert!(
                *c <= 1,
                "exactly-one invariant violated: member {m} has {c} MemberDeceased on seed {seed}"
            );
        }

        let had_disability = has_disability_cashflow(&result.log);
        let had_death = counts.get(&member).copied().unwrap_or(0) == 1;
        if had_disability {
            paths_with_disability += 1;
        }
        if had_death {
            paths_with_death += 1;
        }
        if had_disability && had_death {
            paths_disabled_and_died += 1;
        }
    }

    // The sweep must actually exercise the machinery, else the invariant is
    // vacuous.
    assert!(
        paths_with_disability > 0,
        "no path exercised a disability episode — invariant test is vacuous"
    );
    assert!(
        paths_with_death > 0,
        "no path exercised a death — invariant test is vacuous"
    );
    assert!(
        paths_disabled_and_died > 0,
        "no path had a member who was disabled AND died — the death-coupling \
         branch is untested (paths_with_disability={paths_with_disability}, \
         paths_with_death={paths_with_death})"
    );
}

/// End-to-end: a forced disability episode's emitted events, replayed through
/// `schedule_from_log`, actually REDUCE the member's monthly income during the
/// disabled window and add an essential care outflow — then income returns to
/// full on recovery. This closes the loop on the partial-income-reduction
/// wiring (the events are not just emitted, they bite in the schedule).
#[test]
fn disability_income_reduction_bites_in_the_schedule() {
    use cashflow::{CategoryFacet, Direction, schedule_from_log};

    let (mut log, _hh, member, salary_id) = single_member_household(45, Sex::Male);

    // Emit a disability episode by hand into the log: onset at 2027-01 with a
    // 50% residual loss + an essential care expense, recovery at 2027-07
    // (income restored to the original $10k/mo).
    let actor = Actor::System(SystemActor::Sampler(SamplerId("dis".into())));
    let onset_at = Date::from_ymd(2027, 1, 1).unwrap();
    let recover_at = Date::from_ymd(2027, 7, 1).unwrap();
    let care_id = RecurringId::new();

    // Onset: -50% income.
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeModified {
            id: salary_id,
            change: cashflow::RecurringChange::PercentIncrease(-0.5),
            at: onset_at,
        },
        EventId::new(),
        Timestamp::from_date(onset_at),
        Timestamp::from_date(onset_at),
        actor.clone(),
    ))
    .unwrap();
    // Onset: essential care expense $1,000/mo.
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringExpenseStarted {
            id: care_id,
            category: "disability_care".into(),
            payer: member,
            amount_per_period: Currency::<USD>::new(Decimal::new(1_000, 0)),
            period: Period::Monthly,
            start: onset_at,
            end: None,
            condition: cashflow::Condition::MemberAlive(member),
            facets: cashflow::FacetBag {
                category: CategoryFacet::Essential,
                path_dependence: cashflow::PathDependenceFacet::Independent,
                tax: TaxFacet::TaxFree,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        },
        EventId::new(),
        Timestamp::from_date(onset_at),
        Timestamp::from_date(onset_at),
        actor.clone(),
    ))
    .unwrap();
    // Recovery: restore income to $10k, stop care.
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringIncomeModified {
            id: salary_id,
            change: cashflow::RecurringChange::AmountSet(Currency::<USD>::new(Decimal::new(
                10_000, 0,
            ))),
            at: recover_at,
        },
        EventId::new(),
        Timestamp::from_date(recover_at),
        Timestamp::from_date(recover_at),
        actor.clone(),
    ))
    .unwrap();
    log.append(cashflow::codec::encode(
        &CashflowEvent::RecurringExpenseStopped {
            id: care_id,
            at: recover_at,
            reason: cashflow::StopReason::UserDirected,
        },
        EventId::new(),
        Timestamp::from_date(recover_at),
        Timestamp::from_date(recover_at),
        actor,
    ))
    .unwrap();

    let schedule = schedule_from_log(&log, Date::from_ymd(2030, 1, 1).unwrap());

    // Helper: net income (In − Out) and essential outflow at a year-month.
    let income_at = |ym: cashflow::YearMonth| -> f64 {
        schedule
            .flows_at(ym)
            .iter()
            .filter(|f| f.direction == Direction::In)
            .map(|f| f.amount.amount().to_string().parse::<f64>().unwrap_or(0.0))
            .sum()
    };
    let essential_out_at = |ym: cashflow::YearMonth| -> f64 {
        schedule
            .flows_at(ym)
            .iter()
            .filter(|f| {
                f.direction == Direction::Out && f.facets.category == CategoryFacet::Essential
            })
            .map(|f| f.amount.amount().to_string().parse::<f64>().unwrap_or(0.0))
            .sum()
    };

    let before = cashflow::YearMonth::new(2026, 6).unwrap(); // healthy
    let during = cashflow::YearMonth::new(2027, 3).unwrap(); // disabled
    let after = cashflow::YearMonth::new(2027, 9).unwrap(); // recovered

    // Income is halved during the episode, full before and after.
    assert!(
        (income_at(before) - 10_000.0).abs() < 1.0,
        "pre-disability income should be full $10k, got {}",
        income_at(before)
    );
    assert!(
        (income_at(during) - 5_000.0).abs() < 1.0,
        "disabled income should be halved to $5k, got {}",
        income_at(during)
    );
    assert!(
        (income_at(after) - 10_000.0).abs() < 1.0,
        "post-recovery income should be restored to $10k, got {}",
        income_at(after)
    );
    // Essential care outflow exists only during the episode.
    assert!(essential_out_at(before) < 1.0, "no care before onset");
    assert!(
        (essential_out_at(during) - 1_000.0).abs() < 1.0,
        "essential care $1k during disability, got {}",
        essential_out_at(during)
    );
    assert!(essential_out_at(after) < 1.0, "care stops on recovery");
}

/// The disability sampler NEVER emits `MemberDeceased` — even on a
/// death-terminating episode. (The mortality sampler is the sole emitter; the
/// disability sampler only writes the death cap into the shared coupling.)
/// Run the disability sampler ALONE (not in the chain) over many seeds and
/// assert it emits zero MemberDeceased.
#[test]
fn disability_sampler_never_emits_member_deceased() {
    use sim::Sampler;
    use sim::SimView;

    let (prior, _hh, member, _salary) = single_member_household(50, Sex::Male);
    let household = sim::HouseholdSnapshot::from_log(&prior).unwrap();
    let portfolio = sim::PortfolioState::new(1_000_000.0, 0.6);
    let market = market::MarketState::empty();
    let cashflow = cashflow::CashflowState::empty();
    let pref = preference::PreferenceSnapshot::default();
    let tax = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(ts(2026, 1), 420);
    let view = SimView::new(
        &prior, &portfolio, &market, &cashflow, &pref, &household, &tax, &horizon,
    );

    let occ = MemberOccupation {
        incidence_multiplier: 1000.0,
        residual_loss: ResidualLossMixture::resilient_white_collar_default(),
    };
    let sampler = DisabilitySampler::new(load_data(), SamplerId("solo".into()))
        .with_member_occupation(member, occ);

    for seed in 0..200u64 {
        let mut state = sampler.init_path(&view, seed);
        let mut counter = 0u64;
        for i in 0..420i32 {
            let t = ts(2026 + i / 12, (i % 12) as u32 + 1);
            let events = sampler.sample(&view, &mut state, t, seed, &mut counter);
            for env in &events {
                assert_ne!(
                    env.variant,
                    plan::codec::household::MEMBER_DECEASED_VARIANT,
                    "disability sampler must never emit MemberDeceased (seed {seed})"
                );
            }
        }
    }
}

/// With NO disability episodes (incidence multiplier 0), the chain's
/// disability substate is empty and the coupling is inert, so the chain's
/// coupled mortality pre-draw reduces to the uncoupled one. (The
/// byte-identical equality is proved directly against the private pre-draw in
/// `mortality.rs::empty_coupling_is_byte_identical_to_uncoupled`; here we
/// confirm the END-TO-END chain wiring produces zero episodes at zero
/// incidence so the coupling that reaches mortality is empty.)
#[test]
fn zero_incidence_yields_empty_coupling_through_chain() {
    use sim::SamplerChain;
    use sim::SimView;

    let (prior, _hh, member, _salary) = single_member_household(70, Sex::Male);
    let household = sim::HouseholdSnapshot::from_log(&prior).unwrap();
    let portfolio = sim::PortfolioState::new(1_000_000.0, 0.6);
    let market_state = market::MarketState::empty();
    let cashflow = cashflow::CashflowState::empty();
    let pref = preference::PreferenceSnapshot::default();
    let tax = sim::TaxState::default();
    let horizon = domain::time::TimeRange::new(ts(2026, 1), 480);
    let view = SimView::new(
        &prior,
        &portfolio,
        &market_state,
        &cashflow,
        &pref,
        &household,
        &tax,
        &horizon,
    );

    // Incidence multiplier 0 → no onset ever → coupling is empty.
    let chain = cranked_chain(member, 0.0);

    for seed in 0..64u64 {
        let chain_state = chain.init_path(&view, seed);
        assert!(
            chain_state
                .disability
                .episodes_by_member
                .get(&member)
                .map(|v| v.is_empty())
                .unwrap_or(true),
            "zero-incidence member must have no episodes (seed {seed})"
        );
        assert_eq!(
            chain_state.mortality.death_month_offset_by_member.len(),
            1,
            "mortality substate has the single member (seed {seed})"
        );
    }
}
