//! End-to-end Phase 3 integration: JointMCSamplerChain + scoring
//! pipeline through `run_experiment`. Exercises the full chain from
//! mortality draws through wealth_at_death emission, household-end
//! detection, lifespan capping, and worst-seed re-runnability.
//!
//! Uses `NoStrategy` (no withdrawals emitted) so the test stays focused
//! on the sampler chain + scoring layer rather than any particular
//! retirement-strategy's behavior. A TPAW-based version with real
//! consumption / floor-violation assertions belongs at the strategy
//! crate level once Phase 1d's golden fixtures grow a household member
//! with a real sex/dob — out of scope for the in-crate Phase 3
//! integration test.
//!
//! Per docs/plans/2026-05-13-phase-3-plan.md §Task 12.

use cashflow::CashflowState;
use domain::country::CountryCode;
use domain::id::{EventId, HouseholdId, MemberId};
use domain::sex::Sex;
use domain::time::{Date, TimeRange, Timestamp};
use events::{Actor, EventLog, SystemActor};
use market::{MarketObservation, MarketState};
use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};
use scoring::run_experiment;
use sim::HouseholdSnapshot;
use sim::PortfolioState;
use sim::joint_mc::JointMCSamplerChain;
use sim::runner::MCRunner;

use test_support::{monthly_turns, ts};
fn build_prior_with_aged_member(dob: Date) -> (EventLog, HouseholdId, MemberId) {
    let mut log = EventLog::in_memory();
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let founding_ts = ts(2026, 1);
    let hh = HouseholdId::new();
    let member = MemberId::new();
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
            citizenship: vec![CountryCode::CA],
            sex: Sex::Female,
        },
        EventId::new(),
        founding_ts,
        actor,
    ))
    .unwrap();
    (log, hh, member)
}

fn build_joint_chain() -> JointMCSamplerChain {
    // Routed through the canonical constructor (bead rygi — ONE source of truth
    // for the four-sampler chain). Tiny block-bootstrap series (block 1, two
    // synthetic rows so the bootstrap has material to draw from — the
    // integration test doesn't need realistic returns), the bare statcan period
    // table (no overlays), vendored disability + unemployment data, no hazard
    // toggles, and the `"integration"` SamplerId prefix this site has always
    // used. The canonical builder uses the SYNTH_-prefixed macro symbol names;
    // this test asserts on n_paths / ess_es finiteness / worst-seed bounds /
    // MemberDeceased counts / lifespan, none of which key on the real_rate /
    // inflation macro symbol identity.
    use domain::YearMonth;
    let series = vec![
        MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.005, 0.002, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), -0.01, 0.001, 0.0, 0.0),
    ];
    let table_path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../sim/data/mortality/statcan_life_table_2026.toml");
    sim::canonical_v3_chain(sim::CanonicalChainConfig {
        market: sim::MarketSpec::Synthetic {
            series,
            block_size: 1,
        },
        mortality: sim::MortalitySpec::BareTableFile(&table_path),
        anchor: ts(2026, 1),
        id_prefix: "integration",
        disability_overrides: Vec::new(),
        unemployment_separation_pin: None,
        fx_level_pin: None,
        equity_real_drift_pin: None,
        house_real_drift_pin: None,
        forced_move_annual_prob: 0.0,
        block_size_override: None,
    })
    .expect("build canonical integration chain")
}

#[test]
fn end_to_end_pipeline_yields_finite_policy_score() {
    // Aged member (born 1936 → age ~90 at horizon start) makes
    // MemberDeceased events likely within a 60-month horizon, so
    // scoring exercises both code paths (household-survives and
    // household-ends).
    let (prior, _, _) = build_prior_with_aged_member(Date::from_ymd(1936, 1, 1).unwrap());
    let chain = build_joint_chain();
    let turns = monthly_turns((2026, 1), 60);
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        sim::strategy::NoStrategy,
        turns,
        PortfolioState::new(500_000.0, 0.6),
    );
    let seeds: Vec<u64> = (1..=100).collect();
    let policy = run_experiment(&runner, &prior, &seeds, 0.10);

    assert_eq!(policy.n_paths, 100);
    assert!(
        policy.ess_es.is_finite() && policy.ess_es >= 0.0,
        "ess_es must be finite and non-negative: {}",
        policy.ess_es
    );
    // ceil(100 · 0.10) = 10 worst seeds.
    assert!(
        (1..=10).contains(&policy.worst_seeds.len()),
        "worst_seeds bounded: got {}",
        policy.worst_seeds.len()
    );
}

#[test]
fn aged_member_produces_some_member_deceased_events() {
    // Direct exercise of the sampler chain: with a 90-year-old member
    // and a 60-month horizon, at least one of 50 paths should produce
    // a MemberDeceased event. (Probability of surviving 60 months
    // starting at age 90 is well below 50% per statcan.)
    let (prior, _, _) = build_prior_with_aged_member(Date::from_ymd(1936, 1, 1).unwrap());
    let chain = build_joint_chain();
    let turns = monthly_turns((2026, 1), 60);
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        sim::strategy::NoStrategy,
        turns,
        PortfolioState::new(500_000.0, 0.6),
    );

    let mut total_deaths = 0;
    for seed in 1..=50u64 {
        let result = runner.run_path(&prior, seed);
        for env in result.log.iter() {
            if env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
                total_deaths += 1;
            }
        }
    }
    assert!(
        total_deaths > 0,
        "expected at least one MemberDeceased across 50 paths with a 90-year-old member; got {total_deaths}"
    );
}

#[test]
fn worst_seeds_are_re_runnable_byte_exactly() {
    // Worst-seed re-runnability: re-running the runner on a specific
    // seed must produce the same log byte-for-byte. This is the
    // contract Phase 4 BO relies on — if a worst-tail seed surfaces
    // during optimization, replaying it must reproduce the same path.
    let (prior, _, _) = build_prior_with_aged_member(Date::from_ymd(1955, 1, 1).unwrap());
    let chain = build_joint_chain();
    let turns = monthly_turns((2026, 1), 36);
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        sim::strategy::NoStrategy,
        turns,
        PortfolioState::new(500_000.0, 0.6),
    );
    let seeds: Vec<u64> = (1..=20).collect();
    let policy = run_experiment(&runner, &prior, &seeds, 0.25);
    assert!(!policy.worst_seeds.is_empty());

    // Re-run each worst seed; byte-identity check on the resulting log
    // (envelope ids will differ — they're generated per call — so we
    // compare on variant + occurred_at + payload bytes instead).
    for &seed in &policy.worst_seeds {
        let a = runner.run_path(&prior, seed).log;
        let b = runner.run_path(&prior, seed).log;
        let a_summary: Vec<(String, Timestamp, Vec<u8>)> = a
            .iter()
            .map(|e| (e.variant.clone(), e.occurred_at, e.payload.clone()))
            .collect();
        let b_summary: Vec<(String, Timestamp, Vec<u8>)> = b
            .iter()
            .map(|e| (e.variant.clone(), e.occurred_at, e.payload.clone()))
            .collect();
        assert_eq!(
            a_summary, b_summary,
            "non-deterministic path at seed {seed}: variant/time/payload diverged"
        );
    }
}

#[test]
fn surviving_household_yields_horizon_lifespan_in_aggregate() {
    // Young member (age 26 at start) over a short horizon: every
    // path's household survives → every PathScore has
    // lifespan_months == horizon. Check via direct path-by-path
    // scoring rather than the aggregator (which collapses lifespan
    // information).
    use scoring::score_path;
    use sim::runner::CompletedPathScratch;

    let (prior, _, _) = build_prior_with_aged_member(Date::from_ymd(2000, 1, 1).unwrap());
    let chain = build_joint_chain();
    let turns = monthly_turns((2026, 1), 12);
    let horizon_len = turns.len() as u32;
    let runner = MCRunner::with_strategy_and_portfolio(
        chain,
        sim::strategy::NoStrategy,
        turns,
        PortfolioState::new(500_000.0, 0.6),
    );
    let mut scratch = CompletedPathScratch::new();
    for seed in 1..=20u64 {
        let result = runner.run_path(&prior, seed);
        let view = runner.view_for_completed_path(&result, &mut scratch);
        let s = score_path(&view);
        assert_eq!(
            s.lifespan_months, horizon_len,
            "young member should survive 12-month horizon at seed {seed}"
        );
    }

    // Quiet the unused-imports lint for items required only by other
    // tests in this module.
    let _ = HouseholdSnapshot::empty;
    let _ = MarketState::empty;
    let _ = CashflowState::empty;
    let _ = TimeRange::new;
}
