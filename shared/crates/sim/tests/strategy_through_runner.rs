//! Integration test: `MCRunner::with_strategy(...)` materializes strategy
//! emissions into the path log alongside sampler emissions.
//!
//! Validates the full Phase 1d.4 pipeline:
//! 1. Sampler emits stochastic events (`MarketEvent::ReturnsObserved`)
//!    via `BlockBootstrapSampler::sample`.
//! 2. Strategy emits decisions (`Action::Withdrawal(...)`) via
//!    `MockStrategy::act`.
//! 3. `MCRunner` materializes each Action into an `EventEnvelope` tagged
//!    with `Actor::System(SystemActor::Strategy(strategy.id()))`.
//! 4. The path log contains, per turn, the sampler emissions followed
//!    by the materialized strategy events in declared order.
//! 5. Strategy event payloads decode back to the original `Action`
//!    bit-identically.

use domain::YearMonth;
use domain::currency::Currency;
use domain::symbol::Symbol;
use events::{Actor, EventLog, SamplerId, StrategyId, SystemActor};
use market::MarketObservation;
use rust_decimal::Decimal;
use sim::{Action, BlockBootstrapSampler, MCRunner, MockStrategy, WithdrawalDecision, action};

use test_support::{monthly_turns, ts};
fn small_series() -> Vec<MarketObservation> {
    vec![
        MarketObservation::test_fixture(YearMonth::new(2026, 1).unwrap(), 0.01, 0.002, 0.0, 0.0),
        MarketObservation::test_fixture(YearMonth::new(2026, 2).unwrap(), 0.02, 0.003, 0.0, 0.0),
    ]
}

fn fixture_withdrawal() -> Action {
    Action::Withdrawal(WithdrawalDecision::single_account_default(
        Currency::new(Decimal::new(1000, 0)),
        Currency::new(Decimal::new(500, 0)),
        Currency::new(Decimal::new(250, 0)),
    ))
}

fn build_runner(num_months: u32) -> MCRunner<BlockBootstrapSampler, MockStrategy> {
    let sampler = BlockBootstrapSampler::new(
        small_series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("sampler-test".into()),
    );
    let strategy = MockStrategy::new(StrategyId("strategy-test".into()), fixture_withdrawal());
    let turns = monthly_turns((2026, 1), num_months as usize);
    MCRunner::with_strategy(sampler, strategy, turns)
}

#[test]
fn single_turn_has_sampler_emissions_followed_by_materialized_action() {
    let runner = build_runner(1);
    let log = runner.run_path(&EventLog::in_memory(), 42).log;

    // 6 sampler emissions (stocks + bonds + real_rate + inflation +
    // synth_tips + cad_usd; bead 1th) + 1 strategy emission = 7 total
    assert_eq!(log.len(), 7, "6 returns + 1 withdrawal = 7 events");

    let events: Vec<_> = log.iter().collect();
    // Order check: first six events come from the sampler; seventh comes
    // from the strategy.
    for (i, event) in events.iter().enumerate().take(6) {
        assert!(
            matches!(event.actor, Actor::System(SystemActor::Sampler(_))),
            "event {i} is a sampler emission"
        );
    }
    assert!(
        matches!(events[6].actor, Actor::System(SystemActor::Strategy(_))),
        "seventh event is a strategy emission"
    );
}

#[test]
fn strategy_event_actor_carries_strategy_id() {
    let runner = build_runner(1);
    let log = runner.run_path(&EventLog::in_memory(), 42).log;

    let strategy_event = log
        .iter()
        .find(|e| matches!(e.actor, Actor::System(SystemActor::Strategy(_))))
        .expect("strategy event present");

    match &strategy_event.actor {
        Actor::System(SystemActor::Strategy(id)) => {
            assert_eq!(id.0.as_str(), "strategy-test");
        }
        _ => panic!("expected Strategy actor"),
    }
}

#[test]
fn strategy_event_payload_decodes_to_original_action() {
    let runner = build_runner(1);
    let log = runner.run_path(&EventLog::in_memory(), 42).log;

    let strategy_event = log
        .iter()
        .find(|e| e.variant.starts_with("Action::"))
        .expect("Action envelope present");

    let decoded = action::codec::decode(strategy_event).expect("decode succeeds");
    assert_eq!(decoded, fixture_withdrawal());
}

#[test]
fn multi_turn_path_interleaves_sampler_and_strategy_events_per_turn() {
    let num_turns = 3;
    let runner = build_runner(num_turns);
    let log = runner.run_path(&EventLog::in_memory(), 42).log;

    // Per turn: 6 sampler (incl. cad_usd, bead 1th) + 1 strategy = 7 events.
    // Total: 21 events.
    assert_eq!(log.len(), (num_turns * 7) as usize);

    let turns = monthly_turns((2026, 1), num_turns as usize);
    let occurred: Vec<_> = log.iter().map(|e| e.occurred_at).collect();
    // Per turn, seven events share the same occurred_at (6 sampler legs
    // incl. cad_usd, then 1 strategy; bead 1th).
    for (i, &t) in turns.iter().enumerate() {
        let base = i * 7;
        assert_eq!(occurred[base], t, "sampler-1 (stocks) at turn {i}");
        assert_eq!(occurred[base + 1], t, "sampler-2 (bonds) at turn {i}");
        assert_eq!(occurred[base + 2], t, "sampler-3 (real_rate) at turn {i}");
        assert_eq!(occurred[base + 3], t, "sampler-4 (inflation) at turn {i}");
        assert_eq!(occurred[base + 4], t, "sampler-5 (synth_tips) at turn {i}");
        assert_eq!(occurred[base + 5], t, "sampler-6 (cad_usd) at turn {i}");
        assert_eq!(occurred[base + 6], t, "strategy at turn {i}");
    }
}

#[test]
fn deterministic_same_seed_same_path_with_strategy() {
    let a = build_runner(3).run_path(&EventLog::in_memory(), 42).log;
    let b = build_runner(3).run_path(&EventLog::in_memory(), 42).log;

    let a_payloads: Vec<_> = a.iter().map(|e| e.payload.clone()).collect();
    let b_payloads: Vec<_> = b.iter().map(|e| e.payload.clone()).collect();
    assert_eq!(a_payloads, b_payloads);
}

#[test]
fn no_strategy_runner_produces_only_sampler_events() {
    // Sanity check that MCRunner::new (the NoStrategy constructor)
    // continues to work post-trait-change.
    let sampler = BlockBootstrapSampler::new(
        small_series(),
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("sampler-only".into()),
    );
    let turns = monthly_turns((2026, 1), 2);
    let runner = MCRunner::new(sampler, turns);
    let log = runner.run_path(&EventLog::in_memory(), 42).log;

    // 2 turns × 6 sampler emissions (incl. cad_usd, bead 1th) = 12. No
    // strategy events.
    assert_eq!(log.len(), 12);
    for env in log.iter() {
        assert!(
            matches!(env.actor, Actor::System(SystemActor::Sampler(_))),
            "no strategy emissions present"
        );
    }
}
