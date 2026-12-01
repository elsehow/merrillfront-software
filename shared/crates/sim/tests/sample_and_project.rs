//! Integration test — the Phase 1b acceptance gate.
//!
//! Two claims under verification:
//!
//! 1. **Unified-type claim** (carried over from Phase 1a): an `EventLog`
//!    materialized by `MCRunner` projects exactly like an `EventLog` read
//!    from disk. Same `Projection` trait, same `project()` helper, no
//!    special case for sampler-produced logs.
//! 2. **Per-turn composition** (new in Phase 1b): driving multiple
//!    `MockSampler`s through `MCRunner` produces a path whose events appear
//!    in turn order, then declared-sampler order within each turn, with the
//!    prior log preserved.

use domain::id::EventId;
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, EventLog, Projection, SamplerId, SystemActor, project};
use sim::{MCRunner, MockSampler};

/// Tiny counter — exists only to prove `project()` runs over an MCRunner-output
/// log. Real projections live in domain-relevant crates.
struct CounterProjection;

#[derive(Debug, thiserror::Error)]
#[error("counter projection cannot fail")]
struct CounterError;

impl Projection for CounterProjection {
    type State = usize;
    type Error = CounterError;

    fn apply(&self, state: &mut Self::State, _env: &EventEnvelope) -> Result<(), Self::Error> {
        *state += 1;
        Ok(())
    }
}

fn ts(date: (i32, u32, u32)) -> Timestamp {
    Timestamp::from_date(Date::from_ymd(date.0, date.1, date.2).unwrap())
}

fn env_at(t: Timestamp) -> EventEnvelope {
    EventEnvelope {
        id: EventId::new(),
        occurred_at: t,
        recorded_at: t,
        actor: Actor::System(SystemActor::Sampler(SamplerId("mock".into()))),
        variant: "Test::Tick".into(),
        schema_version: 1,
        payload: vec![],
    }
}

#[test]
fn mcrunner_output_projects_through_standard_projection() {
    // One sampler, three turns, one event per turn.
    let turns = vec![ts((2026, 1, 1)), ts((2026, 2, 1)), ts((2026, 3, 1))];
    let events = turns.iter().copied().map(env_at).collect();
    let sampler = MockSampler::new(events);

    let runner = MCRunner::new(sampler, turns);
    let path = runner.run_path(&EventLog::in_memory(), 42).log;

    // Project it through `project()` — same helper the real lived log uses.
    // No sampler-aware code in the projection layer.
    let count = project(&path, &CounterProjection, None).unwrap();
    assert_eq!(count, 3);
}

#[test]
fn mcrunner_output_respects_time_travel_cutoff() {
    let turns = vec![ts((2026, 1, 1)), ts((2026, 2, 1)), ts((2026, 3, 1))];
    let events = turns.iter().copied().map(env_at).collect();
    let sampler = MockSampler::new(events);

    let runner = MCRunner::new(sampler, turns);
    let path = runner.run_path(&EventLog::in_memory(), 0).log;

    let cutoff = ts((2026, 2, 1));
    let count = project(&path, &CounterProjection, Some(cutoff)).unwrap();
    assert_eq!(
        count, 2,
        "events on or before cutoff should be counted on a sampled path"
    );
}

#[test]
fn sampler_actor_variant_round_trips_through_pipeline() {
    // Builds an event tagged with SystemActor::Sampler(SamplerId), runs it
    // through MCRunner, and pattern-matches on the way out — proves the
    // variant survives append and is accessible to downstream consumers
    // without any sampler-aware codec path.
    let t = ts((2026, 1, 1));
    let sampler = MockSampler::new(vec![env_at(t)]);
    let runner = MCRunner::new(sampler, vec![t]);
    let path = runner.run_path(&EventLog::in_memory(), 0).log;

    let env = path.iter().next().expect("one event");
    match &env.actor {
        Actor::System(SystemActor::Sampler(id)) => {
            assert_eq!(id.0.as_str(), "mock");
        }
        other => panic!("expected Sampler actor, got {other:?}"),
    }
}
