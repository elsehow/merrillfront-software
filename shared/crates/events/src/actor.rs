//! `Actor` — who/what produced an event.
//!
//! Three kinds:
//! - [`Actor::Human`] — a household member acted (carries [`MemberId`]).
//! - [`Actor::System`] — Cog itself acted (initial ingest, scheduled job, recommendation, MC sampler).
//! - [`Actor::Importer`] — an external data importer attributed the event.

use domain::id::MemberId;
use serde::{Deserialize, Serialize};
use smol_str::SmolStr;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Actor {
    Human(MemberId),
    System(SystemActor),
    Importer(ImporterId),
}

/// What kind of system-originated event this is.
///
/// `Recommendation` will eventually carry a `StrategyId`; for Phase 0 it's a
/// free-form `String` (refined later without an on-disk break — see schema
/// evolution rules in `crates/events/README.md`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SystemActor {
    InitialPlanIngest,
    ScheduledJob(String),
    Recommendation(String),
    /// Emitted by an MC sampler. Carries the sampler's stable identifier
    /// (e.g., "mock", "tpaw", "joint-mc") so consumers can tell which sampler
    /// produced a path. Lands in `crates/sim/` in Phase 1a.
    Sampler(SamplerId),
    /// Emitted by a strategy via `materialize`. Carries the strategy's stable
    /// identifier (e.g., "mock", "tpaw", "static") so consumers can tell
    /// which strategy emitted each materialized Action.
    Strategy(StrategyId),
    Other(String),
}

/// Stable identifier for an importer (e.g., "ibkr-flex-statement", "csv-manual").
///
/// Refined to a stricter newtype (registry-backed) in a later phase.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ImporterId(pub String);

/// Stable identifier for a sampler (e.g., "mock", "tpaw", "joint-mc").
///
/// `SmolStr` because sampler IDs are short and read often. Refined to a
/// stricter newtype (registry-backed) in a later phase, same trajectory as
/// [`ImporterId`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SamplerId(pub SmolStr);

/// Stable identifier for a strategy (e.g., "mock", "tpaw", "static",
/// "guyton-klinger"). Peer of [`SamplerId`].
///
/// `SmolStr` because strategy IDs are short and read often. Refined to a
/// stricter newtype (registry-backed) in a later phase, same trajectory as
/// [`ImporterId`] and [`SamplerId`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StrategyId(pub SmolStr);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn actor_human_serde_roundtrip() {
        let a = Actor::Human(MemberId::new());
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn actor_system_initial_plan_ingest_serde_roundtrip() {
        let a = Actor::System(SystemActor::InitialPlanIngest);
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn actor_system_scheduled_job_serde_roundtrip() {
        let a = Actor::System(SystemActor::ScheduledJob("nightly-valuation".into()));
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn actor_system_recommendation_serde_roundtrip() {
        let a = Actor::System(SystemActor::Recommendation("tlh-2026-q1".into()));
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn actor_system_sampler_serde_roundtrip() {
        let a = Actor::System(SystemActor::Sampler(SamplerId("tpaw".into())));
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn actor_system_strategy_serde_roundtrip() {
        let a = Actor::System(SystemActor::Strategy(StrategyId("tpaw".into())));
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn strategy_id_distinct_values_not_equal() {
        assert_ne!(StrategyId("mock".into()), StrategyId("tpaw".into()));
    }

    #[test]
    fn actor_system_other_serde_roundtrip() {
        let a = Actor::System(SystemActor::Other("backfill-tool".into()));
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn actor_importer_serde_roundtrip() {
        let a = Actor::Importer(ImporterId("ibkr-flex-statement".into()));
        let json = serde_json::to_string(&a).unwrap();
        let back: Actor = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn importer_id_distinct_values_not_equal() {
        assert_ne!(ImporterId("a".into()), ImporterId("b".into()),);
    }

    #[test]
    fn sampler_id_distinct_values_not_equal() {
        assert_ne!(SamplerId("mock".into()), SamplerId("tpaw".into()));
    }
}
