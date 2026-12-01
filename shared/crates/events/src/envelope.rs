//! `EventEnvelope` — the opaque on-disk shape, and `Event<P>` — the typed in-memory wrapper.
//!
//! The envelope is what gets written to the JSON-lines log. Its payload is an
//! opaque `Vec<u8>`; concrete crates (`portfolio/`, `plan/`, …) own typed
//! codecs that decode it into a domain-specific enum. See the canonical doc
//! § Event sourcing for rationale.

use crate::actor::Actor;
use domain::id::EventId;
use domain::time::Timestamp;
use serde::{Deserialize, Serialize};

/// The bytes-on-disk shape of an event. Payload is opaque; codecs in
/// consuming crates dispatch on `(variant, schema_version)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EventEnvelope {
    pub id: EventId,
    /// When the underlying real-world event happened.
    pub occurred_at: Timestamp,
    /// When the system logged it.
    pub recorded_at: Timestamp,
    pub actor: Actor,
    /// Codec dispatch key — e.g. `"AccountEvent::Opened"`.
    pub variant: String,
    /// Per-variant schema version, monotonically increasing on field changes.
    pub schema_version: u32,
    /// Serialized payload bytes. Encoding is the codec's responsibility; the
    /// envelope is encoding-agnostic.
    pub payload: Vec<u8>,
}

/// Typed in-memory view of an event after the codec has decoded the payload.
///
/// `EventEnvelope -> Event<P>` is the codec boundary. Crates that own a
/// payload kind expose `decode(env) -> Result<Event<P>, _>` (concrete codecs
/// live in consuming crates — see `plan/codec/household.rs` for the worked
/// example once it lands).
#[derive(Debug, Clone)]
pub struct Event<P> {
    pub id: EventId,
    pub occurred_at: Timestamp,
    pub recorded_at: Timestamp,
    pub actor: Actor,
    pub payload: P,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::actor::SystemActor;
    use domain::id::MemberId;
    use domain::time::{Date, Timestamp};

    fn sample_envelope() -> EventEnvelope {
        let t = Timestamp::from_date(Date::from_ymd(2026, 5, 10).unwrap());
        EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: Actor::System(SystemActor::InitialPlanIngest),
            variant: "HouseholdEvent::PersonAdded".to_string(),
            schema_version: 1,
            payload: vec![0, 1, 2, 3],
        }
    }

    #[test]
    fn envelope_serde_roundtrip() {
        let env = sample_envelope();
        let json = serde_json::to_string(&env).unwrap();
        let back: EventEnvelope = serde_json::from_str(&json).unwrap();
        assert_eq!(env, back);
    }

    #[test]
    fn envelope_with_human_actor_roundtrip() {
        let t = Timestamp::now();
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: Actor::Human(MemberId::new()),
            variant: "AccountEvent::Opened".to_string(),
            schema_version: 2,
            payload: vec![],
        };
        let json = serde_json::to_string(&env).unwrap();
        let back: EventEnvelope = serde_json::from_str(&json).unwrap();
        assert_eq!(env, back);
    }

    #[test]
    fn event_typed_wrapper_construct_and_access() {
        let t = Timestamp::now();
        let id = EventId::new();
        let ev: Event<u64> = Event {
            id,
            occurred_at: t,
            recorded_at: t,
            actor: Actor::System(SystemActor::InitialPlanIngest),
            payload: 42u64,
        };
        assert_eq!(ev.id, id);
        assert_eq!(ev.occurred_at, t);
        assert_eq!(ev.recorded_at, t);
        assert_eq!(ev.payload, 42);
    }

    #[test]
    fn event_typed_wrapper_holds_struct_payload() {
        #[derive(Debug, Clone, PartialEq, Eq)]
        struct Opened {
            owner: MemberId,
        }
        let t = Timestamp::now();
        let payload = Opened {
            owner: MemberId::new(),
        };
        let ev = Event {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: Actor::Human(payload.owner),
            payload: payload.clone(),
        };
        assert_eq!(ev.payload, payload);
    }

    #[test]
    fn envelope_carries_bi_temporal_distinction() {
        let occurred = Timestamp::from_date(Date::from_ymd(2026, 3, 1).unwrap());
        let recorded = Timestamp::from_date(Date::from_ymd(2026, 4, 12).unwrap());
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: occurred,
            recorded_at: recorded,
            actor: Actor::System(SystemActor::InitialPlanIngest),
            variant: "LifeEvent::RaiseTaken".to_string(),
            schema_version: 1,
            payload: vec![1],
        };
        assert_ne!(env.occurred_at, env.recorded_at);
        assert!(env.occurred_at < env.recorded_at);
    }
}
