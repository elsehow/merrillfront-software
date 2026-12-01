//! Codec for `MarketEvent` ↔ `EventEnvelope`.
//!
//! **Deferred-V1 pattern** (see `docs/conventions/codec-and-schema-evolution.md`):
//! the on-disk shape *is* the live enum. `encode` serializes the enum
//! directly and stamps `schema_version: 1`; `decode` deserializes the live
//! enum for that version. Future structural changes snapshot the current
//! shape as a frozen `MarketEventV1` and bump to schema_version 2 with an
//! upcaster — see the convention doc.
//!
//! Variant strings are namespaced (`"MarketEvent::ReturnsObserved"`) so the
//! same envelope log can hold mixed-family events without collisions.

use crate::CodecError;
use crate::events::MarketEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

/// Schema version currently written by `encode`. Bump only when the on-disk
/// shape of `MarketEvent` materially changes.
const SCHEMA_VERSION: u32 = 1;

pub fn encode(
    event: &MarketEvent,
    id: EventId,
    occurred_at: Timestamp,
    recorded_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    events::encode_payload(
        event,
        variant_string(event),
        SCHEMA_VERSION,
        id,
        occurred_at,
        recorded_at,
        actor,
    )
}

fn variant_string(event: &MarketEvent) -> String {
    match event {
        MarketEvent::ReturnsObserved { .. } => "MarketEvent::ReturnsObserved".to_string(),
    }
}

pub fn decode(env: &EventEnvelope) -> Result<MarketEvent, CodecError> {
    events::decode_payload(env, "MarketEvent::", SCHEMA_VERSION)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::rate::ReturnRate;
    use domain::symbol::Symbol;
    use events::{SamplerId, SystemActor};
    use rust_decimal::Decimal;

    fn ts() -> Timestamp {
        Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    #[test]
    fn returns_observed_roundtrip() {
        let ev = MarketEvent::ReturnsObserved {
            symbol: Symbol::new("SYNTH_STOCKS"),
            return_: ReturnRate::new(Decimal::new(73, 4)),
        };
        let env = encode(&ev, EventId::new(), ts(), ts(), actor());
        let back = decode(&env).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn variant_string_is_namespaced() {
        let ev = MarketEvent::ReturnsObserved {
            symbol: Symbol::new("SYNTH_STOCKS"),
            return_: ReturnRate::zero(),
        };
        let env = encode(&ev, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "MarketEvent::ReturnsObserved");
    }

    #[test]
    fn decode_unknown_variant_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "OtherEvent::Whatever".into(),
            schema_version: 1,
            payload: vec![],
        };
        assert!(matches!(
            decode(&env).unwrap_err(),
            CodecError::UnknownVariant(_)
        ));
    }

    #[test]
    fn decode_unsupported_schema_version_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "MarketEvent::ReturnsObserved".into(),
            schema_version: 999,
            payload: vec![],
        };
        assert!(matches!(
            decode(&env).unwrap_err(),
            CodecError::UnsupportedSchemaVersion { .. }
        ));
    }
}
