//! Codec for `PortfolioEvent` ↔ `EventEnvelope`.
//!
//! Single-version pattern; greenfield discipline. See module doc in
//! `codec/mod.rs`.

use crate::error::CodecError;
use crate::events::PortfolioEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

const SCHEMA_VERSION: u32 = 1;

pub fn encode(
    event: &PortfolioEvent,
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

fn variant_string(event: &PortfolioEvent) -> String {
    match event {
        PortfolioEvent::BalanceObserved { .. } => "PortfolioEvent::BalanceObserved".to_string(),
    }
}

pub fn decode(env: &EventEnvelope) -> Result<PortfolioEvent, CodecError> {
    events::decode_payload(env, "PortfolioEvent::", SCHEMA_VERSION)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::PortfolioEvent;
    use domain::currency::{Currency, USD};
    use domain::time::Date;
    use events::SystemActor;
    use rust_decimal::Decimal;

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2040, 10, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::Other("net-worth-snapshot".into()))
    }

    fn sample() -> PortfolioEvent {
        PortfolioEvent::BalanceObserved {
            total: Currency::<USD>::new(Decimal::new(98_765_432, 2)),
        }
    }

    #[test]
    fn balance_observed_codec_roundtrip() {
        let ev = sample();
        let env = encode(&ev, EventId::new(), ts(), ts(), actor());
        let back = decode(&env).expect("decode succeeds");
        assert_eq!(ev, back);
    }

    #[test]
    fn variant_string_is_namespaced() {
        let env = encode(&sample(), EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "PortfolioEvent::BalanceObserved");
        assert_eq!(env.schema_version, 1);
    }

    #[test]
    fn decode_unknown_variant_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "AccountEvent::Opened".into(),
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
            variant: "PortfolioEvent::BalanceObserved".into(),
            schema_version: 999,
            payload: vec![],
        };
        assert!(matches!(
            decode(&env).unwrap_err(),
            CodecError::UnsupportedSchemaVersion { .. }
        ));
    }
}
