//! Codec for `TradeEvent` ↔ `EventEnvelope`.
//!
//! Single-version pattern; greenfield discipline. See module doc in
//! `codec/mod.rs`.

use crate::error::CodecError;
use crate::events::TradeEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

const SCHEMA_VERSION: u32 = 1;

pub fn encode(
    event: &TradeEvent,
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

fn variant_string(event: &TradeEvent) -> String {
    match event {
        TradeEvent::Buy { .. } => "TradeEvent::Buy".to_string(),
        TradeEvent::Sell { .. } => "TradeEvent::Sell".to_string(),
        TradeEvent::OpeningLotBasis { .. } => "TradeEvent::OpeningLotBasis".to_string(),
        TradeEvent::OpeningLotAcquisition { .. } => "TradeEvent::OpeningLotAcquisition".to_string(),
        TradeEvent::OpeningLotSource { .. } => "TradeEvent::OpeningLotSource".to_string(),
        TradeEvent::OpeningLot { .. } => "TradeEvent::OpeningLot".to_string(),
        TradeEvent::InheritedLot { .. } => "TradeEvent::InheritedLot".to_string(),
        TradeEvent::OwnedLossMatched { .. } => "TradeEvent::OwnedLossMatched".to_string(),
        TradeEvent::LossMatched { .. } => "TradeEvent::LossMatched".to_string(),
    }
}

pub fn decode(env: &EventEnvelope) -> Result<TradeEvent, CodecError> {
    events::decode_payload(env, "TradeEvent::", SCHEMA_VERSION)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::TradeEvent;
    use domain::id::{AccountId, LotId};
    use domain::quantity::Quantity;
    use domain::symbol::Symbol;
    use domain::time::Date;
    use events::SystemActor;
    use rust_decimal::Decimal;

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn sample_buy() -> TradeEvent {
        TradeEvent::Buy {
            account: AccountId::new(),
            symbol: Symbol::new("VTI"),
            lot_id: LotId::new(),
            quantity: Quantity::new(Decimal::new(100, 0)),
            unit_cost: domain::currency::Currency::new(Decimal::new(25000, 2)),
            ca_cost: domain::currency::Currency::new(Decimal::new(3_424_658, 2)),
        }
    }

    #[test]
    fn buy_codec_roundtrip() {
        let ev = sample_buy();
        let env = encode(&ev, EventId::new(), ts(), ts(), actor());
        let back = decode(&env).expect("decode succeeds");
        assert_eq!(ev, back);
    }

    #[test]
    fn variant_string_is_namespaced() {
        let env = encode(&sample_buy(), EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "TradeEvent::Buy");
        assert_eq!(env.schema_version, 1);
    }

    #[test]
    fn decode_unknown_variant_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "HouseholdEvent::Founded".into(),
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
            variant: "TradeEvent::Buy".into(),
            schema_version: 999,
            payload: vec![],
        };
        assert!(matches!(
            decode(&env).unwrap_err(),
            CodecError::UnsupportedSchemaVersion { .. }
        ));
    }
}
