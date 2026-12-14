//! Codec for `AccountEvent` ↔ `EventEnvelope`.
//!
//! Single-version pattern; greenfield discipline. See module doc in
//! `codec/mod.rs`.

use crate::error::CodecError;
use crate::events::AccountEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

const SCHEMA_VERSION: u32 = 1;

pub fn encode(
    event: &AccountEvent,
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

fn variant_string(event: &AccountEvent) -> String {
    match event {
        AccountEvent::Opened { .. } => "AccountEvent::Opened".to_string(),
        AccountEvent::Closed { .. } => "AccountEvent::Closed".to_string(),
        AccountEvent::Contributed { .. } => "AccountEvent::Contributed".to_string(),
        AccountEvent::Withdrew { .. } => "AccountEvent::Withdrew".to_string(),
        AccountEvent::Transferred { .. } => "AccountEvent::Transferred".to_string(),
        AccountEvent::Retitled { .. } => "AccountEvent::Retitled".to_string(),
        AccountEvent::OpeningCash { .. } => "AccountEvent::OpeningCash".to_string(),
    }
}

pub fn decode(env: &EventEnvelope) -> Result<AccountEvent, CodecError> {
    events::decode_payload(env, "AccountEvent::", SCHEMA_VERSION)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::AccountEvent;
    use domain::account_type::AccountType;
    use domain::id::{AccountId, MemberId};
    use domain::tax_attribution::TaxAttribution;
    use domain::time::Date;
    use events::SystemActor;
    use std::collections::BTreeSet;

    fn ts() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn sample_opened() -> AccountEvent {
        AccountEvent::Opened {
            id: AccountId::new(),
            legal_owners: BTreeSet::from([MemberId::new()]),
            tax_attribution: TaxAttribution::SoleOwner(MemberId::new()),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
            currency: domain::currency::CurrencyFacet::Usd,
        }
    }

    #[test]
    fn opened_codec_roundtrip() {
        let ev = sample_opened();
        let env = encode(&ev, EventId::new(), ts(), ts(), actor());
        let back = decode(&env).expect("decode succeeds");
        assert_eq!(ev, back);
    }

    #[test]
    fn retitled_codec_roundtrip() {
        let bob = MemberId::new();
        let ev = AccountEvent::Retitled {
            account: AccountId::new(),
            to_owners: BTreeSet::from([bob]),
            to_attribution: TaxAttribution::SoleOwner(bob),
        };
        let env = encode(&ev, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "AccountEvent::Retitled");
        let back = decode(&env).expect("decode succeeds");
        assert_eq!(ev, back);
    }

    #[test]
    fn variant_string_is_namespaced() {
        let env = encode(&sample_opened(), EventId::new(), ts(), ts(), actor());
        assert_eq!(env.variant, "AccountEvent::Opened");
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
            variant: "AccountEvent::Opened".into(),
            schema_version: 999,
            payload: vec![],
        };
        assert!(matches!(
            decode(&env).unwrap_err(),
            CodecError::UnsupportedSchemaVersion { .. }
        ));
    }
}
