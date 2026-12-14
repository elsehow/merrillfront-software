//! Codec for `PersonEvent` ↔ `EventEnvelope`.
//!
//! Single-version pattern: `encode` serializes the live enum directly via
//! serde and stamps `schema_version: 2`; `decode` deserializes the live
//! enum for that version. Greenfield discipline (per the
//! `feedback_no_backcompat_in_greenfield` memory): no frozen V1 shadow
//! enum and no v1→v2 upcaster. There were no real v1 envelopes on disk
//! when v2 landed in Phase 3 task 4.5 — every fixture went through
//! these encode/decode functions, so the audit pass that added
//! `Birthed.sex` updated every construction site in lockstep.
//!
//! **Discipline rule for the next bump:** if a future change can't keep
//! greenfield discipline (real v2 envelopes exist on disk that need
//! reading after v3 lands), revive the deferred-V1 pattern documented
//! in `docs/conventions/codec-and-schema-evolution.md` — snapshot v2 as
//! a frozen struct in `codec/person_v2.rs`, add an `upcast_v2`, and
//! bump `encode()` to write `schema_version: 3`.

use crate::error::CodecError;
use crate::events::PersonEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

/// Schema version currently written by `encode`. Bumped 1 → 2 in Phase 3
/// task 4.5 when `PersonEvent::Birthed` grew a mandatory `sex: Sex` field.
/// Per greenfield discipline, no frozen V1 struct or upcaster ships with
/// this bump — all prior construction sites were audited and updated.
const SCHEMA_VERSION: u32 = 2;

// ---- Encode ---------------------------------------------------------------

/// Encode a `PersonEvent` into an `EventEnvelope`.
///
/// Serialization is infallible — `PersonEvent` is composed entirely of types
/// whose `Serialize` impls cannot fail.
pub fn encode(
    event: &PersonEvent,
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

fn variant_string(event: &PersonEvent) -> String {
    match event {
        PersonEvent::Birthed { .. } => "PersonEvent::Birthed".to_string(),
        PersonEvent::TaxJurisdictionAssigned { .. } => {
            "PersonEvent::TaxJurisdictionAssigned".to_string()
        }
        PersonEvent::DeathTaxFactsDeclared { .. } => {
            "PersonEvent::DeathTaxFactsDeclared".to_string()
        }
    }
}

// ---- Decode ---------------------------------------------------------------

/// Decode an `EventEnvelope` into a `PersonEvent`.
///
/// Returns `CodecError::UnknownVariant` for envelopes outside the person
/// family, and `CodecError::UnsupportedSchemaVersion` for person envelopes
/// whose `schema_version` is anything other than `2`. Greenfield: no v1
/// upcast path (see module doc).
pub fn decode(env: &EventEnvelope) -> Result<PersonEvent, CodecError> {
    events::decode_payload(env, "PersonEvent::", SCHEMA_VERSION)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::country::CountryCode;
    use domain::id::MemberId;
    use domain::jurisdiction::Jurisdiction;
    use domain::sex::Sex;
    use domain::time::Date;
    use events::SystemActor;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    fn ts() -> Timestamp {
        Timestamp::from_date(date())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn roundtrip(ev: &PersonEvent) {
        let env = encode(ev, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.schema_version, SCHEMA_VERSION);
        let back = decode(&env).unwrap();
        assert_eq!(*ev, back);
    }

    #[test]
    fn birthed_roundtrip() {
        roundtrip(&PersonEvent::Birthed {
            id: MemberId::new(),
            dob: date(),
            citizenship: vec![CountryCode::US, CountryCode::CA],
            sex: Sex::Male,
        });
    }

    #[test]
    fn tax_jurisdiction_assigned_roundtrip() {
        roundtrip(&PersonEvent::TaxJurisdictionAssigned {
            person: MemberId::new(),
            juris: Jurisdiction::CaFederal,
        });
    }

    #[test]
    fn variant_string_is_set() {
        let env = encode(
            &PersonEvent::Birthed {
                id: MemberId::new(),
                dob: date(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            ts(),
            ts(),
            actor(),
        );
        assert_eq!(env.variant, "PersonEvent::Birthed");
    }

    #[test]
    fn decode_unknown_variant_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "OtherEvent::Whatever".into(),
            schema_version: SCHEMA_VERSION,
            payload: vec![],
        };
        let err = decode(&env).unwrap_err();
        assert!(matches!(err, CodecError::UnknownVariant(_)));
    }

    use proptest::{prop_assert_eq, proptest};

    proptest! {
        #[test]
        fn proptest_tax_jurisdiction_roundtrip(
            y in 1900i32..2100,
            m in 1u32..=12,
            d in 1u32..=28,
        ) {
            let at = Date::from_ymd(y, m, d).unwrap();
            let ev = PersonEvent::TaxJurisdictionAssigned {
                person: MemberId::new(),
                juris: Jurisdiction::UsFederal,
            };
            let env = encode(&ev, EventId::new(), Timestamp::from_date(at), Timestamp::from_date(at), actor());
            let back = decode(&env).unwrap();
            prop_assert_eq!(ev, back);
        }
    }
}
