//! Codec for `HouseholdEvent` ↔ `EventEnvelope`.
//!
//! Single-version pattern: `encode` serializes the live enum directly via
//! serde and stamps `schema_version: 2`; `decode` deserializes the live
//! enum for that version. Greenfield discipline (per the
//! `feedback_no_backcompat_in_greenfield` memory): no frozen V1 shadow
//! enum and no v1→v2 upcaster. There were no real v1 envelopes on disk
//! when v2 landed in Phase 3 — every fixture went through these
//! encode/decode functions, so the audit pass that added
//! `MemberDeceased.wealth_at_death` updated every construction site in
//! lockstep.
//!
//! **Discipline rule for the next bump:** if a future change can't keep
//! greenfield discipline (real v2 envelopes exist on disk that need
//! reading after v3 lands), revive the deferred-V1 pattern documented
//! in `docs/conventions/codec-and-schema-evolution.md` — snapshot v2
//! as a frozen struct in `codec/household_v2.rs`, add an `upcast_v2`,
//! and bump `encode()` to write `schema_version: 3`.
//!
//! Variant strings are namespaced (`"HouseholdEvent::Founded"`) so the
//! same envelope log can hold mixed-family events without collisions.

use crate::error::CodecError;
use crate::events::HouseholdEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

/// Schema version currently written by `encode`. Bumped 1 → 2 in Phase 3
/// when `MemberDeceased` grew the `wealth_at_death` field (per the
/// canonical Phase 3 plan §Task 4). Per greenfield discipline, no
/// frozen V1 struct or upcaster ships with this bump — all prior
/// construction sites were audited and updated in the same commit.
const SCHEMA_VERSION: u32 = 2;

// ---- Encode ---------------------------------------------------------------

/// Encode a `HouseholdEvent` into an `EventEnvelope`.
///
/// `id` / `occurred_at` / `recorded_at` / `actor` are caller-supplied so the
/// codec stays pure: it owns variant naming + payload serialization, never
/// identity assignment or wall-clock time. `builder.rs` wraps this with
/// test-ergonomic defaults.
///
/// Serialization is infallible — `HouseholdEvent` is composed entirely of
/// types whose `Serialize` impls cannot fail (no `Map<K, _>` with non-string
/// keys, no custom serializers that propagate errors).
pub fn encode(
    event: &HouseholdEvent,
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

/// The envelope `variant` string minted for `HouseholdEvent::MemberDeceased`.
/// Death-detection sites across the workspace compare against THIS constant
/// rather than a retyped literal — the decode/encode mint and every consumer
/// stay in lockstep by construction.
pub const MEMBER_DECEASED_VARIANT: &str = "HouseholdEvent::MemberDeceased";

fn variant_string(event: &HouseholdEvent) -> String {
    match event {
        HouseholdEvent::Founded { .. } => "HouseholdEvent::Founded".to_string(),
        HouseholdEvent::MemberAdded { .. } => "HouseholdEvent::MemberAdded".to_string(),
        HouseholdEvent::MarriageRecorded { .. } => "HouseholdEvent::MarriageRecorded".to_string(),
        HouseholdEvent::ChildBorn { .. } => "HouseholdEvent::ChildBorn".to_string(),
        HouseholdEvent::MemberDeceased { .. } => MEMBER_DECEASED_VARIANT.to_string(),
        HouseholdEvent::HeirsNamed { .. } => "HouseholdEvent::HeirsNamed".to_string(),
    }
}

// ---- Decode ---------------------------------------------------------------

/// Decode an `EventEnvelope` into a `HouseholdEvent`.
///
/// Returns `CodecError::UnknownVariant` for envelopes whose variant doesn't
/// belong to the household event family — the *projection* (not the codec)
/// is what tolerates foreign variants; here we want a sharp signal so unit
/// tests can't silently no-op on a typo'd variant string.
///
/// Returns `CodecError::UnsupportedSchemaVersion` for household envelopes
/// whose `schema_version` is anything other than `2`. Greenfield: no v1
/// upcast path (see module doc).
pub fn decode(env: &EventEnvelope) -> Result<HouseholdEvent, CodecError> {
    events::decode_payload(env, "HouseholdEvent::", SCHEMA_VERSION)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::household::HouseholdRole;
    use domain::id::{HouseholdId, MemberId};
    use domain::time::Date;
    use events::SystemActor;
    use std::collections::BTreeSet;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    fn ts() -> Timestamp {
        Timestamp::from_date(date())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn roundtrip(ev: &HouseholdEvent) {
        let env = encode(ev, EventId::new(), ts(), ts(), actor());
        assert_eq!(env.schema_version, SCHEMA_VERSION);
        let back = decode(&env).unwrap();
        assert_eq!(*ev, back);
    }

    #[test]
    fn founded_roundtrip() {
        roundtrip(&HouseholdEvent::Founded {
            id: HouseholdId::new(),
            founding_member: MemberId::new(),
        });
    }

    #[test]
    fn member_added_roundtrip() {
        roundtrip(&HouseholdEvent::MemberAdded {
            household: HouseholdId::new(),
            member: MemberId::new(),
            role: HouseholdRole::Partner,
        });
    }

    #[test]
    fn marriage_recorded_roundtrip() {
        roundtrip(&HouseholdEvent::MarriageRecorded {
            household: HouseholdId::new(),
            members: (MemberId::new(), MemberId::new()),
        });
    }

    #[test]
    fn child_born_roundtrip() {
        let mut parents = BTreeSet::new();
        parents.insert(MemberId::new());
        parents.insert(MemberId::new());
        roundtrip(&HouseholdEvent::ChildBorn {
            household: HouseholdId::new(),
            child: MemberId::new(),
            parents,
        });
    }

    #[test]
    fn member_deceased_roundtrip() {
        use domain::currency::{Currency, USD};
        roundtrip(&HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member: MemberId::new(),
            wealth_at_death: Currency::<USD>::new(rust_decimal::Decimal::new(98_765_432, 2)),
        });
    }

    #[test]
    fn variant_string_is_set_per_variant() {
        let env = encode(
            &HouseholdEvent::Founded {
                id: HouseholdId::new(),
                founding_member: MemberId::new(),
            },
            EventId::new(),
            ts(),
            ts(),
            actor(),
        );
        assert_eq!(env.variant, "HouseholdEvent::Founded");
    }

    #[test]
    fn decode_unknown_variant_is_error() {
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: ts(),
            recorded_at: ts(),
            actor: actor(),
            variant: "WhateverEvent::Made_Up".into(),
            schema_version: SCHEMA_VERSION,
            payload: vec![],
        };
        let err = decode(&env).unwrap_err();
        assert!(matches!(err, CodecError::UnknownVariant(_)));
    }

    #[test]
    fn decode_unsupported_schema_version_is_error() {
        // Build a valid V1 payload so the failure is on the version dispatch,
        // not on payload deserialization.
        let valid_env = encode(
            &HouseholdEvent::Founded {
                id: HouseholdId::new(),
                founding_member: MemberId::new(),
            },
            EventId::new(),
            ts(),
            ts(),
            actor(),
        );
        let env = EventEnvelope {
            schema_version: 99,
            ..valid_env
        };
        let err = decode(&env).unwrap_err();
        assert!(matches!(
            err,
            CodecError::UnsupportedSchemaVersion { version: 99, .. }
        ));
    }

    use proptest::{prop_assert_eq, proptest};

    proptest! {
        #[test]
        fn proptest_founded_roundtrip(
            y in 1900i32..2100,
            m in 1u32..=12,
            d in 1u32..=28,
        ) {
            let at = Date::from_ymd(y, m, d).unwrap();
            let ev = HouseholdEvent::Founded {
                id: HouseholdId::new(),
                founding_member: MemberId::new(),
            };
            let env = encode(&ev, EventId::new(), Timestamp::from_date(at), Timestamp::from_date(at), actor());
            let back = decode(&env).unwrap();
            prop_assert_eq!(ev, back);
        }
    }
}
