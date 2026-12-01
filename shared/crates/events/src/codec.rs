//! Shared codec mechanics for `EventEnvelope` payloads.
//!
//! Every event family (`CashflowEvent`, `MarketEvent`, `AccountEvent`,
//! `TradeEvent`, `HouseholdEvent`, `PersonEvent`, `Action`) lives on disk as
//! an opaque [`EventEnvelope`]: a namespaced `variant` string, a
//! `schema_version`, and bincode-serialized `payload` bytes. The serialize /
//! prefix-check / version-check / deserialize dance is identical for all of
//! them, so it lives here once.
//!
//! A per-family codec is then just: a `variant_string` match (the one piece
//! that genuinely enumerates variants) plus one-line `encode` / `decode`
//! wrappers over [`encode_payload`] / [`decode_payload`].

use crate::{Actor, CodecError, EventEnvelope};
use domain::id::EventId;
use domain::time::Timestamp;
use serde::Serialize;
use serde::de::DeserializeOwned;

/// Assemble an [`EventEnvelope`] from a typed event.
///
/// `variant` is the codec's dispatch string (e.g. `"AccountEvent::Opened"`,
/// produced by the family's `variant_string`); `schema_version` is the
/// family's current version. The payload is bincode-serialized — infallible
/// for our payload types (owned data, no custom failing `Serialize`), so a
/// failure here is a bug, not a recoverable error.
pub fn encode_payload<T: Serialize>(
    event: &T,
    variant: String,
    schema_version: u32,
    id: EventId,
    occurred_at: Timestamp,
    recorded_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    let payload = bincode::serialize(event).expect("event payload serialization is infallible");
    EventEnvelope {
        id,
        occurred_at,
        recorded_at,
        actor,
        variant,
        schema_version,
        payload,
    }
}

/// Decode an [`EventEnvelope`] payload back into a typed event.
///
/// Rejects envelopes whose `variant` doesn't start with `variant_prefix`
/// (e.g. `"AccountEvent::"`) as [`CodecError::UnknownVariant`], and envelopes
/// whose `schema_version` differs from `schema_version` as
/// [`CodecError::UnsupportedSchemaVersion`]. This helper decodes one specified
/// payload version; a family with persisted versions dispatches before calling
/// it (see `docs/conventions/codec-and-schema-evolution.md`).
pub fn decode_payload<T: DeserializeOwned>(
    env: &EventEnvelope,
    variant_prefix: &str,
    schema_version: u32,
) -> Result<T, CodecError> {
    if !env.variant.starts_with(variant_prefix) {
        return Err(CodecError::UnknownVariant(env.variant.clone()));
    }
    if env.schema_version != schema_version {
        return Err(CodecError::UnsupportedSchemaVersion {
            variant: env.variant.clone(),
            version: env.schema_version,
        });
    }
    bincode::deserialize(&env.payload).map_err(CodecError::from)
}
