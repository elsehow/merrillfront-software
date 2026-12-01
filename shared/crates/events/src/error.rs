//! Error types for the `events` crate.

use thiserror::Error;

/// Errors from `EventLog` operations.
///
/// Note: there is no `Serde` variant. The only serialization path in this
/// crate is `serde_json::to_string(&EventEnvelope)` inside `EventLog::append`,
/// which is infallible (all envelope fields are owned data with no custom
/// `Serialize` impls). Read-path JSON failures are reported as
/// [`EventLogError::MalformedLine`] with line-number context, never as a
/// bare serde error — that context is load-bearing for log repair.
#[derive(Debug, Error)]
pub enum EventLogError {
    #[error("event log I/O error: {0}")]
    Io(#[from] std::io::Error),

    #[error("malformed event log at line {line_number}: {error}")]
    MalformedLine {
        line_number: usize,
        #[source]
        error: serde_json::Error,
    },
}

/// Error from decoding an [`crate::EventEnvelope`] payload back into a typed
/// event.
///
/// Shared by every codec (`cashflow`, `market`, `plan`, `portfolio`, `sim`):
/// the envelope's `variant` string is the dispatch key, and the opaque
/// `payload` bytes are decoded via `bincode` after the variant prefix and
/// schema version are checked. The shared mechanics live in this crate's
/// `encode_payload` / `decode_payload` helpers.
#[derive(Debug, Error)]
pub enum CodecError {
    /// The envelope's variant string isn't one this codec owns (wrong prefix).
    #[error("envelope variant {0:?} is not a known event variant")]
    UnknownVariant(String),

    /// The variant is recognized but its schema version isn't supported (e.g.
    /// an on-disk log written by newer code).
    #[error("envelope variant {variant:?} has unsupported schema version {version}")]
    UnsupportedSchemaVersion { variant: String, version: u32 },

    /// Bincode deserialization of the payload bytes failed.
    #[error("payload deserialization failed: {0}")]
    Decode(#[from] bincode::Error),
}
