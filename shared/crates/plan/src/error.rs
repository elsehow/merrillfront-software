//! Error types for codecs and projections.
//!
//! Skeleton — populated in T3.3 / T3.4.

use thiserror::Error;

/// The codec error is shared across all event families; re-exported here so
/// `plan::CodecError` / `crate::error::CodecError` stay stable.
pub use events::CodecError;

/// Errors raised by the household / person projections during replay.
#[derive(Debug, Error)]
pub enum PlanProjectionError {
    /// Decoding the envelope payload failed.
    #[error(transparent)]
    Codec(#[from] CodecError),

    /// A structural prerequisite for an event is missing (e.g. a
    /// `MemberAdded` event whose household has never seen `Founded`).
    #[error("missing prerequisite: {0}")]
    MissingPrerequisite(String),

    /// A household-level event referenced a member that the projection has
    /// no record of.
    #[error("unknown member: {0}")]
    UnknownMember(domain::id::MemberId),

    /// `HeirsNamed` named a member their own heir.
    #[error("a member cannot be their own heir: {0}")]
    OwnHeir(domain::id::MemberId),
}
