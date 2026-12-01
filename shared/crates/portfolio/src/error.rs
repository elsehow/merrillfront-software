//! Error types for the portfolio crate.

use thiserror::Error;

#[derive(Debug, Error)]
pub enum PortfolioError {
    #[error("codec error: {0}")]
    Codec(#[from] CodecError),

    #[error("projection error: {0}")]
    Projection(#[from] ProjectionError),
}

/// The codec error is shared across all event families; re-exported here so
/// `crate::error::CodecError` (and the `#[from]` conversions above) stay stable.
pub use events::CodecError;

#[derive(Debug, Error)]
pub enum ProjectionError {
    #[error("missing prerequisite: {0}")]
    MissingPrerequisite(String),
    #[error("codec error during projection: {0}")]
    Codec(#[from] CodecError),
}
