//! Stable identifier of a household member.

use serde::{Deserialize, Serialize};
use uuid::Uuid;

/// A household member: a UUID, written in JSON as its usual text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct MemberId(Uuid);

impl MemberId {
    pub fn from_u128(id: u128) -> Self {
        Self(Uuid::from_u128(id))
    }
}
