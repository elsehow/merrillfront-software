//! `Sex` — household-member sex.
//!
//! v1.0 enumeration is `Male | Female`, matching the columns in
//! `data/statcan_life_table_2026.csv`. Used by Phase 3's
//! `MortalitySampler` to pick the right q_x column per member.
//!
//! Extending the enum later (e.g., `Unspecified` for users who don't
//! want to declare, or jurisdiction-specific variants) is additive and
//! doesn't break event-payload codecs since we serde by variant name.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Sex {
    Male,
    Female,
}
