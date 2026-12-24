//! US filing statuses.

use serde::{Deserialize, Serialize};

/// IRS filing-status enum. Matches IRC § 1(a)–(d) plus § 2(a)/(b).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FilingStatus {
    MarriedJoint,
    MarriedSeparate,
    Single,
    HeadOfHousehold,
    /// Qualifying Surviving Spouse (IRC § 2(a)).
    QualifyingSurvivingSpouse,
}
