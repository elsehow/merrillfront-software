//! Household primitives: [`HouseholdRole`], [`RelationshipKind`], [`MemberExitReason`].
//!
//! Domain-level enums driving the household projection in `crates/plan/`.
//! See the canonical doc § Household model for rationale.

use serde::{Deserialize, Serialize};

/// A member's role within the household.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HouseholdRole {
    /// The primary user.
    #[serde(rename = "Self")]
    Self_,
    /// Spouse or common-law partner.
    Partner,
    Child,
    /// E.g. an elderly parent in the household.
    Dependent,
    Other,
}

/// Kind of relationship between two members.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RelationshipKind {
    SpouseOf,
    ParentOf,
    GuardianOf,
    Other(String),
}

/// Reason a member exited the household.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MemberExitReason {
    Death,
    Divorce,
    EmancipatedChild,
    Estrangement,
    Other,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn household_role_serde_roundtrip() {
        for role in &[
            HouseholdRole::Self_,
            HouseholdRole::Partner,
            HouseholdRole::Child,
            HouseholdRole::Dependent,
            HouseholdRole::Other,
        ] {
            let json = serde_json::to_string(role).unwrap();
            let back: HouseholdRole = serde_json::from_str(&json).unwrap();
            assert_eq!(*role, back);
        }
    }

    #[test]
    fn household_role_self_serializes_as_self_keyword() {
        // Renamed via #[serde(rename = "Self")] so JSON uses the natural name,
        // avoiding the `Self_` suffix that exists only to dodge the Rust keyword.
        let json = serde_json::to_string(&HouseholdRole::Self_).unwrap();
        assert_eq!(json, "\"Self\"");
    }

    #[test]
    fn relationship_kind_serde_roundtrip() {
        for kind in &[
            RelationshipKind::SpouseOf,
            RelationshipKind::ParentOf,
            RelationshipKind::GuardianOf,
            RelationshipKind::Other("custodian".to_string()),
        ] {
            let json = serde_json::to_string(kind).unwrap();
            let back: RelationshipKind = serde_json::from_str(&json).unwrap();
            assert_eq!(*kind, back);
        }
    }

    #[test]
    fn member_exit_reason_serde_roundtrip() {
        for reason in &[
            MemberExitReason::Death,
            MemberExitReason::Divorce,
            MemberExitReason::EmancipatedChild,
            MemberExitReason::Estrangement,
            MemberExitReason::Other,
        ] {
            let json = serde_json::to_string(reason).unwrap();
            let back: MemberExitReason = serde_json::from_str(&json).unwrap();
            assert_eq!(*reason, back);
        }
    }
}
