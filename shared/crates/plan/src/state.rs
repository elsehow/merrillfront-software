//! State types (Person, Household, MemberInHousehold, Relationship).
//!
//! These are the *projection outputs* — what you get back after replaying
//! the event log through `HouseholdProjection` / `PersonProjection`. The
//! canonical doc § Household model spells out why state lives here as plain
//! data, not in the event types.
//!
//! Phase 0 scope is deliberately a subset of the canonical doc's fuller
//! `Household` (no preferences, dissolved_at, etc.). Those land in later
//! phases as the consumers (sim/, strategy/, tax/) demand them — additive,
//! never breaking.

use domain::country::CountryCode;
use domain::household::{HouseholdRole, MemberExitReason, RelationshipKind};
use domain::id::{HouseholdId, MemberId};
use domain::jurisdiction::Jurisdiction;
use domain::sex::Sex;
use domain::time::Date;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Per-person projection state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Person {
    pub(crate) id: MemberId,
    pub dob: Date,
    pub citizenship: Vec<CountryCode>,
    /// Person's sex. Populated by `PersonProjection` from
    /// `PersonEvent::Birthed.sex`. Selects the
    /// mortality table column.
    pub(crate) sex: Sex,
    pub tax_jurisdictions: Vec<Jurisdiction>,
    pub died_at: Option<Date>,
    /// Resident in Canada, as last declared (`DeathTaxFactsDeclared`); true
    /// until a declaration says otherwise.
    pub(crate) resident_in_canada: bool,
    /// Their legal representative elects under ITA s. 70(6.2) that s. 70(6)
    /// not apply at their death, as last declared; false until declared.
    pub(crate) elects_out_of_rollover: bool,
}

/// Household projection state.
///
/// **Note:** `HouseholdProjection::State` is `Option<Household>` — None until
/// the `Founded` event is applied. This lets us avoid magic default dates
/// while keeping the rest of `Household` plain data. See `projection.rs` for
/// the wiring.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Household {
    pub id: HouseholdId,
    pub members: HashMap<MemberId, MemberInHousehold>,
    pub relationships: Vec<Relationship>,
    pub founded_at: Date,
    /// Each member's heirs (`HeirsNamed`): who inherits their share of an
    /// account held alone or in common (a joint account passes to its
    /// surviving joint owners) when no spouse survives them. For a member not
    /// here, the living children inherit equally.
    pub(crate) heirs: BTreeMap<MemberId, domain::contribution_share::ContributionShares>,
}

/// A member's standing within a specific household.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemberInHousehold {
    pub member: MemberId,
    pub role: HouseholdRole,
    pub joined_at: Date,
    pub exited_at: Option<Date>,
    pub exit_reason: Option<MemberExitReason>,
}

/// A typed relationship between two-or-more household members.
///
/// `members` is a `BTreeSet` so that {a, b} == {b, a} — symmetric
/// relationships (marriage) and unordered-set relationships (parent-child
/// from both parents) don't depend on insertion order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Relationship {
    pub kind: RelationshipKind,
    pub members: BTreeSet<MemberId>,
    pub started_at: Date,
    pub ended_at: Option<Date>,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    #[test]
    fn relationship_member_set_is_symmetric() {
        let a = MemberId::new();
        let b = MemberId::new();
        let mut s1 = BTreeSet::new();
        s1.insert(a);
        s1.insert(b);
        let mut s2 = BTreeSet::new();
        s2.insert(b);
        s2.insert(a);
        let r1 = Relationship {
            kind: RelationshipKind::SpouseOf,
            members: s1,
            started_at: date(),
            ended_at: None,
        };
        let r2 = Relationship {
            kind: RelationshipKind::SpouseOf,
            members: s2,
            started_at: date(),
            ended_at: None,
        };
        assert_eq!(r1, r2);
    }
}
