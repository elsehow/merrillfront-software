//! Event variants for the household + person event families.
//!
//! `HouseholdEvent` records membership and structural relationships (Founded,
//! MemberAdded, MarriageRecorded, ChildBorn, MemberDeceased — Phase 0 subset —
//! and HeirsNamed).
//! `PersonEvent` records per-person facts (Birthed,
//! TaxJurisdictionAssigned — Phase 0 subset — and DeathTaxFactsDeclared).
//!
//! **No payload `at` fields.** The calendar day an event happened on is
//! recovered from `envelope.occurred_at.date()` — single source of truth, no
//! drift risk between payload and envelope. Day-granular *domain* fields
//! (e.g., `dob` for a person's birthday) remain on payloads where they
//! carry information distinct from "when this fact got logged."
//! See [`docs/conventions/time-types.md`](../../../docs/conventions/time-types.md).
//!
//! Variants deferred past Phase 0 (per canonical doc):
//! - HouseholdEvent: MemberRemoved, DivorceRecorded, RoleChanged
//! - PersonEvent: Renamed, CitizenshipChanged, RetirementPlanned

use domain::contribution_share::ContributionShares;
use domain::country::CountryCode;
use domain::currency::{Currency, USD};
use domain::household::HouseholdRole;
use domain::id::{HouseholdId, MemberId};
use domain::jurisdiction::Jurisdiction;
use domain::sex::Sex;
use domain::time::Date;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// Household-level structural events (membership + relationships).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HouseholdEvent {
    Founded {
        id: HouseholdId,
        founding_member: MemberId,
    },
    MemberAdded {
        household: HouseholdId,
        member: MemberId,
        role: HouseholdRole,
    },
    MarriageRecorded {
        household: HouseholdId,
        members: (MemberId, MemberId),
    },
    ChildBorn {
        household: HouseholdId,
        child: MemberId,
        parents: BTreeSet<MemberId>,
    },
    MemberDeceased {
        household: HouseholdId,
        member: MemberId,
        /// Household total wealth at the moment of death, in real $.
        /// Populated by the runner (Phase 3 MortalitySampler reads
        /// `view.portfolio().balance` at the death turn). Consumed by
        /// the scoring layer as the per-path `terminal_wealth` value;
        /// v1.1.3 aggregates it cross-path as `PolicyScore.expected_bequest`.
        wealth_at_death: Currency<USD>,
    },
    /// Who inherits `member`'s share of an account held alone or in common
    /// (a joint account passes to its surviving joint owners) when they die
    /// with no spouse surviving them, and in what shares (`Household.heirs`
    /// in `shared/spec/Merrillfront/Household/Spec.lean`). No member is their
    /// own heir. A later naming for the same member replaces an earlier one.
    /// For a member never named, the household's living children inherit
    /// equally. Appended for binary stability.
    HeirsNamed {
        household: HouseholdId,
        member: MemberId,
        heirs: ContributionShares,
    },
}

/// Per-person facts.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PersonEvent {
    Birthed {
        id: MemberId,
        /// Calendar day of birth — distinct from the envelope's
        /// `occurred_at` (which records when the system learned this fact).
        dob: Date,
        citizenship: Vec<CountryCode>,
        /// Person's sex. Mandatory at v2 (Phase 3 task 4.5). Used by
        /// `MortalitySampler` to pick the right q_x column. Extending
        /// the `Sex` enum later (e.g., `Unspecified`) is additive.
        sex: Sex,
    },
    TaxJurisdictionAssigned {
        person: MemberId,
        juris: Jurisdiction,
    },
    /// What a country's tax treatment needs to know about this person at
    /// their death besides their citizenship (which `Birthed` records):
    /// whether they are resident in Canada, and whether their legal
    /// representative elects under ITA s. 70(6.2) that s. 70(6) not apply.
    /// A person with no declaration is resident in Canada, as the household
    /// is (ADR 0045), and makes no election. A later declaration replaces an
    /// earlier one. Appended for binary stability.
    DeathTaxFactsDeclared {
        person: MemberId,
        resident_in_canada: bool,
        elects_out_of_rollover: bool,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    fn date() -> Date {
        Date::from_ymd(2026, 1, 1).unwrap()
    }

    #[test]
    fn household_event_founded_serde_roundtrip() {
        let ev = HouseholdEvent::Founded {
            id: HouseholdId::new(),
            founding_member: MemberId::new(),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: HouseholdEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn household_event_member_added_serde_roundtrip() {
        let ev = HouseholdEvent::MemberAdded {
            household: HouseholdId::new(),
            member: MemberId::new(),
            role: HouseholdRole::Partner,
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: HouseholdEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn household_event_marriage_recorded_serde_roundtrip() {
        let ev = HouseholdEvent::MarriageRecorded {
            household: HouseholdId::new(),
            members: (MemberId::new(), MemberId::new()),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: HouseholdEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn household_event_child_born_serde_roundtrip() {
        let mut parents = BTreeSet::new();
        parents.insert(MemberId::new());
        parents.insert(MemberId::new());
        let ev = HouseholdEvent::ChildBorn {
            household: HouseholdId::new(),
            child: MemberId::new(),
            parents,
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: HouseholdEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn household_event_member_deceased_serde_roundtrip() {
        let ev = HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member: MemberId::new(),
            wealth_at_death: Currency::<USD>::new(rust_decimal::Decimal::new(12_345_678, 2)),
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: HouseholdEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn person_event_birthed_serde_roundtrip() {
        let ev = PersonEvent::Birthed {
            id: MemberId::new(),
            dob: date(),
            citizenship: vec![CountryCode::US, CountryCode::CA],
            sex: Sex::Female,
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: PersonEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }

    #[test]
    fn person_event_tax_jurisdiction_assigned_serde_roundtrip() {
        let ev = PersonEvent::TaxJurisdictionAssigned {
            person: MemberId::new(),
            juris: Jurisdiction::UsFederal,
        };
        let json = serde_json::to_string(&ev).unwrap();
        let back: PersonEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(ev, back);
    }
}
