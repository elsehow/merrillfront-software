//! `HouseholdProjection` + `PersonProjection`.
//!
//! Two projections fold the same envelope log into two different states:
//!
//! - `HouseholdProjection` → `Option<Household>` (None until `Founded`, then
//!   the household with its members + relationships)
//! - `PersonProjection` → `HashMap<MemberId, Person>` (one entry per Birthed)
//!
//! ## Cross-family decoding
//!
//! The envelope log can contain *any* variant (HouseholdEvent::*,
//! PersonEvent::*, future families). Each projection's `apply` must therefore
//! handle envelopes whose variant doesn't belong to its primary family.
//!
//! **Decision:** Each projection ignores unrecognized variants — `apply`
//! returns `Ok(())` without mutation. This lets the same log feed multiple
//! projections without coordination. The trade-off is silent no-ops on
//! typos, which is acceptable because:
//! 1. The codec's `decode` rejects unknown variants sharply when called
//!    directly (good signal in unit tests).
//! 2. Projections are routinely run against logs that legitimately contain
//!    other event families; an error-on-foreign policy would force every
//!    projection to know about every event family in the system.
//!
//! `PersonProjection` *does* peek at one HouseholdEvent variant —
//! `MemberDeceased` — to set `died_at` on the affected `Person`. That's a
//! deliberate cross-family read: death is a fact about both the person
//! (mortality) and the household (member exit). Splitting the same fact into
//! two events would let them drift; instead, `MemberDeceased` is the single
//! source of truth and both projections read it.
//!
//! ## Phase 0 assumption: single household
//!
//! Every `HouseholdEvent::*` payload carries a `household:` field, but the
//! projection currently *ignores* it — it's only matched as `household: _`.
//! Phase 0 is single-household, so there's nothing to route against; the
//! projection assumes "any HouseholdEvent in this log belongs to my one
//! household."
//!
//! This is safe today, **unsafe later.** Appending
//! `HouseholdEvent::MarriageRecorded { household: hh_A, ... }` to a log whose
//! `HouseholdProjection` was initialized for `hh_B` would silently mutate
//! `hh_B` — no error, no routing. Multi-household routing is a Phase 2+
//! concern; the fix there is to add an `event.household == self.id` guard at
//! the top of each `apply()` branch (or one shared guard before the `match`),
//! and decide whether mismatch is an error or a "not for me" no-op. See the
//! canonical doc § Multi-household routing when that phase arrives.

use crate::codec;
use crate::error::PlanProjectionError;
use crate::events::{HouseholdEvent, PersonEvent};
use crate::state::{Household, MemberInHousehold, Person, Relationship};
use domain::household::{HouseholdRole, MemberExitReason, RelationshipKind};
use domain::id::MemberId;
use events::{EventEnvelope, Projection};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Folds the event log into the (optional) household state. Starts as
/// `None`; `HouseholdEvent::Founded` initializes it; subsequent
/// `HouseholdEvent::*` events mutate it.
pub struct HouseholdProjection;

impl Projection for HouseholdProjection {
    type State = Option<Household>;
    type Error = PlanProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        // Only HouseholdEvent variants affect household state; everything else
        // (PersonEvent::*, future families) is silently ignored.
        if !env.variant.starts_with("HouseholdEvent::") {
            return Ok(());
        }
        let event = codec::household::decode(env)?;
        // Calendar day of the event — single source of truth, recovered from
        // the envelope rather than duplicated in payloads. See
        // docs/conventions/time-types.md.
        let at = env.occurred_at.date();
        match event {
            HouseholdEvent::Founded {
                id,
                founding_member,
            } => {
                if state.is_some() {
                    return Err(PlanProjectionError::MissingPrerequisite(
                        "Founded applied twice — household already initialized".into(),
                    ));
                }
                let mut members = HashMap::new();
                members.insert(
                    founding_member,
                    MemberInHousehold {
                        member: founding_member,
                        role: HouseholdRole::Self_,
                        joined_at: at,
                        exited_at: None,
                        exit_reason: None,
                    },
                );
                *state = Some(Household {
                    id,
                    members,
                    relationships: vec![],
                    founded_at: at,
                    heirs: BTreeMap::new(),
                });
            }
            HouseholdEvent::MemberAdded {
                household: _,
                member,
                role,
            } => {
                let hh = require_household(state)?;
                hh.members.entry(member).or_insert(MemberInHousehold {
                    member,
                    role,
                    joined_at: at,
                    exited_at: None,
                    exit_reason: None,
                });
            }
            HouseholdEvent::MarriageRecorded {
                household: _,
                members,
            } => {
                let hh = require_household(state)?;
                for m in [members.0, members.1] {
                    if !hh.members.contains_key(&m) {
                        return Err(PlanProjectionError::UnknownMember(m));
                    }
                }
                let mut set = BTreeSet::new();
                set.insert(members.0);
                set.insert(members.1);
                hh.relationships.push(Relationship {
                    kind: RelationshipKind::SpouseOf,
                    members: set,
                    started_at: at,
                    ended_at: None,
                });
            }
            HouseholdEvent::ChildBorn {
                household: _,
                child,
                parents,
            } => {
                let hh = require_household(state)?;
                // Insert (or update) the child as a member with role Child.
                hh.members.insert(
                    child,
                    MemberInHousehold {
                        member: child,
                        role: HouseholdRole::Child,
                        joined_at: at,
                        exited_at: None,
                        exit_reason: None,
                    },
                );
                // One parent-child relationship per parent, so consumers can
                // walk `relationships` and find each parent independently.
                for parent in &parents {
                    if !hh.members.contains_key(parent) {
                        return Err(PlanProjectionError::UnknownMember(*parent));
                    }
                    let mut set = BTreeSet::new();
                    set.insert(*parent);
                    set.insert(child);
                    hh.relationships.push(Relationship {
                        kind: RelationshipKind::ParentOf,
                        members: set,
                        started_at: at,
                        ended_at: None,
                    });
                }
            }
            HouseholdEvent::MemberDeceased {
                household: _,
                member,
                wealth_at_death: _,
            } => {
                let hh = require_household(state)?;
                let mih = hh
                    .members
                    .get_mut(&member)
                    .ok_or(PlanProjectionError::UnknownMember(member))?;
                mih.exited_at = Some(at);
                mih.exit_reason = Some(MemberExitReason::Death);
            }
            HouseholdEvent::HeirsNamed {
                household: _,
                member,
                heirs,
            } => {
                let hh = require_household(state)?;
                if heirs.iter().any(|(heir, _)| *heir == member) {
                    return Err(PlanProjectionError::OwnHeir(member));
                }
                hh.heirs.insert(member, heirs);
            }
        }
        Ok(())
    }
}

fn require_household(state: &mut Option<Household>) -> Result<&mut Household, PlanProjectionError> {
    state
        .as_mut()
        .ok_or_else(|| PlanProjectionError::MissingPrerequisite("Household not yet Founded".into()))
}

/// Folds the event log into a per-person state map. Reads `PersonEvent::*`
/// plus the cross-family `HouseholdEvent::MemberDeceased` (see module doc).
pub struct PersonProjection;

impl Projection for PersonProjection {
    type State = HashMap<MemberId, Person>;
    type Error = PlanProjectionError;

    fn apply(&self, state: &mut Self::State, env: &EventEnvelope) -> Result<(), Self::Error> {
        if env.variant.starts_with("PersonEvent::") {
            let event = codec::person::decode(env)?;
            match event {
                PersonEvent::Birthed {
                    id,
                    dob,
                    citizenship,
                    sex,
                } => {
                    state.entry(id).or_insert(Person {
                        id,
                        dob,
                        citizenship,
                        sex,
                        tax_jurisdictions: vec![],
                        died_at: None,
                        resident_in_canada: true,
                        elects_out_of_rollover: false,
                    });
                }
                PersonEvent::TaxJurisdictionAssigned { person, juris } => {
                    let p = state
                        .get_mut(&person)
                        .ok_or(PlanProjectionError::UnknownMember(person))?;
                    if !p.tax_jurisdictions.contains(&juris) {
                        p.tax_jurisdictions.push(juris);
                    }
                }
                PersonEvent::DeathTaxFactsDeclared {
                    person,
                    resident_in_canada,
                    elects_out_of_rollover,
                } => {
                    let p = state
                        .get_mut(&person)
                        .ok_or(PlanProjectionError::UnknownMember(person))?;
                    p.resident_in_canada = resident_in_canada;
                    p.elects_out_of_rollover = elects_out_of_rollover;
                }
            }
        } else if env.variant == crate::codec::household::MEMBER_DECEASED_VARIANT {
            // Cross-family read — see module doc for rationale.
            let event = codec::household::decode(env)?;
            if let HouseholdEvent::MemberDeceased { member, .. } = event {
                if let Some(p) = state.get_mut(&member) {
                    p.died_at = Some(env.occurred_at.date());
                }
                // If the person isn't in our state, we silently skip — they
                // were never Birthed in this log. This isn't an error
                // because some logs (e.g. household-only audits) may
                // legitimately omit person events.
            }
        }
        // All other variants: ignore.
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builder::{build_event, build_person_event};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, HouseholdId};
    use domain::sex::Sex;
    use domain::time::{Date, Timestamp};
    use events::{Actor, SystemActor};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn date(y: i32, m: u32, d: u32) -> Date {
        Date::from_ymd(y, m, d).unwrap()
    }

    #[test]
    fn household_projection_ignores_person_events() {
        let proj = HouseholdProjection;
        let mut state = None;
        let env = build_person_event(
            &PersonEvent::Birthed {
                id: MemberId::new(),
                dob: date(2026, 1, 1),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        );
        proj.apply(&mut state, &env).unwrap();
        assert!(
            state.is_none(),
            "PersonEvents must not touch household state"
        );
    }

    #[test]
    fn person_projection_ignores_unrelated_household_events() {
        let proj = PersonProjection;
        let mut state = HashMap::new();
        let env = build_event(
            &HouseholdEvent::Founded {
                id: HouseholdId::new(),
                founding_member: MemberId::new(),
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        );
        proj.apply(&mut state, &env).unwrap();
        assert!(state.is_empty());
    }

    // ---- T3.5: per-event unit tests ---------------------------------------
    //
    // Each test appends a single event to an in-memory EventLog, runs the
    // matching projection via `project(...)`, and asserts the state change
    // attributable to *that variant alone*. Multi-event interactions are
    // covered by the worked-example integration test.

    use events::{EventLog, project};
    use tempfile::TempDir;

    /// Open a fresh on-disk EventLog inside a TempDir. The TempDir is
    /// returned so the caller keeps it alive for the lifetime of the log.
    fn fresh_log() -> (EventLog, TempDir) {
        let dir = TempDir::new().expect("tempdir");
        let path = dir.path().join("events.jsonl");
        let log = EventLog::open(&path).expect("open empty log");
        (log, dir)
    }

    fn append(log: &mut EventLog, env: EventEnvelope) {
        log.append(env).expect("append succeeds in tests");
    }

    fn build_household_event(ev: &HouseholdEvent, at: Date) -> EventEnvelope {
        build_event(ev, EventId::new(), Timestamp::from_date(at), actor())
    }

    fn build_person_event_at(ev: &PersonEvent, at: Date) -> EventEnvelope {
        build_person_event(ev, EventId::new(), Timestamp::from_date(at), actor())
    }

    #[test]
    fn t3_5_founded_inserts_founding_member() {
        let hh_id = HouseholdId::new();
        let founder = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::Founded {
                    id: hh_id,
                    founding_member: founder,
                },
                date(2026, 1, 1),
            ),
        );
        let state = project(&log, &HouseholdProjection, None).unwrap().unwrap();
        assert_eq!(state.id, hh_id);
        assert_eq!(state.founded_at, date(2026, 1, 1));
        assert_eq!(state.members.len(), 1);
        assert_eq!(state.members[&founder].role, HouseholdRole::Self_);
    }

    #[test]
    fn t3_5_member_added_inserts_new_member() {
        let hh_id = HouseholdId::new();
        let founder = MemberId::new();
        let partner = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::Founded {
                    id: hh_id,
                    founding_member: founder,
                },
                date(2026, 1, 1),
            ),
        );
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::MemberAdded {
                    household: hh_id,
                    member: partner,
                    role: HouseholdRole::Partner,
                },
                date(2027, 6, 15),
            ),
        );
        let state = project(&log, &HouseholdProjection, None).unwrap().unwrap();
        assert_eq!(state.members.len(), 2);
        assert_eq!(state.members[&partner].role, HouseholdRole::Partner);
        assert_eq!(state.members[&partner].joined_at, date(2027, 6, 15));
    }

    #[test]
    fn t3_5_marriage_recorded_appends_relationship() {
        let hh_id = HouseholdId::new();
        let founder = MemberId::new();
        let partner = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::Founded {
                    id: hh_id,
                    founding_member: founder,
                },
                date(2026, 1, 1),
            ),
        );
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::MemberAdded {
                    household: hh_id,
                    member: partner,
                    role: HouseholdRole::Partner,
                },
                date(2027, 6, 15),
            ),
        );
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::MarriageRecorded {
                    household: hh_id,
                    members: (founder, partner),
                },
                date(2027, 6, 15),
            ),
        );
        let state = project(&log, &HouseholdProjection, None).unwrap().unwrap();
        assert_eq!(state.relationships.len(), 1);
        let rel = &state.relationships[0];
        assert_eq!(rel.kind, RelationshipKind::SpouseOf);
        assert!(rel.members.contains(&founder));
        assert!(rel.members.contains(&partner));
    }

    #[test]
    fn t3_5_child_born_adds_member_and_parent_relationships() {
        let hh_id = HouseholdId::new();
        let founder = MemberId::new();
        let partner = MemberId::new();
        let kid = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::Founded {
                    id: hh_id,
                    founding_member: founder,
                },
                date(2026, 1, 1),
            ),
        );
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::MemberAdded {
                    household: hh_id,
                    member: partner,
                    role: HouseholdRole::Partner,
                },
                date(2027, 6, 15),
            ),
        );
        let mut parents = BTreeSet::new();
        parents.insert(founder);
        parents.insert(partner);
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::ChildBorn {
                    household: hh_id,
                    child: kid,
                    parents,
                },
                date(2028, 3, 1),
            ),
        );
        let state = project(&log, &HouseholdProjection, None).unwrap().unwrap();
        assert_eq!(state.members.len(), 3);
        assert_eq!(state.members[&kid].role, HouseholdRole::Child);
        // One ParentOf relationship per parent.
        let parent_rels: Vec<_> = state
            .relationships
            .iter()
            .filter(|r| r.kind == RelationshipKind::ParentOf)
            .collect();
        assert_eq!(parent_rels.len(), 2);
    }

    #[test]
    fn t3_5_member_deceased_marks_exit_on_household_member() {
        let hh_id = HouseholdId::new();
        let founder = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::Founded {
                    id: hh_id,
                    founding_member: founder,
                },
                date(2026, 1, 1),
            ),
        );
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::MemberDeceased {
                    household: hh_id,
                    member: founder,
                    wealth_at_death: Currency::<USD>::new(Decimal::ZERO),
                },
                date(2090, 1, 1),
            ),
        );
        let state = project(&log, &HouseholdProjection, None).unwrap().unwrap();
        let mih = &state.members[&founder];
        assert_eq!(mih.exited_at, Some(date(2090, 1, 1)));
        assert_eq!(mih.exit_reason, Some(MemberExitReason::Death));
    }

    #[test]
    fn t3_5_birthed_inserts_person() {
        let founder = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_person_event_at(
                &PersonEvent::Birthed {
                    id: founder,
                    dob: date(1970, 1, 1),
                    citizenship: vec![domain::country::CountryCode::US],
                    sex: Sex::Male,
                },
                date(2026, 1, 1),
            ),
        );
        let state = project(&log, &PersonProjection, None).unwrap();
        assert_eq!(state.len(), 1);
        let p = &state[&founder];
        assert_eq!(p.dob, date(1970, 1, 1));
        assert_eq!(p.citizenship, vec![domain::country::CountryCode::US]);
        assert_eq!(p.sex, Sex::Male);
        assert!(p.died_at.is_none());
    }

    #[test]
    fn t3_5_tax_jurisdiction_assigned_appends_juris() {
        let founder = MemberId::new();
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_person_event_at(
                &PersonEvent::Birthed {
                    id: founder,
                    dob: date(1970, 1, 1),
                    citizenship: vec![],
                    sex: Sex::Male,
                },
                date(2026, 1, 1),
            ),
        );
        append(
            &mut log,
            build_person_event_at(
                &PersonEvent::TaxJurisdictionAssigned {
                    person: founder,
                    juris: domain::jurisdiction::Jurisdiction::UsFederal,
                },
                date(2026, 1, 1),
            ),
        );
        append(
            &mut log,
            build_person_event_at(
                &PersonEvent::TaxJurisdictionAssigned {
                    person: founder,
                    juris: domain::jurisdiction::Jurisdiction::CaFederal,
                },
                date(2026, 1, 1),
            ),
        );
        let state = project(&log, &PersonProjection, None).unwrap();
        let p = &state[&founder];
        assert_eq!(p.tax_jurisdictions.len(), 2);
    }

    #[test]
    fn household_member_added_before_founded_errors() {
        let proj = HouseholdProjection;
        let mut state = None;
        let env = build_event(
            &HouseholdEvent::MemberAdded {
                household: HouseholdId::new(),
                member: MemberId::new(),
                role: HouseholdRole::Partner,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        );
        let err = proj.apply(&mut state, &env).unwrap_err();
        assert!(matches!(err, PlanProjectionError::MissingPrerequisite(_)));
    }

    /// Each member's heirs are their own, a later naming replaces an earlier
    /// one, and no member is their own heir.
    #[test]
    fn heirs_named_are_each_members_own() {
        use domain::contribution_share::{ContributionShare, ContributionShares};
        let heirs = |pairs: &[(MemberId, &str)]| {
            ContributionShares::new(
                pairs
                    .iter()
                    .map(|(member, share)| {
                        let share = share.parse::<Decimal>().unwrap();
                        (*member, ContributionShare::new(share).unwrap())
                    })
                    .collect(),
            )
            .unwrap()
        };
        let hh_id = HouseholdId::new();
        let [ada, ben, cy, di] = [(); 4].map(|_| MemberId::new());
        let named = |member, to: ContributionShares| {
            build_household_event(
                &HouseholdEvent::HeirsNamed {
                    household: hh_id,
                    member,
                    heirs: to,
                },
                date(2026, 1, 1),
            )
        };
        let (mut log, _dir) = fresh_log();
        append(
            &mut log,
            build_household_event(
                &HouseholdEvent::Founded {
                    id: hh_id,
                    founding_member: ada,
                },
                date(2026, 1, 1),
            ),
        );
        append(&mut log, named(ada, heirs(&[(cy, "1")])));
        append(&mut log, named(ben, heirs(&[(di, "1")])));
        append(&mut log, named(ada, heirs(&[(cy, "0.75"), (di, "0.25")])));
        let state = project(&log, &HouseholdProjection, None).unwrap().unwrap();
        assert_eq!(
            state.heirs,
            BTreeMap::from([
                (ada, heirs(&[(cy, "0.75"), (di, "0.25")])),
                (ben, heirs(&[(di, "1")])),
            ])
        );

        let mut state = Some(state);
        let err = HouseholdProjection
            .apply(&mut state, &named(cy, heirs(&[(cy, "0.5"), (di, "0.5")])))
            .unwrap_err();
        assert!(matches!(err, PlanProjectionError::OwnHeir(member) if member == cy));
    }
}
