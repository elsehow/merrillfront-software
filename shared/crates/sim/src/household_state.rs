//! `HouseholdSnapshot` — live state composing plan's
//! `HouseholdProjection` and `PersonProjection`. Owned by `MCRunner`
//! and exposed via `SimView::household()`.
//!
//! Phase 3 task 5.5 added this alongside the existing market / portfolio /
//! cashflow / preference live states (ADR 0004 D7 amendment from 5-arg
//! → 7-arg `SimView::new`; bumped to 8-arg in merrillfront-3tw task 14
//! for the `TaxState` slot).
//!
//! Consumers:
//!   - `MortalitySampler` (Task 6): reads `alive_member_ids()`, `sex_of()`,
//!     `age_at()`, `id()` at `init_path` to pre-draw deaths per member.
//!   - `score_path` (Task 8): reads `n_alive_members()` to detect household-end
//!     in MC paths.
//!
//! Per arch §263 + ADR 0003: stochastic state lives in `PathState`, not
//! here — `HouseholdSnapshot` is plain projected state that updates
//! deterministically from envelopes.

use domain::household::{HouseholdRole, RelationshipKind};
use domain::id::{HouseholdId, MemberId};
use domain::sex::Sex;
use domain::time::Date;
use events::{EventEnvelope, Projection};
use plan::{Household, HouseholdProjection, Person, PersonProjection, PlanProjectionError};
use std::collections::{BTreeSet, HashMap};

/// Live household state for a single MC path.
///
/// Holds the household struct (`None` until `Founded`) and a per-member
/// `Person` map. `fold` updates both via plan's projections; `from_log`
/// builds the snapshot by replaying all envelopes in a prior log.
#[derive(Debug, Clone, Default)]
pub struct HouseholdSnapshot {
    household: Option<Household>,
    people: HashMap<MemberId, Person>,
}

impl HouseholdSnapshot {
    /// Empty snapshot — no household founded, no people. Used as the
    /// initial state when the runner starts from an empty prior log
    /// (Phase 1 / 2 fixture pattern).
    pub fn empty() -> Self {
        Self::default()
    }

    /// Build a snapshot by replaying every envelope in `log`.
    pub fn from_log(log: &events::EventLog) -> Result<Self, PlanProjectionError> {
        let mut s = Self::empty();
        for env in log.iter() {
            s.fold(env)?;
        }
        Ok(s)
    }

    /// Fold a single envelope into the live state. Dispatches the
    /// envelope through both projections (HouseholdProjection for
    /// member tracking, PersonProjection for Person attributes
    /// including `sex`); each ignores variants outside its family.
    pub fn fold(&mut self, env: &EventEnvelope) -> Result<(), PlanProjectionError> {
        HouseholdProjection.apply(&mut self.household, env)?;
        PersonProjection.apply(&mut self.people, env)?;
        Ok(())
    }

    /// Household id (post-`Founded`). `None` if no `Founded` event has
    /// been folded yet.
    pub fn id(&self) -> Option<HouseholdId> {
        self.household.as_ref().map(|h| h.id)
    }

    /// Number of currently alive members (`exited_at.is_none()`).
    /// For prior-info reads that must be invariant under simulated
    /// mortality, use `all_member_ids().count()` instead.
    pub fn n_alive_members(&self) -> usize {
        self.household
            .as_ref()
            .map(|h| h.members.values().filter(|m| m.exited_at.is_none()).count())
            .unwrap_or(0)
    }

    /// Currently alive member ids (`exited_at.is_none()`).
    /// For prior-info reads that must be invariant under simulated
    /// mortality, use `all_member_ids()` instead.
    pub fn alive_member_ids(&self) -> impl Iterator<Item = MemberId> + '_ {
        self.household
            .iter()
            .flat_map(|h| h.members.values().filter(|m| m.exited_at.is_none()))
            .map(|m| m.member)
    }

    /// Alive member ids in a **deterministic** order (sorted by `MemberId`).
    /// `alive_member_ids` iterates a `HashMap` in hash-randomized,
    /// per-process order; any pre-draw sampler that advances an RNG across
    /// members must sort first, or the same seed yields different draws
    /// across processes. This is the single canonical sort used by every
    /// pre-draw sampler (mortality, disability, …) — keep new ones on it.
    pub fn sorted_alive_member_ids(&self) -> Vec<MemberId> {
        let mut members: Vec<MemberId> = self.alive_member_ids().collect();
        members.sort();
        members
    }

    /// Sex of a member. `None` if the member was never `Birthed` in
    /// this log (e.g. a household-only fixture that skipped person
    /// events).
    pub fn sex_of(&self, member: MemberId) -> Option<Sex> {
        self.people.get(&member).map(|p| p.sex)
    }

    /// The currently-alive SPOUSE of `member`, if any (ITA 70(6) spousal
    /// rollover target on a non-last death — a36 Task 2).
    ///
    /// Reads the household's `SpouseOf` relationships (from
    /// `MarriageRecorded`): finds an active relationship (`ended_at.is_none()`)
    /// whose member-set contains `member`, takes the OTHER member, and returns
    /// it only if that spouse is still alive (`exited_at.is_none()`). Returns
    /// `None` when `member` has no recorded spouse, the marriage has ended, or
    /// the spouse is already deceased (the last-death case — the caller then
    /// does nothing and defers to the last-death realization task).
    pub fn surviving_spouse_of(&self, member: MemberId) -> Option<MemberId> {
        let hh = self.household.as_ref()?;
        let alive: BTreeSet<MemberId> = self.alive_member_ids().collect();
        hh.relationships
            .iter()
            .filter(|r| r.kind == RelationshipKind::SpouseOf && r.ended_at.is_none())
            .filter(|r| r.members.contains(&member))
            .flat_map(|r| r.members.iter().copied())
            .find(|&other| other != member && alive.contains(&other))
    }

    /// What each country's tax treatment needs to know about `member` at a
    /// death: US citizenship from their recorded citizenship, and residence
    /// in Canada and the s. 70(6.2) election as last declared. A member never
    /// `Birthed` in this log is taken as a resident of Canada who is not a US
    /// citizen and makes no election, as every member is by default.
    pub fn facts_of(&self, member: MemberId) -> tax::treatment::Facts {
        let person = self.people.get(&member);
        tax::treatment::Facts {
            us_citizen: person
                .is_some_and(|p| p.citizenship.contains(&domain::country::CountryCode::US)),
            resident_in_canada: person.is_none_or(|p| p.resident_in_canada),
            elects_out_of_rollover: person.is_some_and(|p| p.elects_out_of_rollover),
        }
    }

    /// Who inherits `died`'s share of an account held alone or in common (a
    /// joint account passes to its surviving joint owners) when no spouse
    /// survives them, each with a weight: `died`'s own heirs, as named, or,
    /// if none were named for them, the household's living children equally.
    /// Neither `died` nor anyone who has died is an heir. Empty if no one is
    /// left to inherit.
    pub fn heirs_of(&self, died: MemberId) -> Vec<(MemberId, rust_decimal::Decimal)> {
        let Some(hh) = self.household.as_ref() else {
            return vec![];
        };
        let dead = |member: &MemberId| {
            *member == died
                || hh
                    .members
                    .get(member)
                    .is_some_and(|m| m.exited_at.is_some())
                || self.people.get(member).is_some_and(|p| p.died_at.is_some())
        };
        match hh.heirs.get(&died) {
            Some(heirs) => heirs
                .iter()
                .filter(|(member, share)| !dead(member) && !share.value().is_zero())
                .map(|(member, share)| (*member, share.value()))
                .collect(),
            None => {
                let mut children: Vec<MemberId> = hh
                    .members
                    .values()
                    .filter(|m| m.role == HouseholdRole::Child && !dead(&m.member))
                    .map(|m| m.member)
                    .collect();
                children.sort();
                children
                    .into_iter()
                    .map(|child| (child, rust_decimal::Decimal::ONE))
                    .collect()
            }
        }
    }

    /// All members ever in the household, including deceased.
    /// Prior-info reads that must be invariant under simulated mortality
    /// should use this iterator, NOT `alive_member_ids()` which filters
    /// by `exited_at.is_none()`.
    pub fn all_member_ids(&self) -> impl Iterator<Item = MemberId> + '_ {
        self.people.keys().copied()
    }

    /// Household role of a member (`Self_` / `Partner` / `Child`). `None` if no
    /// household has been `Founded` yet or the member is not in it.
    ///
    /// The curated life-insurance compositions (zrxu) use this to select the
    /// insured member by role — `insure-self` vs `insure-partner` — a
    /// compile-time study axis (NOT a BO dim), since `from_params` receives only
    /// the plan log + prefs, not the loader's name→id map. Reads the projected
    /// `MemberInHousehold.role` (set by `HouseholdProjection`).
    pub fn role_of(&self, member: MemberId) -> Option<HouseholdRole> {
        self.household
            .as_ref()
            .and_then(|h| h.members.get(&member))
            .map(|m| m.role)
    }

    /// Date-of-birth of a member. `None` if the member is unknown.
    /// Persists across simulated death (reads from the `Person` map,
    /// which is keyed by Birthed events and never has entries removed).
    /// Use to distinguish "not yet born at time t" from "age 0 at time t"
    /// — `age_at()` saturates to 0 for `at < dob`, which is lossy.
    pub fn dob_of(&self, member: MemberId) -> Option<Date> {
        self.people.get(&member).map(|p| p.dob)
    }

    /// Whole-years age of `member` at calendar date `at`. `None` if the
    /// member is unknown. Computed from `Person.dob` with the usual
    /// "subtract one year if birthday hasn't yet occurred in `at`'s
    /// year" rule. Saturates at `0` for `at < dob`.
    pub fn age_at(&self, member: MemberId, at: Date) -> Option<u32> {
        self.people.get(&member).map(|p| {
            let years = at.year() - p.dob.year();
            let mc = at.month() as i32 - p.dob.month() as i32;
            let dc = at.day() as i32 - p.dob.day() as i32;
            let adjusted = if mc < 0 || (mc == 0 && dc < 0) {
                years - 1
            } else {
                years
            };
            adjusted.max(0) as u32
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::country::CountryCode;
    use domain::id::EventId;
    use domain::time::Timestamp;
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};

    fn date(y: i32, m: u32, d: u32) -> Date {
        Date::from_ymd(y, m, d).unwrap()
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    #[test]
    fn empty_snapshot_has_no_id_no_members() {
        let s = HouseholdSnapshot::empty();
        assert_eq!(s.id(), None);
        assert_eq!(s.n_alive_members(), 0);
        assert_eq!(s.alive_member_ids().count(), 0);
    }

    #[test]
    fn from_log_picks_up_founded_birthed_and_sex() {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let alice = MemberId::new();

        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: date(1965, 6, 15),
                citizenship: vec![CountryCode::CA],
                sex: Sex::Female,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();

        let s = HouseholdSnapshot::from_log(&log).expect("snapshot");
        assert_eq!(s.id(), Some(hh));
        assert_eq!(s.n_alive_members(), 1);
        assert_eq!(s.sex_of(alice), Some(Sex::Female));
        let collected: Vec<MemberId> = s.alive_member_ids().collect();
        assert_eq!(collected, vec![alice]);
    }

    #[test]
    fn age_at_handles_birthday_already_passed() {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: date(1965, 6, 15),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        let s = HouseholdSnapshot::from_log(&log).unwrap();
        // Born 1965-06-15. As of 2026-07-01 (birthday passed): age 61.
        assert_eq!(s.age_at(alice, date(2026, 7, 1)), Some(61));
        // As of 2026-05-01 (birthday not yet reached): age 60.
        assert_eq!(s.age_at(alice, date(2026, 5, 1)), Some(60));
        // Exactly on birthday: age 61.
        assert_eq!(s.age_at(alice, date(2026, 6, 15)), Some(61));
    }

    #[test]
    fn member_deceased_drops_member_from_alive_iter() {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: date(1960, 1, 1),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MemberDeceased {
                household: hh,
                member: alice,
                wealth_at_death: domain::currency::Currency::<domain::currency::USD>::new(
                    rust_decimal::Decimal::ZERO,
                ),
            },
            EventId::new(),
            Timestamp::from_date(date(2090, 1, 1)),
            actor(),
        ))
        .unwrap();
        let s = HouseholdSnapshot::from_log(&log).unwrap();
        assert_eq!(s.n_alive_members(), 0);
        assert_eq!(s.alive_member_ids().count(), 0);
        // sex_of is still available — person stays in the projection
        // even after death; only the household-member entry exits.
        assert_eq!(s.sex_of(alice), Some(Sex::Female));
    }

    #[test]
    fn fold_one_envelope_at_a_time_matches_from_log() {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let alice = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: alice,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: alice,
                dob: date(1960, 1, 1),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();

        let bulk = HouseholdSnapshot::from_log(&log).unwrap();
        let mut incremental = HouseholdSnapshot::empty();
        for env in log.iter() {
            incremental.fold(env).unwrap();
        }
        assert_eq!(bulk.id(), incremental.id());
        assert_eq!(bulk.n_alive_members(), incremental.n_alive_members());
        assert_eq!(bulk.sex_of(alice), incremental.sex_of(alice));
    }

    /// Build a married 2-adult household (a founder + b partner, married).
    /// `b_deceased` controls whether b has exited via death.
    fn married_couple_log(b_deceased: bool) -> (EventLog, MemberId, MemberId) {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let a = MemberId::new();
        let b = MemberId::new();
        let at = Timestamp::from_date(date(2026, 1, 1));
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: a,
            },
            EventId::new(),
            at,
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh,
                member: b,
                role: domain::household::HouseholdRole::Partner,
            },
            EventId::new(),
            at,
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MarriageRecorded {
                household: hh,
                members: (a, b),
            },
            EventId::new(),
            at,
            actor(),
        ))
        .unwrap();
        if b_deceased {
            log.append(build_event(
                &HouseholdEvent::MemberDeceased {
                    household: hh,
                    member: b,
                    wealth_at_death: domain::currency::Currency::<domain::currency::USD>::new(
                        rust_decimal::Decimal::ZERO,
                    ),
                },
                EventId::new(),
                Timestamp::from_date(date(2080, 1, 1)),
                actor(),
            ))
            .unwrap();
        }
        (log, a, b)
    }

    #[test]
    fn surviving_spouse_of_returns_alive_spouse() {
        let (log, a, b) = married_couple_log(false);
        let s = HouseholdSnapshot::from_log(&log).unwrap();
        assert_eq!(s.surviving_spouse_of(a), Some(b));
        assert_eq!(s.surviving_spouse_of(b), Some(a));
    }

    #[test]
    fn surviving_spouse_of_returns_none_when_spouse_deceased() {
        // b has died → a's spouse is not alive (last-death case).
        let (log, a, b) = married_couple_log(true);
        let s = HouseholdSnapshot::from_log(&log).unwrap();
        assert_eq!(s.surviving_spouse_of(a), None);
        // b is gone; a (still alive) is b's recorded spouse, but the query is
        // "surviving spouse of b" — a IS alive, so this returns a. The
        // last-death guard in the runner keys off the DECEDENT's surviving
        // spouse, which is None here.
        assert_eq!(s.surviving_spouse_of(b), Some(a));
    }

    #[test]
    fn surviving_spouse_of_returns_none_for_unmarried_member() {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let a = MemberId::new();
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: a,
            },
            EventId::new(),
            Timestamp::from_date(date(2026, 1, 1)),
            actor(),
        ))
        .unwrap();
        let s = HouseholdSnapshot::from_log(&log).unwrap();
        assert_eq!(s.surviving_spouse_of(a), None);
    }
}
