//! Terminal-member detection (axis C of the 9zk.71 settlement unification).
//!
//! Both tax orchestrations — the DEBIT (`settlement_rewriter.rs`, drives
//! scored wealth) and the REPORT (`report::path_tax_totals`, drives JSON
//! output) — need to know the LAST household death: its turn (for the
//! terminal December/death-turn settlement trigger) and its member (the
//! `dying_member` passed to `settle_year_terminal`). They previously decoded
//! it independently — the debit by envelope `variant` string (member-blind),
//! the report by `plan::codec::household::decode` (score.rs:810-819). This
//! lifts the single, member-aware decode here as the one source of truth.
//!
//! Pure-functional: a log fold, no I/O, no clock, no mutation.

use domain::id::MemberId;
use domain::time::Timestamp;
use events::EventLog;
use std::collections::BTreeSet;

/// Decode the LAST `HouseholdEvent::MemberDeceased` envelope in `log` and
/// return its `(occurred_at, member)`, or `None` if no death is recorded.
///
/// The log appends `MemberDeceased` in chronological turn order, so the last
/// such envelope is the last (terminal) death. This is the single source of
/// truth for terminal-member detection across the debit and report paths.
pub fn last_death(log: &EventLog) -> Option<(Timestamp, MemberId)> {
    log.iter()
        .filter(|env| env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
        .filter_map(|env| match plan::codec::household::decode(env) {
            Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) => {
                Some((env.occurred_at, member))
            }
            _ => None,
        })
        .last()
}

/// Decode the FIRST (earliest) `HouseholdEvent::MemberDeceased` envelope in
/// `log` and return its `(occurred_at, member)`, or `None` if no death is
/// recorded. The log appends `MemberDeceased` in chronological turn order, so
/// the first such envelope is the first death.
///
/// This is a mortality observation, not evidence of a spouse's death. Filing
/// status uses `FilingHistory` and requires a recorded marriage.
pub fn first_death(log: &EventLog) -> Option<(Timestamp, MemberId)> {
    log.iter()
        .filter(|env| env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
        .find_map(|env| match plan::codec::household::decode(env) {
            Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) => {
                Some((env.occurred_at, member))
            }
            _ => None,
        })
}

/// Filing status of the modeled tax household (one recorded marriage or one
/// single filer). Children and unmarried partners do not establish joint-filing
/// eligibility. A single filer's death does not create a surviving spouse.
/// Both debit and report paths use this same year-specific derivation.
///
/// The caller supplies QSS eligibility; it cannot be inferred from membership.
/// Remarriage/multiple filing units require separate returns and are not
/// supported here. Authority: IRS Publication 501, Married Filing Jointly and
/// Qualifying Surviving Spouse; https://www.irs.gov/publications/p501.
pub(crate) struct FilingHistory {
    marriages: Vec<(i32, MemberId, MemberId)>,
    deaths: Vec<(Timestamp, MemberId)>,
}
impl FilingHistory {
    /// Decode once per observation, including when forecasting many years.
    pub(crate) fn from_log(log: &EventLog) -> Self {
        let marriages = log
            .iter()
            .filter(|env| env.variant == "HouseholdEvent::MarriageRecorded")
            .filter_map(|env| match plan::codec::household::decode(env) {
                Ok(plan::HouseholdEvent::MarriageRecorded {
                    members: (a, b), ..
                }) => Some((env.occurred_at.year(), a.min(b), a.max(b))),
                _ => None,
            })
            .collect();
        Self {
            marriages,
            deaths: all_deaths(log),
        }
    }

    pub(crate) fn for_year(
        &self,
        tax_year: i32,
        has_qualifying_dependent: bool,
    ) -> tax::us::federal::FilingStatus {
        let marriages: BTreeSet<_> = self
            .marriages
            .iter()
            .filter(|(year, _, _)| *year <= tax_year)
            .map(|(_, a, b)| (*a, *b))
            .collect();
        assert!(
            marriages.len() <= 1,
            "multiple marriages require separate filing histories"
        );
        let Some(&(a, b)) = marriages.first() else {
            return tax::us::federal::FilingStatus::Single;
        };
        let first_death_year = self
            .deaths
            .iter()
            .filter(|(_, member)| *member == a || *member == b)
            .map(|(at, _)| at.year())
            .min();
        crate::filing_status_for_year(
            &crate::SurvivorFilingState {
                // The no-death branch has a recorded married pair.
                n_alive: 2,
                first_death_year,
                has_qualifying_dependent,
            },
            tax_year,
        )
    }
}

/// Filing classification for a single modeled year without a declaration
/// of qualifying surviving-spouse dependents.
pub fn filing_on_log(log: &EventLog, year: i32) -> tax::us::federal::FilingStatus {
    FilingHistory::from_log(log).for_year(year, false)
}

/// Decode EVERY `HouseholdEvent::MemberDeceased` in `log`, in chronological
/// (turn) order, as `(occurred_at, member)`.
///
/// The per-settled-year TERMINAL members both tax orchestrations apply rule B
/// to are derived from this (via [`terminal_members_in_year`]). Every member
/// who dies DURING a settled year settles their CA return under terminal rule B
/// (ITA §111(2)) — not only the last death (merrillfront-4zc8). A first
/// decedent's death-year loss bank must offset their death-year ordinary income
/// and then EXPIRE (no spousal transfer of a net-capital-loss carryforward),
/// exactly as ADR 0046 §4 specifies; the pre-fix code left a non-last
/// decedent's bank intact, stranding it and overstating death-year CA tax.
pub fn all_deaths(log: &EventLog) -> Vec<(Timestamp, MemberId)> {
    log.iter()
        .filter(|env| env.variant == plan::codec::household::MEMBER_DECEASED_VARIANT)
        .filter_map(|env| match plan::codec::household::decode(env) {
            Ok(plan::HouseholdEvent::MemberDeceased { member, .. }) => {
                Some((env.occurred_at, member))
            }
            _ => None,
        })
        .collect()
}

/// The set of members whose death is recorded in calendar `year` — the terminal
/// members for that year's CA settlement (rule B, ITA §111(2)). The SAME
/// derivation the debit (`settlement_rewriter`) and report paths share, so they
/// apply rule B to the identical members for a given `(log, year)` (the 9zk.71
/// debit==report parity invariant, extended from the last death to every
/// death). Empty ⇒ no death that year ⇒ every member settles normally.
pub fn terminal_members_in_year(log: &EventLog, year: i32) -> BTreeSet<MemberId> {
    members_in_year(&all_deaths(log), year)
}

/// Reuse a single observation when forecasting many years of the same log.
pub(crate) fn members_in_year(deaths: &[(Timestamp, MemberId)], year: i32) -> BTreeSet<MemberId> {
    deaths
        .iter()
        .filter(|(at, _)| at.year() == year)
        .map(|(_, member)| *member)
        .collect()
}

/// `true` iff `log` records a death that EMPTIES the household — every member
/// has exited (`exited_at.is_some()`), so no survivor outlives the horizon.
///
/// This is the REPORT-side mirror of the DEBIT rewriter's
/// `view.household().n_alive_members() == 0` guard (settlement_rewriter.rs):
/// the in-path rewriter applies terminal rule B (ITA §111(2), deemed
/// disposition) ONLY when the household is empty post-fold, so the REPORT must
/// gate its terminal settlement on the SAME condition. Without this, a path
/// where ONE member dies mid-horizon while the survivor outlives the horizon
/// would settle the death year terminally in the report but normally in the
/// debit — `report != debit`.
///
/// Folds the log through `plan::HouseholdProjection` (the single source of
/// truth for membership) and counts members with `exited_at.is_none()`, the
/// exact predicate `n_alive_members()` uses. A log with no `Founded` event
/// (never a household) projects to `None` ⇒ treated as empty (no member can
/// survive), but that path also has no `last_death`, so the gate is moot there.
///
/// Pure-functional: a log fold, no I/O, no clock, no mutation.
pub fn household_empty(log: &EventLog) -> bool {
    events::project(log, &plan::HouseholdProjection, None)
        .ok()
        .flatten()
        .is_none_or(|hh| hh.members.values().all(|m| m.exited_at.is_some()))
}

/// The household's facts as the tax engine reads them, from the log: each
/// member, in the order the household lists them, with their date of birth
/// and the day they died, if they have; US citizens resident in Canada, the
/// first two married to each other. Every member the log records has a date
/// of birth (a plan's `birth_year`); a log that cannot be read is refused.
pub fn household_from_log(
    log: &EventLog,
) -> Result<tax::engine::Household, crate::settle::SettleError> {
    let snapshot = sim::household_state::HouseholdSnapshot::from_log(log)
        .map_err(|e| crate::settle::SettleError::Household(e.to_string()))?;
    let deaths = all_deaths(log);
    let mut members: Vec<MemberId> = snapshot.all_member_ids().collect();
    members.sort();
    let mut people = Vec::new();
    for member in members {
        let born = snapshot
            .dob_of(member)
            .ok_or(tax::engine::EngineError::NoDateOfBirth(member))?;
        people.push(tax::engine::Person {
            died: deaths
                .iter()
                .find(|(_, m)| *m == member)
                .map(|(at, _)| at.date()),
            ..tax::engine::Person::citizen_in_canada(member, born)
        });
    }
    let spouses = (people.len() >= 2).then_some((0, 1));
    Ok(tax::engine::Household { people, spouses })
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{Currency, USD};
    use domain::household::HouseholdRole;
    use domain::id::{EventId, HouseholdId, MemberId};
    use domain::time::Date;
    use events::{Actor, EventLog, SystemActor};
    use plan::HouseholdEvent;

    fn household_filing_status(
        log: &EventLog,
        year: i32,
        dependent: bool,
    ) -> tax::us::federal::FilingStatus {
        FilingHistory::from_log(log).for_year(year, dependent)
    }

    fn ts(year: i32) -> Timestamp {
        Timestamp::from_date(Date::from_ymd(year, 6, 1).unwrap())
    }

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    fn member_added(log: &mut EventLog, member: MemberId, at: Timestamp) {
        let ev = HouseholdEvent::MemberAdded {
            household: HouseholdId::new(),
            member,
            role: HouseholdRole::Partner,
        };
        let env = plan::codec::household::encode(&ev, EventId::new(), at, at, actor());
        log.append(env).unwrap();
    }

    fn member_deceased(log: &mut EventLog, member: MemberId, at: Timestamp) {
        let ev = HouseholdEvent::MemberDeceased {
            household: HouseholdId::new(),
            member,
            wealth_at_death: Currency::<USD>::new(rust_decimal::Decimal::ZERO),
        };
        let env = plan::codec::household::encode(&ev, EventId::new(), at, at, actor());
        log.append(env).unwrap();
    }

    #[test]
    fn empty_log_has_no_death() {
        let log = EventLog::in_memory();
        assert_eq!(last_death(&log), None);
    }

    #[test]
    fn log_with_no_deaths_has_no_death() {
        let mut log = EventLog::in_memory();
        member_added(&mut log, MemberId::from_path_local(0, 1), ts(2030));
        assert_eq!(last_death(&log), None);
    }

    #[test]
    fn two_deaths_returns_the_last() {
        let mut log = EventLog::in_memory();
        let first = MemberId::from_path_local(0, 1);
        let last = MemberId::from_path_local(0, 2);
        member_deceased(&mut log, first, ts(2040));
        member_deceased(&mut log, last, ts(2050));
        assert_eq!(last_death(&log), Some((ts(2050), last)));
    }

    #[test]
    fn two_deaths_first_death_returns_the_earliest() {
        // ADR 0097: the survivor phase starts the year AFTER the FIRST death.
        let mut log = EventLog::in_memory();
        let first = MemberId::from_path_local(0, 1);
        let last = MemberId::from_path_local(0, 2);
        member_deceased(&mut log, first, ts(2040));
        member_deceased(&mut log, last, ts(2050));
        assert_eq!(first_death(&log), Some((ts(2040), first)));
    }

    #[test]
    fn no_death_has_no_first_death() {
        let log = EventLog::in_memory();
        assert_eq!(first_death(&log), None);
    }

    #[test]
    fn filing_uses_recorded_marriage_not_membership_or_unrelated_death() {
        use tax::us::federal::FilingStatus::{MarriedJoint, QualifyingSurvivingSpouse, Single};
        let mut log = EventLog::in_memory();
        let a = MemberId::from_path_local(0, 1);
        let b = MemberId::from_path_local(0, 2);
        let child = MemberId::from_path_local(0, 3);
        member_added(&mut log, a, ts(2030));
        member_added(&mut log, b, ts(2030));
        assert_eq!(household_filing_status(&log, 2030, false), Single);
        let marriage = HouseholdEvent::MarriageRecorded {
            household: HouseholdId::new(),
            members: (a, b),
        };
        log.append(plan::codec::household::encode(
            &marriage,
            EventId::new(),
            ts(2035),
            ts(2035),
            actor(),
        ))
        .unwrap();
        member_deceased(&mut log, child, ts(2036));
        member_deceased(&mut log, a, ts(2040));
        member_deceased(&mut log, b, ts(2050));
        assert_eq!(household_filing_status(&log, 2034, false), Single);
        for year in [2035, 2036, 2039, 2040] {
            assert_eq!(household_filing_status(&log, year, false), MarriedJoint);
        }
        assert_eq!(household_filing_status(&log, 2041, false), Single);
        assert_eq!(
            household_filing_status(&log, 2042, true),
            QualifyingSurvivingSpouse
        );
        assert_eq!(household_filing_status(&log, 2043, true), Single);
        assert_eq!(household_filing_status(&log, 2050, false), Single);

        let mut single = EventLog::in_memory();
        member_added(&mut single, a, ts(2030));
        member_deceased(&mut single, a, ts(2040));
        assert_eq!(household_filing_status(&single, 2040, false), Single);
        assert_eq!(household_filing_status(&single, 2041, true), Single);
    }
}
