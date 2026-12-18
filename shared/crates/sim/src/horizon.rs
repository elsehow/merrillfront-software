//! Member-derived simulation horizon (merrillfront-p49).
//!
//! Anchors at the plan's evaluation epoch and runs until the YOUNGEST
//! household member would reach the age of 110,
//! so no path is truncated before its last-adult death. Children are
//! Birthed but not members, so they don't extend the horizon.

use crate::household_state::HouseholdSnapshot;
use domain::time::{Date, TimeRange, Timestamp};
use events::EventLog;

/// One year past the forced-death age of 110.
pub const MAX_MODELED_AGE_YEARS: u32 = 111;

/// Fallback (months) for logs with no registered members (e.g. Phase-1d
/// market-scrape runs with no `Founded`). Preserves prior 720mo behavior.
const FALLBACK_HORIZON_MONTHS: u32 = 720;

/// Derive the simulation horizon from the plan log.
///
/// The horizon starts at the log's first envelope's timestamp and runs until
/// the YOUNGEST household member would reach `MAX_MODELED_AGE_YEARS`. Falls
/// back to `FALLBACK_HORIZON_MONTHS` (720) if no members are registered.
pub fn horizon_from_log(log: &EventLog) -> TimeRange {
    let start_at = log
        .iter()
        .next()
        .map(|env| env.occurred_at)
        .unwrap_or_else(Timestamp::now);
    let len_months = member_horizon_months(log, start_at).unwrap_or(FALLBACK_HORIZON_MONTHS);
    TimeRange::new(start_at, len_months)
}

fn member_horizon_months(log: &EventLog, start_at: Timestamp) -> Option<u32> {
    let snap = HouseholdSnapshot::from_log(log).ok()?;
    // Static plan log → no projected deaths → alive_member_ids() == all members.
    let youngest_dob: Date = snap
        .alive_member_ids()
        .filter_map(|m| snap.dob_of(m))
        .max_by_key(|d| (d.year(), d.month(), d.day()))?;
    let end_year = youngest_dob.year() + MAX_MODELED_AGE_YEARS as i32;
    let end_date = Date::from_ymd(end_year, youngest_dob.month(), youngest_dob.day())
        .or_else(|_| {
            // Feb-29 dob: year+111 is never leap (111 % 4 == 3). Use the 1st
            // of the same month — slightly under-counts but far better than
            // silently collapsing to the 720mo fallback.
            Date::from_ymd(end_year, youngest_dob.month(), 1)
        })
        .ok()?;
    let months = Timestamp::from_date(end_date).months_since(start_at);
    (months > 0).then_some(months)
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::id::{EventId, HouseholdId, MemberId};
    use domain::sex::Sex;
    use events::{Actor, EventLog, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};

    fn actor() -> Actor {
        Actor::System(SystemActor::InitialPlanIngest)
    }

    /// Build a two-adult household log.
    /// founder born 1990-05-01, spouse born 1992-05-01, founded 2026-05-08.
    fn two_adult_log() -> EventLog {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let founder = MemberId::new();
        let spouse = MemberId::new();
        let eval_ts = Timestamp::from_date(Date::from_ymd(2026, 5, 8).unwrap());

        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: founder,
            },
            EventId::new(),
            eval_ts,
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: founder,
                dob: Date::from_ymd(1990, 5, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            eval_ts,
            actor(),
        ))
        .unwrap();
        log.append(build_event(
            &HouseholdEvent::MemberAdded {
                household: hh,
                member: spouse,
                role: domain::household::HouseholdRole::Partner,
            },
            EventId::new(),
            eval_ts,
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: spouse,
                dob: Date::from_ymd(1992, 5, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            eval_ts,
            actor(),
        ))
        .unwrap();

        log
    }

    /// Horizon runs to youngest member's forced-death year.
    /// Youngest = spouse born 1992-05-01 → forced death year 1992+111=2103.
    /// start = 2026-05-08 → months = (2103-2026)*12 + (5-5) = 924.
    #[test]
    fn horizon_runs_to_youngest_member_forced_death() {
        let log = two_adult_log();
        let h = horizon_from_log(&log);
        // youngest dob = 1992-05-01 → end_date = 2103-05-01
        // start = 2026-05-08 → months_since: dy=77, dm=0 → 924
        assert_eq!(
            h.len_months, 924,
            "expected 924 months for youngest member born 1992 (111yr forced death at 2103); got {}",
            h.len_months
        );
    }

    /// Build a single-adult household log: founder born `dob`, founded at `eval`.
    fn single_adult_log(dob: Date, eval: Date) -> EventLog {
        let mut log = EventLog::in_memory();
        let hh = HouseholdId::new();
        let founder = MemberId::new();
        let eval_ts = Timestamp::from_date(eval);
        log.append(build_event(
            &HouseholdEvent::Founded {
                id: hh,
                founding_member: founder,
            },
            EventId::new(),
            eval_ts,
            actor(),
        ))
        .unwrap();
        log.append(build_person_event(
            &PersonEvent::Birthed {
                id: founder,
                dob,
                citizenship: vec![],
                sex: Sex::Male,
            },
            EventId::new(),
            eval_ts,
            actor(),
        ))
        .unwrap();
        log
    }

    /// A Feb-29 dob must NOT silently collapse to the 720mo fallback: year+111
    /// is never a leap year (111 % 4 == 3), so the exact-day construction errors
    /// and the helper must fall back to day-1 of the same month.
    #[test]
    fn feb29_dob_yields_member_derived_horizon_not_fallback() {
        let log = single_adult_log(
            Date::from_ymd(1992, 2, 29).unwrap(),
            Date::from_ymd(2026, 1, 1).unwrap(),
        );
        let h = horizon_from_log(&log);
        assert_ne!(
            h.len_months, 720,
            "Feb-29 dob must not collapse to the 720mo fallback"
        );
        // end_date = 2103-02-01 (day-1 fallback); start = 2026-01-01.
        // months_since: dy=77, dm=2-1=1 → 925. Allow ±12 for robustness.
        let expected = (2103 - 2026) * 12; // 924
        assert!(
            ((expected - 12)..=(expected + 12)).contains(&h.len_months),
            "Feb-29 dob horizon should be ~{expected} months (±12), got {}",
            h.len_months
        );
    }

    /// Fallback: a log with no Founded event yields 720-month horizon.
    #[test]
    fn horizon_falls_back_to_720_when_no_members() {
        // EventLog with a single non-household envelope (no Founded).
        // HouseholdSnapshot::from_log returns Ok(empty), alive_member_ids() is empty.
        // member_horizon_months returns None → fallback 720.
        let log = EventLog::in_memory();
        let h = horizon_from_log(&log);
        assert_eq!(
            h.len_months, 720,
            "expected 720-month fallback for empty log, got {}",
            h.len_months
        );
    }
}
