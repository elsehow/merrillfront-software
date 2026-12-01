//! Member-derived simulation horizon (merrillfront-p49).
//!
//! Anchors at the plan's evaluation epoch and runs until the YOUNGEST
//! household member would reach the mortality table's forced-death age,
//! so no path is truncated before its last-adult death. Children are
//! Birthed but not members, so they don't extend the horizon.

use crate::household_state::HouseholdSnapshot;
use crate::mortality::MortalitySampler;
use cashflow::schedule::YearMonth;
use domain::sex::Sex;
use domain::time::{Date, TimeRange, Timestamp};
use events::EventLog;

/// One year past the StatCan table's forced-death age (q_110 = 1.0).
/// Drift-checked against the loaded table in tests.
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

/// The household's **expected remaining lifespan** in months from the plan
/// epoch — the spending-planning horizon TPAW amortizes its discretionary
/// bucket over (ADR 0081 Decision 1), decoupled from the sim's forced-death
/// horizon ([`MAX_MODELED_AGE_YEARS`]).
///
/// Computed as the expected month of last-survivor death:
///
///   `E[months] = Σ_{k≥1} P(at least one adult alive at epoch + k)`
///
/// where the household's joint survival is `1 − Π_m (1 − S_m(k))` and `S_m` is
/// each adult's conditional survival from the StatCan table the sim already
/// loads (same machinery the annuity prices with). Path-independent and
/// parameter-free: no hand-picked plan-to age, no survival-weighting of the
/// spending path — just the right fixed horizon. `cap_months` bounds the sum at
/// the sim horizon. Returns `None` when no members / no dob+sex are available
/// (callers fall back to the full horizon).
pub fn expected_lifespan_months(
    log: &EventLog,
    sampler: &MortalitySampler,
    cap_months: u32,
) -> Option<u32> {
    let snap = HouseholdSnapshot::from_log(log).ok()?;
    let start_at = log.iter().next().map(|env| env.occurred_at)?;
    let start_ym = YearMonth::from_date(start_at.date());
    let multiplier = sampler.household_select_multiplier();
    let members: Vec<(Sex, Date)> = snap
        .sorted_alive_member_ids()
        .into_iter()
        .filter_map(|id| Some((snap.sex_of(id)?, snap.dob_of(id)?)))
        .collect();
    if members.is_empty() {
        return None;
    }
    // Joint survival is monotone-decreasing, so once it is negligible every
    // later term is too — stop accumulating (matches the annuity pricing sum's
    // `< 1e-6` cutoff).
    let mut expected = 0.0_f64;
    for k in 1..=cap_months {
        let target = start_ym.add_months(k as usize);
        let p_all_dead: f64 = members
            .iter()
            .map(|(sex, dob)| {
                1.0 - sampler.conditional_survival(*sex, *dob, start_at, target, multiplier)
            })
            .product();
        let p_at_least_one_alive = 1.0 - p_all_dead;
        if p_at_least_one_alive < 1e-6 {
            break;
        }
        expected += p_at_least_one_alive;
    }
    Some(expected.round() as u32)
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
    use crate::mortality::{MortalitySampler, MortalityTable};
    use domain::id::{EventId, HouseholdId, MemberId};
    use domain::sex::Sex;
    use events::{Actor, EventLog, SamplerId, SystemActor};
    use plan::{HouseholdEvent, PersonEvent, build_event, build_person_event};

    /// ADR 0081 D1: the household's expected lifespan is positive and well below
    /// the forced-death (sim) horizon — that gap is precisely the over-reservation
    /// the spending-horizon decoupling removes.
    #[test]
    fn expected_lifespan_below_forced_death_horizon() {
        let log = two_adult_log();
        let sampler = MortalitySampler::load_default(SamplerId("test-lifespan".into()))
            .expect("load default sampler");
        let forced_death = horizon_from_log(&log).len_months; // youngest dob + 111y
        let h = expected_lifespan_months(&log, &sampler, forced_death)
            .expect("expected lifespan for a two-adult household");
        assert!(h > 0, "expected lifespan must be positive");
        assert!(
            h < forced_death,
            "expected lifespan {h} must be below forced-death horizon {forced_death}"
        );
        // Adults born 1990/1992 (~age 34-36 at the 2026 eval): the expected
        // last-survivor death is decades out but far short of forced death.
        assert!(
            (360..forced_death).contains(&h),
            "expected lifespan {h} outside the plausible band [360, {forced_death})"
        );
    }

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

    /// Drift-guard: the StatCan table must have REAL q_x = 1.0 data at age 110
    /// (= MAX_MODELED_AGE_YEARS - 1), with genuine (< 1.0) data right up to that
    /// boundary at age 109. The age-109 check is load-bearing: `monthly_hazard_at`
    /// returns 1.0 via `unwrap_or(1.0)` for ages NOT in the table, so asserting
    /// only age-110 == 1.0 would pass even if the table simply had no entry there
    /// — it would NOT catch a future bump of `MAX_MODELED_AGE_YEARS` past the
    /// table's support. The `contains_key` assertion below is the most direct
    /// form of this guard.
    #[test]
    fn max_modeled_age_matches_table_forced_death() {
        let path = MortalitySampler::default_table_path().expect("default table path");
        let table = MortalityTable::load_from_file(&path).expect("load statcan table");
        let forced_death_age = MAX_MODELED_AGE_YEARS - 1;

        // The table must have a REAL entry at the forced-death age (not a fallback).
        assert!(
            table.q_x_for(Sex::Male).contains_key(&forced_death_age),
            "male q_x table must have a real entry at age {forced_death_age} \
             (MAX_MODELED_AGE_YEARS - 1); otherwise the const has been bumped \
             past the table's support"
        );
        assert!(
            table.q_x_for(Sex::Female).contains_key(&forced_death_age),
            "female q_x table must have a real entry at age {forced_death_age} \
             (MAX_MODELED_AGE_YEARS - 1); otherwise the const has been bumped \
             past the table's support"
        );

        // monthly_hazard_at for q_annual=1.0 → 1 - (1-1)^(1/12) = 1.0
        let h_male = table.monthly_hazard_at(Sex::Male, forced_death_age, 2026, 1.0);
        let h_female = table.monthly_hazard_at(Sex::Female, forced_death_age, 2026, 1.0);
        assert!(
            (h_male - 1.0).abs() < 1e-12,
            "male hazard at age {forced_death_age} should be 1.0 (forced death), got {h_male}"
        );
        assert!(
            (h_female - 1.0).abs() < 1e-12,
            "female hazard at age {forced_death_age} should be 1.0 (forced death), got {h_female}"
        );

        // One year below the forced-death age must carry REAL (< 1.0) data — this
        // proves the table has genuine entries right up to the boundary, so a
        // future bump of the const without extending the table fails this test.
        let pre_age = MAX_MODELED_AGE_YEARS - 2;
        let h_male_pre = table.monthly_hazard_at(Sex::Male, pre_age, 2026, 1.0);
        let h_female_pre = table.monthly_hazard_at(Sex::Female, pre_age, 2026, 1.0);
        assert!(
            h_male_pre < 1.0,
            "male hazard at age {pre_age} should be < 1.0 (real data, not fallback), got {h_male_pre}"
        );
        assert!(
            h_female_pre < 1.0,
            "female hazard at age {pre_age} should be < 1.0 (real data, not fallback), got {h_female_pre}"
        );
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
