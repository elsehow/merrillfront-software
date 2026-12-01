//! Integration tests for `EventLog` (JSON-lines storage) + projection invariants.
//!
//! Uses `tempfile::tempdir()` for fs-isolated tests.

use std::fs;
use std::io::Write;

use domain::id::EventId;
use domain::time::{Date, Timestamp};
use events::{Actor, EventEnvelope, EventLog, EventLogError, Projection, SystemActor, project};
use tempfile::tempdir;

// ---------- helpers ----------

fn env_at(date: Date) -> EventEnvelope {
    let t = Timestamp::from_date(date);
    EventEnvelope {
        id: EventId::new(),
        occurred_at: t,
        recorded_at: t,
        actor: Actor::System(SystemActor::InitialPlanIngest),
        variant: "Test::Tick".into(),
        schema_version: 1,
        payload: vec![],
    }
}

fn env_at_with_payload(date: Date, payload: Vec<u8>) -> EventEnvelope {
    let mut e = env_at(date);
    e.payload = payload;
    e
}

/// Synthetic counter projection — drives `project()` against a real
/// fs-backed `EventLog` for the property tests below. Lives here (not in
/// src/) because tests/ integration tests can't see `pub(crate)` items.
struct CounterProjection;

#[derive(Debug, thiserror::Error)]
#[error("counter projection cannot fail")]
struct CounterError;

impl Projection for CounterProjection {
    type State = usize;
    type Error = CounterError;
    fn apply(&self, state: &mut Self::State, _env: &EventEnvelope) -> Result<(), Self::Error> {
        *state += 1;
        Ok(())
    }
}

// ---------- T2.4 unit-shape tests ----------

#[test]
fn open_on_nonexistent_file_creates_empty() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");
    assert!(!path.exists());

    let log = EventLog::open(&path).unwrap();
    assert_eq!(log.len(), 0);
    assert!(log.is_empty());
}

#[test]
fn append_and_iter_roundtrip() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");

    let mut log = EventLog::open(&path).unwrap();
    let e1 = env_at(Date::from_ymd(2026, 1, 1).unwrap());
    let e2 = env_at(Date::from_ymd(2026, 2, 1).unwrap());
    let e3 = env_at(Date::from_ymd(2026, 3, 1).unwrap());

    log.append(e1.clone()).unwrap();
    log.append(e2.clone()).unwrap();
    log.append(e3.clone()).unwrap();

    let collected: Vec<&EventEnvelope> = log.iter().collect();
    assert_eq!(collected, vec![&e1, &e2, &e3]);
    assert_eq!(log.len(), 3);
    assert!(!log.is_empty());
}

#[test]
fn persistence_across_drop_reopen() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");

    let e1 = env_at_with_payload(Date::from_ymd(2026, 1, 1).unwrap(), vec![1, 2, 3]);
    let e2 = env_at_with_payload(Date::from_ymd(2026, 2, 1).unwrap(), vec![4, 5, 6]);

    {
        let mut log = EventLog::open(&path).unwrap();
        log.append(e1.clone()).unwrap();
        log.append(e2.clone()).unwrap();
    } // log dropped — file should still be valid

    let reopened = EventLog::open(&path).unwrap();
    let collected: Vec<&EventEnvelope> = reopened.iter().collect();
    assert_eq!(collected, vec![&e1, &e2]);
}

#[test]
fn iter_until_filters_by_occurred_at() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");

    let mut log = EventLog::open(&path).unwrap();
    let jan = env_at(Date::from_ymd(2026, 1, 1).unwrap());
    let feb = env_at(Date::from_ymd(2026, 2, 1).unwrap());
    let mar = env_at(Date::from_ymd(2026, 3, 1).unwrap());
    log.append(jan.clone()).unwrap();
    log.append(feb.clone()).unwrap();
    log.append(mar.clone()).unwrap();

    let cutoff = Timestamp::from_date(Date::from_ymd(2026, 2, 1).unwrap());
    let kept: Vec<&EventEnvelope> = log.iter_until(cutoff).collect();
    assert_eq!(kept, vec![&jan, &feb]);
}

#[test]
fn iter_until_handles_back_dated_events() {
    // Append a "future" event before a "past" event — events are NOT in
    // occurred_at order. iter_until must still pick up the back-dated past.
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");
    let mut log = EventLog::open(&path).unwrap();

    let future = env_at(Date::from_ymd(2026, 6, 1).unwrap());
    let past = env_at(Date::from_ymd(2026, 1, 1).unwrap());
    log.append(future).unwrap();
    log.append(past.clone()).unwrap();

    let cutoff = Timestamp::from_date(Date::from_ymd(2026, 3, 1).unwrap());
    let kept: Vec<&EventEnvelope> = log.iter_until(cutoff).collect();
    assert_eq!(kept, vec![&past]);
}

#[test]
fn malformed_line_returns_error_with_line_number() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");

    let good = env_at(Date::from_ymd(2026, 1, 1).unwrap());
    let good_json = serde_json::to_string(&good).unwrap();

    // Line 1: good. Line 2: blank (must be skipped). Line 3: malformed.
    let mut f = fs::File::create(&path).unwrap();
    writeln!(f, "{good_json}").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "{{not valid json").unwrap();
    f.sync_all().unwrap();
    drop(f);

    let result = EventLog::open(&path);
    match result {
        Err(EventLogError::MalformedLine { line_number, .. }) => {
            assert_eq!(
                line_number, 3,
                "blank line on line 2 should still be counted in the index"
            );
        }
        other => panic!("expected MalformedLine error, got {other:?}"),
    }
}

#[test]
fn blank_lines_are_skipped() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");

    let e1 = env_at(Date::from_ymd(2026, 1, 1).unwrap());
    let e2 = env_at(Date::from_ymd(2026, 2, 1).unwrap());
    let s1 = serde_json::to_string(&e1).unwrap();
    let s2 = serde_json::to_string(&e2).unwrap();

    let mut f = fs::File::create(&path).unwrap();
    writeln!(f, "{s1}").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "{s2}").unwrap();
    f.sync_all().unwrap();
    drop(f);

    let log = EventLog::open(&path).unwrap();
    assert_eq!(log.len(), 2);
}

#[test]
fn append_writes_one_line_per_event_on_disk() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("log.jsonl");
    let mut log = EventLog::open(&path).unwrap();
    log.append(env_at(Date::from_ymd(2026, 1, 1).unwrap()))
        .unwrap();
    log.append(env_at(Date::from_ymd(2026, 2, 1).unwrap()))
        .unwrap();
    log.append(env_at(Date::from_ymd(2026, 3, 1).unwrap()))
        .unwrap();

    let contents = fs::read_to_string(&path).unwrap();
    let n_nonblank = contents.lines().filter(|l| !l.trim().is_empty()).count();
    assert_eq!(n_nonblank, 3);
}

// ---------- T2.5 property tests ----------

mod prop_tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        // Each case touches the filesystem (sync_all per append), so keep
        // the per-test case count low — invariants here are structural,
        // not statistical. 16 cases is enough to catch off-by-one without
        // running fs syncs by the thousand.
        #![proptest_config(ProptestConfig::with_cases(16))]

        /// Append N events → iter returns N.
        #[test]
        fn append_n_events_iter_returns_n(n in 0usize..50) {
            let dir = tempdir().unwrap();
            let path = dir.path().join("log.jsonl");
            let mut log = EventLog::open(&path).unwrap();
            for i in 0..n {
                let day = (i % 28) as u32 + 1;
                let month = (i / 28) as u32 % 12 + 1;
                log.append(env_at(Date::from_ymd(2026, month, day).unwrap())).unwrap();
            }
            prop_assert_eq!(log.len(), n);
            prop_assert_eq!(log.iter().count(), n);
        }

        /// Persistence: drop + reopen preserves count.
        #[test]
        fn persistence_across_reopen_preserves_count(n in 0usize..50) {
            let dir = tempdir().unwrap();
            let path = dir.path().join("log.jsonl");
            {
                let mut log = EventLog::open(&path).unwrap();
                for i in 0..n {
                    let day = (i % 28) as u32 + 1;
                    let month = (i / 28) as u32 % 12 + 1;
                    log.append(env_at(Date::from_ymd(2026, month, day).unwrap())).unwrap();
                }
            }
            let reopened = EventLog::open(&path).unwrap();
            prop_assert_eq!(reopened.len(), n);
        }

        /// iter_until(t_high) ⊇ iter_until(t_low) when t_low ≤ t_high.
        #[test]
        fn iter_until_t2_superset_of_iter_until_t1_when_t1_le_t2(
            n in 1usize..30,
            t1_day in 1u32..28,
            t2_day in 1u32..28,
        ) {
            let dir = tempdir().unwrap();
            let path = dir.path().join("log.jsonl");
            let mut log = EventLog::open(&path).unwrap();
            for i in 0..n {
                let day = (i % 28) as u32 + 1;
                log.append(env_at(Date::from_ymd(2026, 1, day).unwrap())).unwrap();
            }
            let (low_day, high_day) = if t1_day <= t2_day {
                (t1_day, t2_day)
            } else {
                (t2_day, t1_day)
            };
            let t_low = Timestamp::from_date(Date::from_ymd(2026, 1, low_day).unwrap());
            let t_high = Timestamp::from_date(Date::from_ymd(2026, 1, high_day).unwrap());
            let low_ids: Vec<_> = log.iter_until(t_low).map(|e| e.id).collect();
            let high_ids: Vec<_> = log.iter_until(t_high).map(|e| e.id).collect();
            for id in &low_ids {
                prop_assert!(
                    high_ids.contains(id),
                    "iter_until(t_high) should be a superset of iter_until(t_low) when t_low <= t_high"
                );
            }
        }

        /// Empty log → any projection returns State::default().
        #[test]
        fn empty_log_projects_to_default(_seed in any::<u8>()) {
            let dir = tempdir().unwrap();
            let path = dir.path().join("log.jsonl");
            let log = EventLog::open(&path).unwrap();
            let state = project(&log, &CounterProjection, None).unwrap();
            prop_assert_eq!(state, 0);
        }

        /// project() on a real fs-backed log of N events returns N.
        #[test]
        fn append_n_then_project_returns_n(n in 0usize..30) {
            let dir = tempdir().unwrap();
            let path = dir.path().join("log.jsonl");
            let mut log = EventLog::open(&path).unwrap();
            for i in 0..n {
                let day = (i % 28) as u32 + 1;
                let month = (i / 28) as u32 % 12 + 1;
                log.append(env_at(Date::from_ymd(2026, month, day).unwrap())).unwrap();
            }
            let state = project(&log, &CounterProjection, None).unwrap();
            prop_assert_eq!(state, n);
        }
    }
}
