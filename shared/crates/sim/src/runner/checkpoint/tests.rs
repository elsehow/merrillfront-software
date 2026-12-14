use super::*;
use crate::Sampler;
use domain::time::Date;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

struct Counter(Arc<AtomicUsize>);
impl Sampler for Counter {
    type PathState = u64;
    fn init_path(&self, _: &SimView<'_>, _: u64) -> u64 {
        self.0.fetch_add(1, Ordering::Relaxed);
        0
    }
    fn sample(
        &self,
        _: &SimView<'_>,
        state: &mut u64,
        t: Timestamp,
        seed: u64,
        counter: &mut u64,
    ) -> Vec<EventEnvelope> {
        *state += 1;
        vec![EventEnvelope {
            id: next_event_id(seed, counter),
            occurred_at: t,
            recorded_at: t,
            actor: Actor::System(SystemActor::Other("checkpoint-test".into())),
            variant: "Fixture::Counter".into(),
            schema_version: 1,
            payload: state.to_le_bytes().to_vec(),
        }]
    }
}
impl CheckpointChain for Counter {
    type Archive = u64;
    fn capture(&self, state: &u64, _: &Context<'_>) -> Result<u64, String> {
        Ok(*state)
    }
    fn restore(&self, state: &u64, _: &Context<'_>) -> Result<u64, String> {
        Ok(*state)
    }
}
fn turns() -> Vec<Timestamp> {
    (1..=3)
        .map(|m| Timestamp::from_date(Date::from_ymd(2026, m, 1).unwrap()))
        .collect()
}
#[test]
fn durable_checkpoint_keeps_event_identity_and_does_not_reinitialize() {
    for turns in [turns(), vec![]] {
        let initializations = Arc::new(AtomicUsize::new(0));
        let runner = MCRunner::new(Counter(initializations.clone()), turns);
        let log = EventLog::in_memory();
        let expected = runner.run_path(&log, 42);
        let mut rewriter = IdentityRewriter;
        let mut session = runner.begin_path_with_rewriter(&log, 42, &mut rewriter);
        let binding = "b".repeat(64);
        loop {
            let saved = session.checkpoint(&binding).unwrap();
            drop(session);
            session = runner
                .restore_path_with_rewriter(saved.bytes(), saved.sha256(), &binding, &mut rewriter)
                .unwrap();
            assert_eq!(session.checkpoint(&binding).unwrap().bytes(), saved.bytes());
            assert_eq!(initializations.load(Ordering::Relaxed), 2);
            if session.is_complete() {
                break;
            }
            session.advance(1).unwrap();
        }
        let actual = session.finish().unwrap().0;
        assert_eq!(
            actual.log.iter().collect::<Vec<_>>(),
            expected.log.iter().collect::<Vec<_>>()
        );
        assert_eq!(actual.portfolio_state, expected.portfolio_state);
        assert_eq!(
            actual.realized_price_level_by_month,
            expected.realized_price_level_by_month
        );
    }
}
#[test]
fn checkpoint_rejects_changed_bytes_binding_runner_and_malformed_boundaries() {
    let runner = MCRunner::new(Counter(Default::default()), turns());
    let mut rewriter = IdentityRewriter;
    let binding = "b".repeat(64);
    let mut session = runner.begin_path_with_rewriter(&EventLog::in_memory(), 42, &mut rewriter);
    session.advance(1).unwrap();
    let saved = session.checkpoint(&binding).unwrap();
    drop(session);
    assert!(
        runner
            .restore_path_with_rewriter(
                saved.bytes(),
                saved.sha256(),
                &"c".repeat(64),
                &mut rewriter
            )
            .is_err()
    );
    let changed = MCRunner::new(Counter(Default::default()), turns()[1..].to_vec());
    assert!(
        changed
            .restore_path_with_rewriter(saved.bytes(), saved.sha256(), &binding, &mut rewriter)
            .is_err()
    );
    let compact = MCRunner::new(Counter(Default::default()), turns()).with_compact_trade_log();
    assert!(
        compact
            .restore_path_with_rewriter(saved.bytes(), saved.sha256(), &binding, &mut rewriter)
            .is_err(),
        "checkpoint must bind the log detail contract"
    );
    let mut changed_bytes = saved.bytes().to_vec();
    changed_bytes.push(b' ');
    assert!(
        runner
            .restore_path_with_rewriter(&changed_bytes, saved.sha256(), &binding, &mut rewriter)
            .is_err()
    );
    let original: serde_json::Value = serde_json::from_slice(saved.bytes()).unwrap();
    for (key, value) in [
        ("schema_version", serde_json::json!(2)),
        ("next", serde_json::json!(50)),
        ("price_level", serde_json::json!(0)),
        ("event_id_counter", serde_json::json!(0)),
    ] {
        let mut bad = original.clone();
        bad[key] = value;
        let bytes = serde_json::to_vec(&bad).unwrap();
        assert!(
            runner
                .restore_path_with_rewriter(&bytes, &digest(&bytes), &binding, &mut rewriter)
                .is_err(),
            "{key}"
        );
    }
}
