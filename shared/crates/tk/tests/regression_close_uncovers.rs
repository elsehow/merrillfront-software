//! The named minibeads regression (ADR 0069 Change 1).
//!
//! minibeads' readiness was *presence*-based: a `blocks` edge blocked a dependent
//! forever, even after the blocker closed (`has_blocking_dependencies` never looked
//! at the blocker's status; `close` never pruned dependents). On the real corpus
//! that was `bd ready` 65 vs `mb ready` 49 — it hid live top-of-queue work.
//!
//! This pins the transition minibeads' tests never covered: create blocker +
//! dependent, the dependent is BLOCKED while the blocker is open, and closing the
//! blocker makes the dependent READY on the very next query (no edge pruning).

use tk::model::{DepKind, Kind};
use tk::query::{classify, is_ready, status_map};
use tk::{Store, ops};

const NOW: &str = "2026-06-09T00:00:00Z";

fn ids<'a>(tasks: &'a [&'a tk::Task]) -> Vec<&'a str> {
    tasks.iter().map(|t| t.id.as_str()).collect()
}

#[test]
fn closing_a_blocker_uncovers_its_dependent() {
    let dir = tempfile::tempdir().unwrap();
    let store = Store::init(dir.path()).unwrap();

    // Create blocker B and dependent D, with D --blocks--> B (D is gated by B).
    let blocker = ops::create(&store, "the blocker", Kind::Task, 1, vec![], None, NOW).unwrap();
    let dependent = ops::create(&store, "the dependent", Kind::Task, 1, vec![], None, NOW).unwrap();
    ops::dep_add(&store, &dependent, &blocker, DepKind::Blocks, NOW).unwrap();

    // While the blocker is OPEN, the dependent is blocked, not ready.
    let tasks = store.load_all().unwrap();
    let c = classify(&tasks);
    assert!(
        ids(&c.ready).contains(&blocker.as_str()),
        "the blocker itself has no blockers, so it is ready"
    );
    assert!(
        ids(&c.blocked).contains(&dependent.as_str()),
        "dependent must be BLOCKED while its blocker is open"
    );
    assert!(
        !ids(&c.ready).contains(&dependent.as_str()),
        "dependent must NOT be ready while its blocker is open"
    );

    // Close the blocker — terminal.
    ops::close(&store, &blocker, Some("done"), NOW).unwrap();

    // The dependent is now READY on the next query, with NO edge pruning. This is
    // the exact transition minibeads got wrong.
    let tasks = store.load_all().unwrap();
    let c = classify(&tasks);
    assert!(
        ids(&c.ready).contains(&dependent.as_str()),
        "closing the blocker MUST uncover the dependent (it is now ready)"
    );
    assert!(
        !ids(&c.blocked).contains(&dependent.as_str()),
        "dependent must no longer be blocked"
    );

    // The dependency edge is still recorded (we did not delete it; readiness is
    // derived from the blocker's *status*).
    let d = store.get(&dependent).unwrap();
    assert_eq!(d.deps.len(), 1, "edge is retained, not pruned");
    let smap = status_map(&tasks);
    assert!(is_ready(&d, &smap));
}

#[test]
fn multi_level_chain_uncovers_one_level_at_a_time() {
    // A -> B -> C (A blocks B blocks C... encoded as C dep B, B dep A).
    let dir = tempfile::tempdir().unwrap();
    let store = Store::init(dir.path()).unwrap();
    let a = ops::create(&store, "A", Kind::Task, 1, vec![], None, NOW).unwrap();
    let b = ops::create(&store, "B", Kind::Task, 1, vec![], None, NOW).unwrap();
    let c = ops::create(&store, "C", Kind::Task, 1, vec![], None, NOW).unwrap();
    ops::dep_add(&store, &b, &a, DepKind::Blocks, NOW).unwrap();
    ops::dep_add(&store, &c, &b, DepKind::Blocks, NOW).unwrap();

    let ready0 = ids_owned(classify(&store.load_all().unwrap()).ready);
    assert_eq!(ready0, vec![a.clone()], "only A is ready initially");

    ops::close(&store, &a, None, NOW).unwrap();
    let ready1 = ids_owned(classify(&store.load_all().unwrap()).ready);
    assert_eq!(ready1, vec![b.clone()], "closing A uncovers B (not yet C)");

    ops::close(&store, &b, None, NOW).unwrap();
    let ready2 = ids_owned(classify(&store.load_all().unwrap()).ready);
    assert_eq!(ready2, vec![c.clone()], "closing B uncovers C");
}

fn ids_owned(tasks: Vec<&tk::Task>) -> Vec<String> {
    let mut v: Vec<String> = tasks.iter().map(|t| t.id.clone()).collect();
    v.sort();
    v
}
