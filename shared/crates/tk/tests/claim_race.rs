//! ADR 0069 Change-2 gate: an atomic claim. Two concurrent claims of one task in
//! the SAME store resolve to exactly one winner, via the flock.
//!
//! Scope, stated honestly (see `src/lock.rs`): the flock guarantees this for
//! same-machine processes/threads (separate `flock()` calls on the shared lockfile
//! contend). It does NOT cover two agents in two *worktrees* each editing their own
//! copy of `.tk/<id>.md` — that cross-worktree double-claim is arbitrated by
//! FF-push rejection at integration time, not by this lock. This test pins the part
//! the lock actually owns.

use std::thread;

use tk::model::{Kind, Status};
use tk::{Store, ops};

const NOW: &str = "2026-06-09T00:00:00Z";

#[test]
fn exactly_one_concurrent_claim_wins() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().to_path_buf();
    let store = Store::init(&path).unwrap();
    let id = ops::create(&store, "claimable", Kind::Task, 1, vec![], None, NOW).unwrap();

    let n = 8;
    let handles: Vec<_> = (0..n)
        .map(|i| {
            let p = path.clone();
            let id = id.clone();
            thread::spawn(move || {
                let s = Store::open(&p);
                ops::claim(&s, &id, Some(format!("agent{i}")), NOW).map_err(|e| e.to_string())
            })
        })
        .collect();

    let results: Vec<Result<(), String>> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let wins = results.iter().filter(|r| r.is_ok()).count();
    let losses = results.iter().filter(|r| r.is_err()).count();

    assert_eq!(wins, 1, "exactly one concurrent claim must win, got {wins}");
    assert_eq!(
        losses,
        n - 1,
        "the rest must be rejected as already-claimed"
    );

    let t = store.get(&id).unwrap();
    assert_eq!(t.status, Status::InProgress, "task ends in_progress");
    assert!(t.assignee.is_some(), "winner stamped an assignee");
}
