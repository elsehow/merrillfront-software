//! ADR 0069 Phase-0 gate: collision-free, non-sequential ids. The mechanism is two
//! layered guarantees:
//!   - *within a machine*: every `tk new` regenerates on any local clash under the
//!     lock, so generated ids are never reused (deterministic — tested directly);
//!   - *across branches/worktrees* (files invisible to each other): collision
//!     resistance rests on entropy. 6 Crockford-base32 chars = 32^6 ≈ 1.07e9 ids.

use std::collections::HashSet;
use std::thread;

use tk::model::Kind;
use tk::{Store, ops};

const NOW: &str = "2026-06-09T00:00:00Z";
const ALPHABET: &str = "0123456789abcdefghjkmnpqrstvwxyz";

#[test]
fn concurrent_creates_in_one_store_are_unique() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().to_path_buf();
    Store::init(&path).unwrap();

    let n = 16;
    let handles: Vec<_> = (0..n)
        .map(|_| {
            let p = path.clone();
            thread::spawn(move || {
                let s = Store::open(&p);
                ops::create(&s, "t", Kind::Task, 2, vec![], None, NOW).unwrap()
            })
        })
        .collect();
    let ids: Vec<String> = handles.into_iter().map(|h| h.join().unwrap()).collect();

    let uniq: HashSet<&String> = ids.iter().collect();
    assert_eq!(
        uniq.len(),
        n,
        "all {n} concurrently-created ids must be unique"
    );

    let store = Store::open(&path);
    assert_eq!(store.load_all().unwrap().len(), n, "one file per task");
}

#[test]
fn ids_are_six_char_base32() {
    let dir = tempfile::tempdir().unwrap();
    let store = Store::init(dir.path()).unwrap();
    let id = ops::create(&store, "t", Kind::Task, 2, vec![], None, NOW).unwrap();
    assert_eq!(id.len(), 6, "id is 6 chars");
    assert!(
        id.chars().all(|c| ALPHABET.contains(c)),
        "id `{id}` uses only the unambiguous Crockford-base32 alphabet (non-sequential)"
    );
}

#[test]
fn separate_branches_do_not_collide() {
    // Model two `tk new` runs on separate branches: two independent stores that
    // cannot see each other's files. Within each, ids are unique (regenerate-on-
    // clash); across them, disjointness rests on entropy. 64+64 ids over 1.07e9
    // give a collision probability ≈ C(128,2)/1.07e9 ≈ 7.6e-6 — far below ambient
    // CI flakiness, and the assertion documents the guarantee.
    let mk = || {
        let dir = tempfile::tempdir().unwrap();
        let store = Store::init(dir.path()).unwrap();
        let ids: HashSet<String> = (0..64)
            .map(|_| ops::create(&store, "t", Kind::Task, 2, vec![], None, NOW).unwrap())
            .collect();
        (dir, ids) // keep dir alive
    };
    let (_a, branch_a) = mk();
    let (_b, branch_b) = mk();
    assert_eq!(branch_a.len(), 64);
    assert_eq!(branch_b.len(), 64);
    assert!(
        branch_a.is_disjoint(&branch_b),
        "ids generated on separate branches must not collide"
    );
}
