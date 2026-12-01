//! Property tests: the task-file (de)serializer is a faithful round-trip, the
//! ready/blocked classification is a clean partition of the open tasks, and cycle
//! detection is sound.

use std::collections::HashSet;

use proptest::prelude::*;

use tk::model::{Dep, DepKind, Kind, Status, Task};
use tk::query::{classify, find_cycle, open_blockers, status_map};

fn status_strat() -> impl Strategy<Value = Status> {
    prop_oneof![
        Just(Status::Open),
        Just(Status::InProgress),
        Just(Status::Closed)
    ]
}

fn kind_strat() -> impl Strategy<Value = Kind> {
    prop_oneof![
        Just(Kind::Task),
        Just(Kind::Bug),
        Just(Kind::Feature),
        Just(Kind::Epic),
        Just(Kind::Chore),
    ]
}

fn depkind_strat() -> impl Strategy<Value = DepKind> {
    prop_oneof![
        Just(DepKind::Blocks),
        Just(DepKind::BlockedBy),
        Just(DepKind::ParentChild),
        Just(DepKind::DiscoveredFrom),
        Just(DepKind::RelatesTo),
    ]
}

prop_compose! {
    fn task_strat()(
        id in "[a-z0-9]{1,8}",
        // titles include the real hazards (quotes, backslashes, colons, spaces),
        // but no raw newlines (single-line scalar).
        title in r#"[a-zA-Z0-9 "'\\:#-]{0,30}"#,
        status in status_strat(),
        kind in kind_strat(),
        priority in 0u8..=4,
        assignee in proptest::option::of("[a-z]{1,8}"),
        created in proptest::option::of("[0-9A-Za-z:.+-]{0,25}"),
        updated in proptest::option::of("[0-9A-Za-z:.+-]{0,25}"),
        closed in proptest::option::of("[0-9A-Za-z:.+-]{0,25}"),
        deps in proptest::collection::vec(
            ("[a-z0-9]{1,8}", depkind_strat()).prop_map(|(on, kind)| Dep { on, kind }),
            0..5,
        ),
        labels in proptest::collection::vec("[a-z0-9]{1,8}", 0..4),
        // bodies include newlines and dashes to exercise stray `---` and multi-line.
        body in r"[a-z0-9 \n#:-]{0,60}",
    ) -> Task {
        Task { id, title, status, kind, priority, assignee, created, updated, closed, deps, labels, body }
    }
}

proptest! {
    /// `parse(serialize(t)) == t` for arbitrary tasks.
    #[test]
    fn frontmatter_round_trips(t in task_strat()) {
        let s = t.to_file_string();
        let back = Task::from_file_string(&s)
            .map_err(|e| TestCaseError::fail(format!("parse failed: {e} for:\n{s}")))?;
        prop_assert_eq!(back, t);
    }
}

prop_compose! {
    /// A set of tasks with unique ids (`t0..t{n-1}`), each possibly depending on
    /// other indices (or a missing id), so the dependency graph is exercised.
    fn task_set()(n in 1usize..12)(
        statuses in proptest::collection::vec(status_strat(), n..=n),
        // each task: a list of (target_index_or_missing, kind)
        edges in proptest::collection::vec(
            proptest::collection::vec((0usize..14, depkind_strat()), 0..4),
            n..=n,
        ),
        n in Just(n),
    ) -> Vec<Task> {
        (0..n).map(|i| {
            let mut t = Task::new(format!("t{i}"), "x", Kind::Task, 2);
            t.status = statuses[i];
            t.deps = edges[i].iter().map(|(j, kind)| Dep {
                // indices >= n point at a missing id (dangling), exercising that path
                on: format!("t{j}"),
                kind: *kind,
            }).collect();
            t
        }).collect()
    }
}

proptest! {
    /// ready / blocked partition the OPEN tasks exactly: disjoint, and their union is
    /// precisely the set of open tasks. Each verdict matches the status-aware rule.
    #[test]
    fn ready_blocked_partition_open(tasks in task_set()) {
        let smap = status_map(&tasks);
        let c = classify(&tasks);
        let ready: HashSet<&str> = c.ready.iter().map(|t| t.id.as_str()).collect();
        let blocked: HashSet<&str> = c.blocked.iter().map(|t| t.id.as_str()).collect();
        let open: HashSet<&str> = tasks.iter()
            .filter(|t| t.status == Status::Open)
            .map(|t| t.id.as_str()).collect();

        prop_assert!(ready.is_disjoint(&blocked), "ready and blocked must be disjoint");
        let union: HashSet<&str> = ready.union(&blocked).copied().collect();
        prop_assert_eq!(union, open.clone(), "ready ∪ blocked == open tasks");

        for t in &c.ready {
            prop_assert_eq!(t.status, Status::Open);
            prop_assert!(open_blockers(t, &smap).is_empty(), "ready => no open blockers");
        }
        for t in &c.blocked {
            prop_assert_eq!(t.status, Status::Open);
            prop_assert!(!open_blockers(t, &smap).is_empty(), "blocked => some open blocker");
        }
    }
}

proptest! {
    /// If `find_cycle` reports a cycle, it is a real cycle: consecutive ids are
    /// connected by gating edges and the last loops back to the first.
    #[test]
    fn reported_cycles_are_real(tasks in task_set()) {
        if let Some(cycle) = find_cycle(&tasks) {
            prop_assert!(!cycle.is_empty());
            let by_id: std::collections::HashMap<&str, &Task> =
                tasks.iter().map(|t| (t.id.as_str(), t)).collect();
            for k in 0..cycle.len() {
                let from = &cycle[k];
                let to = &cycle[(k + 1) % cycle.len()];
                let t = by_id.get(from.as_str()).expect("cycle node exists");
                prop_assert!(
                    t.gating_deps().any(|on| on == to),
                    "edge {}->{} must exist in the gating graph", from, to
                );
            }
        }
    }
}

/// A strictly increasing-edge graph (i -> j only when j > i) is acyclic.
#[test]
fn dag_has_no_cycle() {
    let tasks: Vec<Task> = (0..6)
        .map(|i| {
            let mut t = Task::new(format!("t{i}"), "x", Kind::Task, 2);
            if i + 1 < 6 {
                t.deps.push(Dep {
                    on: format!("t{}", i + 1),
                    kind: DepKind::Blocks,
                });
            }
            t
        })
        .collect();
    assert!(find_cycle(&tasks).is_none());
}

/// A deliberate 3-cycle is detected.
#[test]
fn three_cycle_is_detected() {
    let tasks: Vec<Task> = (0..3)
        .map(|i| {
            let mut t = Task::new(format!("t{i}"), "x", Kind::Task, 2);
            t.deps.push(Dep {
                on: format!("t{}", (i + 1) % 3),
                kind: DepKind::Blocks,
            });
            t
        })
        .collect();
    let cycle = find_cycle(&tasks).expect("cycle present");
    assert_eq!(cycle.len(), 3);
}
