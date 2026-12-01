//! Invented dependency graph: import, classify, serialize and reload.
//! Historical parity evidence remains in the private migration archive.
//! This fixture tests graph semantics without distributing historical tasks.

use std::collections::BTreeSet;

use tk::Store;
use tk::import::import_jsonl;
use tk::model::{DepKind, Kind, Status};
use tk::query::classify;

fn fixture() -> Vec<tk::Task> {
    // Keep the fixture with the test executable: a reused build artifact may
    // outlive the worktree whose CARGO_MANIFEST_DIR it was compiled with.
    import_jsonl(include_str!("fixtures/bd_sample.jsonl")).expect("import fixture")
}

fn id_set<'a>(tasks: &'a [&'a tk::Task]) -> BTreeSet<&'a str> {
    tasks.iter().map(|t| t.id.as_str()).collect()
}

fn expected(ids: &[&str]) -> BTreeSet<String> {
    ids.iter().map(|s| format!("example-{s}")).collect()
}

/// The golden classification, specified by the invented graph.
const READY: &[&str] = &["epic", "start"];
const BLOCKED: &[&str] = &["waiting"];
const IN_PROGRESS: &[&str] = &["active"];

#[test]
fn ready_blocked_match_invented_graph() {
    let tasks = fixture();
    let c = classify(&tasks);

    let ready: BTreeSet<String> = id_set(&c.ready).iter().map(|s| s.to_string()).collect();
    let blocked: BTreeSet<String> = id_set(&c.blocked).iter().map(|s| s.to_string()).collect();

    assert_eq!(
        ready,
        expected(READY),
        "ready set must match the declared graph"
    );
    assert_eq!(
        blocked,
        expected(BLOCKED),
        "blocked set must match the declared graph"
    );
    assert!(
        c.dangling.is_empty(),
        "fixture is self-contained, no dangling deps"
    );

    // in_progress issues appear in neither ready nor blocked.
    for ip in IN_PROGRESS {
        let id = format!("example-{ip}");
        assert!(
            !ready.contains(&id) && !blocked.contains(&id),
            "{id} is in_progress"
        );
    }
}

#[test]
fn ready_blocked_survive_a_round_trip_through_disk() {
    // Import -> write task files -> reload from disk -> classify: the graph must
    // survive (de)serialization, not just the in-memory import.
    let tasks = fixture();
    let dir = tempfile::tempdir().unwrap();
    let store = Store::init(dir.path()).unwrap();
    for t in &tasks {
        store.save(t).unwrap();
    }
    let reloaded = store.load_all().unwrap();
    let c = classify(&reloaded);
    let ready: BTreeSet<String> = id_set(&c.ready).iter().map(|s| s.to_string()).collect();
    let blocked: BTreeSet<String> = id_set(&c.blocked).iter().map(|s| s.to_string()).collect();
    assert_eq!(ready, expected(READY));
    assert_eq!(blocked, expected(BLOCKED));
}

#[test]
fn multi_level_chain_is_preserved() {
    // chain_a --blocks--> chain_b --blocks--> chain_c (all closed), independently invented.
    let tasks = fixture();
    let by_id = |id: &str| tasks.iter().find(|t| t.id == id).cloned();

    let a = by_id("example-chain_a").expect("chain_a present");
    let b = by_id("example-chain_b").expect("chain_b present");
    let c = by_id("example-chain_c").expect("chain_c present");

    assert!(
        a.deps
            .iter()
            .any(|d| d.on == "example-chain_b" && d.kind == DepKind::Blocks),
        "chain_a blocks-dep on chain_b preserved"
    );
    assert!(
        b.deps
            .iter()
            .any(|d| d.on == "example-chain_c" && d.kind == DepKind::Blocks),
        "chain_b blocks-dep on chain_c preserved"
    );
    assert_eq!(c.status, Status::Closed, "chain tail is closed");
}

#[test]
fn field_level_fidelity() {
    // Spot-check non-dependency fields survive import (priority, type, assignee,
    // body sections, the non-gating parent-child edge).
    let tasks = fixture();
    let get = |id: &str| tasks.iter().find(|t| t.id == id).cloned().unwrap();

    let bnu = get("example-active");
    assert_eq!(bnu.kind, Kind::Feature, "issue_type -> kind");
    assert_eq!(bnu.status, Status::InProgress);
    // active carries an open parent-child edge to epic that must survive but must NOT
    // gate readiness (epic linkage).
    assert!(
        bnu.deps
            .iter()
            .any(|d| d.on == "example-epic" && d.kind == DepKind::ParentChild),
        "parent-child epic edge preserved"
    );
    assert!(
        bnu.deps
            .iter()
            .any(|d| d.on == "example-start" && d.kind == DepKind::Blocks),
        "blocks edge preserved"
    );
    // Body assembled from bd prose fields. active carries `design` + `notes` (no
    // `description`), so those sections must be present and ordered.
    assert!(bnu.body.contains("## Design"), "design section present");
    assert!(bnu.body.contains("## Notes"), "notes section present");
    let design_at = bnu.body.find("## Design").unwrap();
    let notes_at = bnu.body.find("## Notes").unwrap();
    assert!(design_at < notes_at, "sections keep their fixed order");
    assert!(bnu.priority <= 4, "priority in range");
}
