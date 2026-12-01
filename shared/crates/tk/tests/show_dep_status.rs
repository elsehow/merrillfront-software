//! `tk show` inline dep-status annotation (task v0dn52).
//!
//! `tk show` renders each `deps:` entry with the blocker's resolved status inline,
//! so a stale blocker edge (an OPEN task still listing a CLOSED `blocks` blocker) is
//! visible at read time — no separate `tk dep tree` run needed. A gating edge whose
//! blocker is terminal additionally gets a `✓` to flag it as satisfied. The on-disk
//! file form (`to_file_string`) is untouched; only the show output is annotated.

use tk::model::{Dep, DepKind, Kind, Status, Task};
use tk::query::annotate_deps;

fn task(id: &str, status: Status, deps: Vec<Dep>) -> Task {
    let mut t = Task::new(id, "x", Kind::Task, 2);
    t.status = status;
    t.deps = deps;
    t
}

fn dep(on: &str, kind: DepKind) -> Dep {
    Dep {
        on: on.to_string(),
        kind,
    }
}

#[test]
fn gating_edge_to_closed_blocker_is_marked_satisfied() {
    // The concrete 2026-06-14 miss: an open task lists a `blocks` edge on a blocker
    // that has since closed. The annotation must show `[closed] ✓`.
    let dependent = task("yz1f", Status::Open, vec![dep("9zk", DepKind::Blocks)]);
    let blocker = task("9zk", Status::Closed, vec![]);
    let out = annotate_deps(&dependent.to_file_string(), &[dependent.clone(), blocker]);
    assert!(
        out.contains("  9zk: blocks [closed] ✓\n"),
        "satisfied gating edge must show [closed] ✓; got:\n{out}"
    );
}

#[test]
fn gating_edge_to_open_blocker_shows_open_without_check() {
    let dependent = task("d", Status::Open, vec![dep("b", DepKind::Blocks)]);
    let blocker = task("b", Status::Open, vec![]);
    let out = annotate_deps(&dependent.to_file_string(), &[dependent.clone(), blocker]);
    assert!(
        out.contains("  b: blocks [open]\n"),
        "still-gating edge shows [open] and no ✓; got:\n{out}"
    );
    assert!(
        !out.contains('✓'),
        "an open blocker is not satisfied:\n{out}"
    );
}

#[test]
fn nongating_edge_to_closed_task_gets_status_but_no_check() {
    // parent-child never gates readiness, so even a closed parent gets no ✓.
    let child = task("c", Status::Open, vec![dep("p", DepKind::ParentChild)]);
    let parent = task("p", Status::Closed, vec![]);
    let out = annotate_deps(&child.to_file_string(), &[child.clone(), parent]);
    assert!(
        out.contains("  p: parent-child [closed]\n"),
        "non-gating edge shows status; got:\n{out}"
    );
    assert!(
        !out.contains('✓'),
        "✓ is reserved for satisfied gating edges:\n{out}"
    );
}

#[test]
fn blocker_absent_from_corpus_renders_missing() {
    let dependent = task("d", Status::Open, vec![dep("ghost", DepKind::Blocks)]);
    let out = annotate_deps(
        &dependent.to_file_string(),
        std::slice::from_ref(&dependent),
    );
    assert!(
        out.contains("  ghost: blocks [missing]\n"),
        "a dangling blocker renders [missing]; got:\n{out}"
    );
    assert!(
        !out.contains('✓'),
        "a missing (non-terminal) blocker is not satisfied:\n{out}"
    );
}

#[test]
fn body_lines_that_look_like_deps_are_left_alone() {
    // A `deps:` / `  x: blocks` pattern in the free-form body must NOT be annotated;
    // only the frontmatter deps block is touched.
    let mut dependent = task("d", Status::Open, vec![dep("b", DepKind::Blocks)]);
    dependent.body = "## Notes\ndeps:\n  b: blocks\nplain prose\n".to_string();
    let blocker = task("b", Status::Closed, vec![]);
    let out = annotate_deps(&dependent.to_file_string(), &[dependent.clone(), blocker]);
    // Frontmatter entry annotated...
    assert!(
        out.contains("  b: blocks [closed] ✓\n"),
        "frontmatter dep is annotated; got:\n{out}"
    );
    // ...but the look-alike body line is verbatim.
    assert!(
        out.contains("\n  b: blocks\nplain prose\n"),
        "body look-alike must be left verbatim; got:\n{out}"
    );
}

#[test]
fn output_is_parseable_back_into_the_same_task() {
    // Annotation is presentational; if there are no deps the show output equals the
    // on-disk form and round-trips. (With deps it intentionally differs.)
    let t = task("solo", Status::Open, vec![]);
    let out = annotate_deps(&t.to_file_string(), std::slice::from_ref(&t));
    assert_eq!(out, t.to_file_string());
    assert_eq!(Task::from_file_string(&out).unwrap(), t);
}
