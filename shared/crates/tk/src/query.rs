//! Readiness queries — the load-bearing logic, and the precise place minibeads was
//! wrong (its readiness was *presence*-based: a `blocks` edge blocked forever, even
//! after the blocker closed). Here readiness is **status-based**:
//!
//!   a task is READY  iff it is `open` AND every gating (`blocks`/`blocked-by`)
//!                    dependency is *terminal* (closed);
//!   a task is BLOCKED iff it is `open` AND some gating dependency is non-terminal.
//!
//! Closing a blocker therefore uncovers its dependents on the next query (no edge
//! pruning needed) — pinned by the `close_blocker_uncovers_dependent` regression
//! test. Readiness is **direct** (a task's own blockers' statuses only), matching
//! bd; transitive blocking emerges because an open blocker is itself non-terminal.
//! `in_progress`/`closed` tasks are neither ready nor blocked (a deliberate, cleaner
//! divergence from bd, which folds `in_progress` into ready/blocked).

use std::collections::HashMap;

use crate::model::{Status, Task};

/// id → status, over a task slice.
pub fn status_map(tasks: &[Task]) -> HashMap<&str, Status> {
    tasks.iter().map(|t| (t.id.as_str(), t.status)).collect()
}

/// The gating deps of `task` that are *not yet satisfied* (blocker open/in_progress,
/// or — conservatively — missing from the corpus).
pub fn open_blockers<'a>(task: &'a Task, smap: &HashMap<&str, Status>) -> Vec<&'a str> {
    task.gating_deps()
        .filter(|on| smap.get(on).is_none_or(|s| !s.is_terminal()))
        .collect()
}

/// Is this task ready to claim? (`open` and no unsatisfied gating dep.)
pub fn is_ready(task: &Task, smap: &HashMap<&str, Status>) -> bool {
    task.status == Status::Open && open_blockers(task, smap).is_empty()
}

/// A dangling gating dependency: an `open` task points at a blocker id that is not
/// present in the corpus. Conservatively treated as *blocking* (we cannot prove the
/// prerequisite is done), and surfaced as a warning rather than silently readying.
#[derive(Debug, PartialEq, Eq)]
pub struct Dangling<'a> {
    pub task: &'a str,
    pub missing: &'a str,
}

/// Partition the open tasks into ready / blocked, and collect dangling-dep warnings.
pub struct Classified<'a> {
    pub ready: Vec<&'a Task>,
    pub blocked: Vec<&'a Task>,
    pub dangling: Vec<Dangling<'a>>,
}

pub fn classify(tasks: &[Task]) -> Classified<'_> {
    let smap = status_map(tasks);
    let mut ready = Vec::new();
    let mut blocked = Vec::new();
    let mut dangling = Vec::new();
    for t in tasks {
        if t.status != Status::Open {
            continue;
        }
        let blockers = open_blockers(t, &smap);
        if blockers.is_empty() {
            ready.push(t);
        } else {
            blocked.push(t);
        }
        for on in t.gating_deps() {
            if !smap.contains_key(on) {
                dangling.push(Dangling {
                    task: &t.id,
                    missing: on,
                });
            }
        }
    }
    Classified {
        ready,
        blocked,
        dangling,
    }
}

/// Annotate the `deps:` block of a task's serialized file string with each
/// blocker's resolved status, for `tk show`. Purely presentational — the on-disk
/// form (`Task::to_file_string`) is left untouched, so the round-trip is unaffected
/// and a re-read of the *file* (not this output) still parses.
///
/// Each dep line `  <on>: <kind>` gains a trailing `[<status>]` (`[missing]` if the
/// blocker isn't in the corpus), and a gating (`blocks`/`blocked-by`) edge whose
/// blocker is terminal also gains a `✓` — it's satisfied and no longer gates
/// readiness, which is exactly the stale-edge signal a reader couldn't see before.
/// Only the `deps:` block inside the frontmatter is touched; an identical-looking
/// line in the body is left alone.
pub fn annotate_deps(file_string: &str, tasks: &[Task]) -> String {
    let smap = status_map(tasks);
    let mut out = String::with_capacity(file_string.len() + 32);
    let mut fences = 0; // count of `---` fence lines seen
    let mut in_deps = false;
    for line in file_string.split_inclusive('\n') {
        let trimmed = line.strip_suffix('\n').unwrap_or(line);
        if trimmed == "---" {
            fences += 1;
            in_deps = false;
            out.push_str(line);
            continue;
        }
        // Only the deps block inside the frontmatter (between the first two fences).
        if fences == 1 {
            if trimmed == "deps:" {
                in_deps = true;
                out.push_str(line);
                continue;
            }
            if in_deps {
                if let Some((on, kind)) = trimmed
                    .strip_prefix("  ")
                    .and_then(|e| e.split_once(':'))
                    .map(|(on, kind)| (on.trim(), kind.trim()))
                {
                    let status = smap.get(on).map(|s| s.as_str()).unwrap_or("missing");
                    let gating = matches!(kind, "blocks" | "blocked-by");
                    let satisfied = gating && smap.get(on).is_some_and(|s| s.is_terminal());
                    let mark = if satisfied { " ✓" } else { "" };
                    out.push_str(&format!("  {on}: {kind} [{status}]{mark}\n"));
                    continue;
                }
                in_deps = false;
            }
        }
        out.push_str(line);
    }
    out
}

/// Render the dependency tree rooted at `id` (all dep kinds, recursively), with a
/// cycle guard so a malformed cyclic graph cannot loop forever. Each line is
/// `"<indent><id> [status] (<kind from parent>)"`.
pub fn dep_tree_lines(tasks: &[Task], id: &str) -> Vec<String> {
    let by_id: HashMap<&str, &Task> = tasks.iter().map(|t| (t.id.as_str(), t)).collect();
    let mut out = Vec::new();
    let mut stack = Vec::new();
    walk(&by_id, id, None, 0, &mut stack, &mut out);
    out
}

fn walk(
    by_id: &HashMap<&str, &Task>,
    id: &str,
    via: Option<&str>,
    depth: usize,
    stack: &mut Vec<String>,
    out: &mut Vec<String>,
) {
    let indent = "  ".repeat(depth);
    let suffix = via.map(|k| format!(" ({k})")).unwrap_or_default();
    if stack.iter().any(|s| s == id) {
        out.push(format!("{indent}{id} [cycle]{suffix}"));
        return;
    }
    match by_id.get(id) {
        Some(t) => out.push(format!("{indent}{id} [{}]{suffix}", t.status.as_str())),
        None => {
            out.push(format!("{indent}{id} [missing]{suffix}"));
            return;
        }
    }
    stack.push(id.to_string());
    if let Some(t) = by_id.get(id) {
        for d in &t.deps {
            walk(by_id, &d.on, Some(d.kind.as_str()), depth + 1, stack, out);
        }
    }
    stack.pop();
}

/// Find a cycle in the *gating* dependency graph, if one exists, returning the ids
/// on the cycle. Used to refuse `tk dep add` edges that would create a cycle, and
/// pinned by a property test.
pub fn find_cycle(tasks: &[Task]) -> Option<Vec<String>> {
    let adj: HashMap<&str, Vec<&str>> = tasks
        .iter()
        .map(|t| (t.id.as_str(), t.gating_deps().collect()))
        .collect();

    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        Visiting,
        Done,
    }
    let mut mark: HashMap<&str, Mark> = HashMap::new();

    fn dfs<'a>(
        node: &'a str,
        adj: &HashMap<&'a str, Vec<&'a str>>,
        mark: &mut HashMap<&'a str, Mark>,
        path: &mut Vec<&'a str>,
    ) -> Option<Vec<String>> {
        mark.insert(node, Mark::Visiting);
        path.push(node);
        for &next in adj.get(node).into_iter().flatten() {
            match mark.get(next) {
                Some(Mark::Visiting) => {
                    // back-edge: extract the cycle from the path
                    let start = path.iter().position(|&n| n == next).unwrap_or(0);
                    return Some(path[start..].iter().map(|s| s.to_string()).collect());
                }
                Some(Mark::Done) => {}
                None => {
                    if adj.contains_key(next) {
                        if let Some(c) = dfs(next, adj, mark, path) {
                            return Some(c);
                        }
                    }
                }
            }
        }
        path.pop();
        mark.insert(node, Mark::Done);
        None
    }

    let nodes: Vec<&str> = adj.keys().copied().collect();
    for node in nodes {
        if !mark.contains_key(node) {
            let mut path = Vec::new();
            if let Some(c) = dfs(node, &adj, &mut mark, &mut path) {
                return Some(c);
            }
        }
    }
    None
}
