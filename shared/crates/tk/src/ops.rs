//! Lock-guarded mutating operations. Every op that edits the store takes the flock
//! (via [`crate::lock::Lock`]) for the whole read-modify-write, so a `claim`/`close`
//! is atomic against another `tk` process on the same machine. Clock-free: the
//! caller passes an RFC3339 `now` string, so ops are deterministic under test.

use crate::lock::Lock;
use crate::model::{Dep, DepKind, Kind, Status, Task};
use crate::query::find_cycle;
use crate::store::{Store, StoreError};

#[derive(Debug, thiserror::Error)]
pub enum OpError {
    #[error(transparent)]
    Store(#[from] StoreError),
    #[error("io error acquiring lock: {0}")]
    Lock(#[from] std::io::Error),
    #[error("task `{0}` is not open (status {1}); cannot claim")]
    NotOpen(String, &'static str),
    #[error("adding dep `{0} -> {1}` would create a cycle: {2}")]
    WouldCycle(String, String, String),
}

type Result<T> = std::result::Result<T, OpError>;

/// Create a new task with a freshly generated, collision-free id. Returns the id.
pub fn create(
    store: &Store,
    title: &str,
    kind: Kind,
    priority: u8,
    deps: Vec<Dep>,
    assignee: Option<String>,
    now: &str,
) -> Result<String> {
    let _lk = Lock::acquire(store.root())?;
    let id = store.gen_id()?;
    let mut t = Task::new(&id, title, kind, priority);
    t.deps = deps;
    t.assignee = assignee;
    t.created = Some(now.to_string());
    t.updated = Some(now.to_string());
    store.insert(&t)?;
    Ok(id)
}

/// Claim a task: `open` → `in_progress`. Fails if it is already claimed/closed —
/// this is the per-machine "exactly one wins" guarantee (see `claim_race` test).
pub fn claim(store: &Store, id: &str, assignee: Option<String>, now: &str) -> Result<()> {
    let _lk = Lock::acquire(store.root())?;
    let mut t = store.get(id)?;
    if t.status != Status::Open {
        return Err(OpError::NotOpen(id.to_string(), t.status.as_str()));
    }
    t.status = Status::InProgress;
    if assignee.is_some() {
        t.assignee = assignee;
    }
    t.updated = Some(now.to_string());
    store.save(&t)?;
    Ok(())
}

/// Close a task (terminal — this is what uncovers dependents on the next query).
pub fn close(store: &Store, id: &str, reason: Option<&str>, now: &str) -> Result<()> {
    let _lk = Lock::acquire(store.root())?;
    let mut t = store.get(id)?;
    t.status = Status::Closed;
    t.closed = Some(now.to_string());
    t.updated = Some(now.to_string());
    if let Some(r) = reason {
        if !r.trim().is_empty() {
            if !t.body.is_empty() && !t.body.ends_with('\n') {
                t.body.push('\n');
            }
            t.body
                .push_str(&format!("\n## Close reason\n\n{}\n", r.trim()));
        }
    }
    store.save(&t)?;
    Ok(())
}

/// Reopen a closed/in-progress task back to `open`.
pub fn reopen(store: &Store, id: &str, now: &str) -> Result<()> {
    let _lk = Lock::acquire(store.root())?;
    let mut t = store.get(id)?;
    t.status = Status::Open;
    t.closed = None;
    t.updated = Some(now.to_string());
    store.save(&t)?;
    Ok(())
}

/// Add a dependency edge `id --(kind)--> on`. Refuses an edge that would introduce
/// a cycle in the gating graph.
pub fn dep_add(store: &Store, id: &str, on: &str, kind: DepKind, now: &str) -> Result<()> {
    let _lk = Lock::acquire(store.root())?;
    let mut t = store.get(id)?;
    if t.deps.iter().any(|d| d.on == on && d.kind == kind) {
        return Ok(()); // idempotent
    }
    t.deps.push(Dep {
        on: on.to_string(),
        kind,
    });
    t.updated = Some(now.to_string());

    // Cycle check on the would-be graph (only gating edges can cycle dangerously).
    if kind.gates() {
        let mut all = store.load_all()?;
        if let Some(slot) = all.iter_mut().find(|x| x.id == id) {
            *slot = t.clone();
        } else {
            all.push(t.clone());
        }
        if let Some(cycle) = find_cycle(&all) {
            if cycle.iter().any(|c| c == id) {
                return Err(OpError::WouldCycle(
                    id.to_string(),
                    on.to_string(),
                    cycle.join(" -> "),
                ));
            }
        }
    }

    store.save(&t)?;
    Ok(())
}

/// Sweep closed tasks into `archive/`. Returns the count swept.
pub fn archive(store: &Store) -> Result<usize> {
    let _lk = Lock::acquire(store.root())?;
    Ok(store.archive_closed()?)
}
