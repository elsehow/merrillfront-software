//! `tk` — a tiny in-repo, file-per-task tracker. The beads replacement from
//! ADR 0069: one markdown file per task, status + dependencies in frontmatter, a
//! status-aware `ready`/`blocked` query derived from the dependency graph, and an
//! flock-guarded atomic claim. No daemon, no database, no sync branch.
//!
//! Library + binary: the binary (`src/main.rs`) is a thin clap CLI over this
//! library, which the integration tests drive directly.

pub mod import;
pub mod lock;
pub mod model;
pub mod ops;
pub mod query;
pub mod store;

pub use model::{Dep, DepKind, Kind, ModelError, Status, Task};
pub use store::{Store, StoreError};

/// The current instant as an RFC3339 UTC string (the timestamp format stamped into
/// task frontmatter). Kept out of the pure ops layer so those stay deterministic.
pub fn now_rfc3339() -> String {
    chrono::Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Secs, true)
}
