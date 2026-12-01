//! Atomic local claim lock (ADR 0069 Change 2).
//!
//! A "claim" is a `status:` edit to a task file. Two `tk` processes in the *same*
//! worktree could race on the same file, so every mutating op takes an **flock** on
//! a single shared lockfile before read-modify-write. Because all worktrees of one
//! clone share one `.git` *common dir* on one machine, the lockfile lives there
//! (`<git-common-dir>/tk.lock`) — so the lock also serializes mutations issued from
//! different worktrees on the same machine.
//!
//! Scope, stated honestly: the flock gives **same-machine** mutual exclusion. It
//! does *not* prevent two agents in two worktrees from each claiming their own copy
//! of `.tk/<id>.md` (those are different files); that cross-worktree double-claim is
//! arbitrated at integration time by **FF-push rejection** (the loser rebases and
//! sees the claim), exactly as `tools/land` already works. The lock makes the
//! local critical section atomic; FF-push is the cross-worktree/cross-machine
//! arbiter. (See `claim_race` test for the part the lock *does* guarantee.)

use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Held lock guard. Releases the flock when dropped.
pub struct Lock {
    _file: File,
    path: PathBuf,
}

impl Lock {
    /// Acquire the exclusive lock for the store rooted at `tasks_dir`. Blocks until
    /// the lock is available.
    pub fn acquire(tasks_dir: &Path) -> io::Result<Lock> {
        let path = lock_path_for(tasks_dir);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        let file = File::create(&path)?;
        flock_exclusive(&file)?;
        Ok(Lock { _file: file, path })
    }

    /// The resolved (absolute) lockfile path. Exposed so tests can assert it is
    /// cwd-independent.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for Lock {
    fn drop(&mut self) {
        // flock is released automatically when the file descriptor closes; no
        // explicit unlock needed. (The lockfile itself is left in place — it is a
        // stable rendezvous point, not state.)
    }
}

/// Resolve the lockfile path for a store rooted at `tasks_dir`.
///
/// Preference order:
/// 1. `<git-common-dir>/tk.lock` — shared across all worktrees of the clone. Uses
///    `--path-format=absolute` so the result is identical regardless of the cwd the
///    CLI was invoked from.
/// 2. Fallback (not a git repo, e.g. a tempdir test): `<tasks_dir>/.tk.lock`,
///    canonicalized to an absolute path.
pub fn lock_path_for(tasks_dir: &Path) -> PathBuf {
    if let Some(common) = git_common_dir(tasks_dir) {
        return common.join("tk.lock");
    }
    let base = tasks_dir
        .canonicalize()
        .unwrap_or_else(|_| absolutize(tasks_dir));
    base.join(".tk.lock")
}

fn git_common_dir(dir: &Path) -> Option<PathBuf> {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8(out.stdout).ok()?;
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return None;
    }
    Some(PathBuf::from(trimmed))
}

/// Make a path absolute without requiring it to exist (no symlink resolution).
fn absolutize(p: &Path) -> PathBuf {
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|cwd| cwd.join(p))
            .unwrap_or_else(|_| p.to_path_buf())
    }
}

#[cfg(unix)]
fn flock_exclusive(file: &File) -> io::Result<()> {
    use rustix::fs::{FlockOperation, flock};
    flock(file, FlockOperation::LockExclusive)?;
    Ok(())
}

#[cfg(not(unix))]
fn flock_exclusive(_file: &File) -> io::Result<()> {
    // The supported dev/CI targets are all unix (aarch64-darwin, x86_64-musl). On a
    // hypothetical non-unix target the lock degrades to a no-op; document and move on.
    Ok(())
}
