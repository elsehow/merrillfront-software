//! On-disk store: the `.tk/` directory of `<id>.md` task files.
//!
//! Layout:
//!   .tk/<id>.md          active tasks (open / in_progress / closed-but-not-swept)
//!   .tk/archive/<id>.md  archived tasks (closed, swept out of the live dir)
//!
//! Reads load *both* directories (a closed blocker in `archive/` must still resolve
//! when computing a dependent's readiness). Per ADR 0069 Change 3, agents reach
//! tasks only through the CLI queries and closed tasks are swept to `archive/`, so
//! the live directory stays small and out of incidental globs.

use std::collections::HashSet;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use rand::Rng;
use walkdir::WalkDir;

use crate::model::{ModelError, Status, Task};

/// Crockford base32 alphabet (no i/l/o/u — unambiguous), lowercase. 6 chars =
/// 32^6 ≈ 1.07e9 ids; birthday-collision odds are negligible at our scale and the
/// generator additionally regenerates on any local clash under the lock.
const ID_ALPHABET: &[u8] = b"0123456789abcdefghjkmnpqrstvwxyz";
const ID_LEN: usize = 6;

pub const ARCHIVE_DIR: &str = "archive";

#[derive(Debug)]
pub struct Store {
    root: PathBuf,
}

#[derive(Debug, thiserror::Error)]
pub enum StoreError {
    #[error("io error at {path}: {source}")]
    Io { path: PathBuf, source: io::Error },
    #[error("parse error in {path}: {source}")]
    Parse { path: PathBuf, source: ModelError },
    #[error("no task with id `{0}`")]
    NotFound(String),
    #[error("id `{0}` already exists")]
    Duplicate(String),
}

type Result<T> = std::result::Result<T, StoreError>;

fn io_at(path: &Path) -> impl Fn(io::Error) -> StoreError + '_ {
    move |source| StoreError::Io {
        path: path.to_path_buf(),
        source,
    }
}

impl Store {
    /// Open a store at an existing `.tk` directory (does not create it).
    pub fn open(root: impl Into<PathBuf>) -> Store {
        Store { root: root.into() }
    }

    /// Open or create the `.tk` directory (and its `archive/` subdir).
    pub fn init(root: impl Into<PathBuf>) -> Result<Store> {
        let root = root.into();
        fs::create_dir_all(root.join(ARCHIVE_DIR)).map_err(io_at(&root))?;
        Ok(Store { root })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn live_path(&self, id: &str) -> PathBuf {
        self.root.join(format!("{id}.md"))
    }
    fn archive_path(&self, id: &str) -> PathBuf {
        self.root.join(ARCHIVE_DIR).join(format!("{id}.md"))
    }

    /// Load every task (live and archived).
    pub fn load_all(&self) -> Result<Vec<Task>> {
        let mut out = Vec::new();
        if !self.root.exists() {
            return Ok(out);
        }
        for entry in WalkDir::new(&self.root).into_iter().filter_map(|e| e.ok()) {
            let p = entry.path();
            if p.extension().and_then(|e| e.to_str()) != Some("md") {
                continue;
            }
            let text = fs::read_to_string(p).map_err(io_at(p))?;
            let task = Task::from_file_string(&text).map_err(|source| StoreError::Parse {
                path: p.to_path_buf(),
                source,
            })?;
            out.push(task);
        }
        out.sort_by(|a, b| a.id.cmp(&b.id));
        Ok(out)
    }

    /// Load a single task by id (searches live then archive).
    pub fn get(&self, id: &str) -> Result<Task> {
        for p in [self.live_path(id), self.archive_path(id)] {
            if p.exists() {
                let text = fs::read_to_string(&p).map_err(io_at(&p))?;
                return Task::from_file_string(&text).map_err(|source| StoreError::Parse {
                    path: p.clone(),
                    source,
                });
            }
        }
        Err(StoreError::NotFound(id.to_string()))
    }

    pub fn exists(&self, id: &str) -> bool {
        self.live_path(id).exists() || self.archive_path(id).exists()
    }

    /// Write a task to the live directory (canonicalizing its deps first).
    pub fn save(&self, task: &Task) -> Result<()> {
        let mut t = task.clone();
        t.canonicalize();
        let path = self.live_path(&t.id);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(io_at(parent))?;
        }
        fs::write(&path, t.to_file_string()).map_err(io_at(&path))
    }

    /// Insert a brand-new task; errors if its id already exists.
    pub fn insert(&self, task: &Task) -> Result<()> {
        if self.exists(&task.id) {
            return Err(StoreError::Duplicate(task.id.clone()));
        }
        self.save(task)
    }

    /// Move every closed task's file from the live directory into `archive/`.
    /// Returns the number of tasks swept. (Idempotent.)
    pub fn archive_closed(&self) -> Result<usize> {
        let mut n = 0;
        for task in self.load_all()? {
            if task.status == Status::Closed {
                let live = self.live_path(&task.id);
                if live.exists() {
                    let dest = self.archive_path(&task.id);
                    if let Some(parent) = dest.parent() {
                        fs::create_dir_all(parent).map_err(io_at(parent))?;
                    }
                    fs::rename(&live, &dest).map_err(io_at(&live))?;
                    n += 1;
                }
            }
        }
        Ok(n)
    }

    /// Generate a collision-free, non-sequential id. The caller must already hold
    /// the lock; this checks against existing files and regenerates on the (rare)
    /// clash so a generated id is never reused on this machine.
    pub fn gen_id(&self) -> Result<String> {
        let existing: HashSet<String> = self.load_all()?.into_iter().map(|t| t.id).collect();
        let mut rng = rand::thread_rng();
        loop {
            let id: String = (0..ID_LEN)
                .map(|_| ID_ALPHABET[rng.gen_range(0..ID_ALPHABET.len())] as char)
                .collect();
            if !existing.contains(&id) && !self.exists(&id) {
                return Ok(id);
            }
        }
    }
}
