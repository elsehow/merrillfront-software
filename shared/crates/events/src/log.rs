//! `EventLog` — sequence of events, disk-backed or in-memory.
//!
//! Two construction modes:
//! - [`EventLog::open`] — disk-backed (the canonical lived log). Append writes
//!   one JSON line per event, `sync_all()` after every write.
//! - [`EventLog::in_memory`] — in-memory only. Append just pushes to the vec;
//!   no disk write. Used by samplers (`Sampler::sample → EventLog`),
//!   scenarios, and tests.
//!
//! Both modes share the type — see canonical doc § Paths. Single-writer
//! assumption for the disk-backed mode; concurrent appenders are not safe.

use crate::envelope::EventEnvelope;
use crate::error::EventLogError;
use domain::time::Timestamp;
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};

#[derive(Debug)]
enum Storage {
    Disk(PathBuf),
    InMemory,
}

/// JSON-lines event log. Loads the entire log into memory on `open` (Phase 0
/// volumes are small; SQLite migration tracked separately in the canonical
/// doc § Storage).
#[derive(Debug)]
pub struct EventLog {
    storage: Storage,
    events: Vec<EventEnvelope>,
}

impl EventLog {
    /// Open or create the disk-backed log at `path`.
    ///
    /// If the file doesn't exist, returns an empty log (the file is created
    /// lazily on first `append`). If it exists, reads every line, skips
    /// blanks, and returns `MalformedLine` on the first parse failure.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, EventLogError> {
        let path = path.as_ref().to_path_buf();
        let mut events = Vec::new();

        if path.exists() {
            let file = File::open(&path)?;
            let reader = BufReader::new(file);
            for (i, line) in reader.lines().enumerate() {
                let line = line?;
                if line.trim().is_empty() {
                    continue;
                }
                let env: EventEnvelope =
                    serde_json::from_str(&line).map_err(|error| EventLogError::MalformedLine {
                        line_number: i + 1,
                        error,
                    })?;
                events.push(env);
            }
        }

        Ok(Self {
            storage: Storage::Disk(path),
            events,
        })
    }

    /// Construct an empty in-memory log. No disk backing; `append` only
    /// pushes to the vec. Used by samplers, scenarios, and tests.
    pub fn in_memory() -> Self {
        Self {
            storage: Storage::InMemory,
            events: Vec::new(),
        }
    }

    /// Append `env` to the log.
    ///
    /// For disk-backed logs, writes a JSON line and calls `sync_all()` before
    /// pushing to the in-memory cache. For in-memory logs, only pushes to the
    /// vec — no I/O.
    ///
    /// **Crash-consistency (disk-backed only):** writes the line, syncs to
    /// disk, then updates the in-memory cache. If write or sync fails
    /// mid-call, the on-disk log may contain a partial / malformed final line
    /// while the in-memory cache will not contain the failed event. The next
    /// [`EventLog::open`] of that file will fail with
    /// [`EventLogError::MalformedLine`] pointing at the truncated line; the
    /// operator must inspect / repair the file before reopening.
    ///
    /// Phase 0 assumes single-writer; concurrent appenders are not safe.
    pub fn append(&mut self, env: EventEnvelope) -> Result<(), EventLogError> {
        if let Storage::Disk(path) = &self.storage {
            let line = serde_json::to_string(&env)
                .expect("serialization of EventEnvelope cannot fail — all fields are owned data with no custom Serialize");
            let mut file = OpenOptions::new().append(true).create(true).open(path)?;
            writeln!(file, "{line}")?;
            file.sync_all()?;
        }
        self.events.push(env);
        Ok(())
    }

    /// Borrow-iterate over events in insertion (recorded_at) order.
    pub fn iter(&self) -> impl Iterator<Item = &EventEnvelope> + '_ {
        self.events.iter()
    }

    /// Borrow-iterate over events whose `occurred_at <= t`.
    ///
    /// Uses `filter` rather than `take_while`: events are appended in
    /// `recorded_at` order, which does **not** imply `occurred_at` order
    /// (back-dated events are routine — see the canonical doc on
    /// bi-temporal semantics). `filter` is correct regardless of insertion
    /// order.
    pub fn iter_until(&self, t: Timestamp) -> impl Iterator<Item = &EventEnvelope> + '_ {
        self.events.iter().filter(move |e| e.occurred_at <= t)
    }

    pub fn len(&self) -> usize {
        self.events.len()
    }

    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }
}
