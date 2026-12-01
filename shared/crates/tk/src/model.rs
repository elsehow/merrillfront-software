//! Task model + the hand-rolled task-file (de)serializer.
//!
//! A task is one markdown file: a fenced frontmatter block (`---` … `---`) over a
//! *fixed, flat* schema, followed by a free-form markdown body. The frontmatter is
//! hand-serialized rather than going through a YAML crate — every scalar is a
//! single line, all strings are quoted/escaped, and the body (the only place
//! arbitrary text lives, including stray `---`) is appended verbatim after the
//! closing fence. The round-trip property `parse(serialize(t)) == t` is pinned by a
//! proptest. See `crates/tk/README.md` for the schema lock and the bd→tk mapping.

use std::collections::BTreeSet;
use std::fmt;
use std::str::FromStr;

use thiserror::Error;

/// Lifecycle status. `open`/`in_progress` are *non-terminal*; `closed` is
/// *terminal* (it satisfies a blocker). bd's `tombstone` (a deleted issue) maps to
/// `closed` on import — see the README mapping; it is terminal for gating too.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Status {
    Open,
    InProgress,
    Closed,
}

impl Status {
    /// Terminal statuses clear a blocker (a dependent is no longer gated by them).
    pub fn is_terminal(self) -> bool {
        matches!(self, Status::Closed)
    }
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Open => "open",
            Status::InProgress => "in_progress",
            Status::Closed => "closed",
        }
    }
}

impl FromStr for Status {
    type Err = ModelError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(match s {
            "open" => Status::Open,
            "in_progress" => Status::InProgress,
            "closed" => Status::Closed,
            other => return Err(ModelError::BadEnum("status", other.to_string())),
        })
    }
}

/// Issue type (bd `issue_type`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Kind {
    Task,
    Bug,
    Feature,
    Epic,
    Chore,
}

impl Kind {
    pub fn as_str(self) -> &'static str {
        match self {
            Kind::Task => "task",
            Kind::Bug => "bug",
            Kind::Feature => "feature",
            Kind::Epic => "epic",
            Kind::Chore => "chore",
        }
    }
}

impl FromStr for Kind {
    type Err = ModelError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(match s {
            "task" => Kind::Task,
            "bug" => Kind::Bug,
            "feature" => Kind::Feature,
            "epic" => Kind::Epic,
            "chore" => Kind::Chore,
            other => return Err(ModelError::BadEnum("type", other.to_string())),
        })
    }
}

/// Dependency relationship kind. Mirrors bd's vocabulary so the graph round-trips
/// losslessly. Only `Blocks`/`BlockedBy` *gate readiness*; the rest (epic linkage,
/// provenance) are informational and never block.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DepKind {
    Blocks,
    BlockedBy,
    ParentChild,
    DiscoveredFrom,
    RelatesTo,
}

impl DepKind {
    /// Does a non-terminal dependency of this kind block the dependent's readiness?
    ///
    /// Verified against the live bd corpus (713 records): only `blocks`/`blocked-by`
    /// gate; 11 issues with an open `parent-child` dep and no open `blocks` dep are
    /// all `bd ready`. (ADR 0069 Change 1.)
    pub fn gates(self) -> bool {
        matches!(self, DepKind::Blocks | DepKind::BlockedBy)
    }
    pub fn as_str(self) -> &'static str {
        match self {
            DepKind::Blocks => "blocks",
            DepKind::BlockedBy => "blocked-by",
            DepKind::ParentChild => "parent-child",
            DepKind::DiscoveredFrom => "discovered-from",
            DepKind::RelatesTo => "relates-to",
        }
    }
}

impl FromStr for DepKind {
    type Err = ModelError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(match s {
            "blocks" => DepKind::Blocks,
            "blocked-by" => DepKind::BlockedBy,
            "parent-child" => DepKind::ParentChild,
            "discovered-from" => DepKind::DiscoveredFrom,
            "relates-to" => DepKind::RelatesTo,
            other => return Err(ModelError::BadEnum("dep kind", other.to_string())),
        })
    }
}

/// One dependency edge: "this task depends on `on` (with relationship `kind`)".
/// For a `Blocks`/`BlockedBy` edge, this task is gated until `on` is terminal.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Dep {
    pub on: String,
    pub kind: DepKind,
}

/// A single task. The `id` is authoritative and also names the file (`<id>.md`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Task {
    pub id: String,
    pub title: String,
    pub status: Status,
    pub kind: Kind,
    pub priority: u8,
    pub assignee: Option<String>,
    pub created: Option<String>,
    pub updated: Option<String>,
    pub closed: Option<String>,
    /// Dependencies in a canonical (sorted) order so serialization is stable.
    pub deps: Vec<Dep>,
    pub labels: Vec<String>,
    /// Free-form markdown body (everything after the closing frontmatter fence).
    pub body: String,
}

impl Task {
    /// A minimal open task with the given id/title/kind/priority and no deps.
    pub fn new(id: impl Into<String>, title: impl Into<String>, kind: Kind, priority: u8) -> Self {
        Task {
            id: id.into(),
            title: title.into(),
            status: Status::Open,
            kind,
            priority,
            assignee: None,
            created: None,
            updated: None,
            closed: None,
            deps: Vec::new(),
            labels: Vec::new(),
            body: String::new(),
        }
    }

    /// The ids that gate this task's readiness (its open-able prerequisites).
    pub fn gating_deps(&self) -> impl Iterator<Item = &str> {
        self.deps
            .iter()
            .filter(|d| d.kind.gates())
            .map(|d| d.on.as_str())
    }

    /// Put deps into canonical order and drop exact duplicates, so the on-disk form
    /// is deterministic regardless of insertion order.
    pub fn canonicalize(&mut self) {
        let uniq: BTreeSet<Dep> = self.deps.drain(..).collect();
        self.deps = uniq.into_iter().collect();
    }

    /// Serialize to the on-disk task-file string (`---` frontmatter + body).
    pub fn to_file_string(&self) -> String {
        let mut s = String::from("---\n");
        s.push_str(&format!("id: {}\n", self.id));
        s.push_str(&format!("title: {}\n", quote(&self.title)));
        s.push_str(&format!("status: {}\n", self.status.as_str()));
        s.push_str(&format!("type: {}\n", self.kind.as_str()));
        s.push_str(&format!("priority: {}\n", self.priority));
        if let Some(a) = &self.assignee {
            s.push_str(&format!("assignee: {}\n", quote(a)));
        }
        if let Some(t) = &self.created {
            s.push_str(&format!("created: {t}\n"));
        }
        if let Some(t) = &self.updated {
            s.push_str(&format!("updated: {t}\n"));
        }
        if let Some(t) = &self.closed {
            s.push_str(&format!("closed: {t}\n"));
        }
        if !self.deps.is_empty() {
            s.push_str("deps:\n");
            for d in &self.deps {
                s.push_str(&format!("  {}: {}\n", d.on, d.kind.as_str()));
            }
        }
        if !self.labels.is_empty() {
            s.push_str("labels:\n");
            for l in &self.labels {
                s.push_str(&format!("  - {}\n", quote(l)));
            }
        }
        s.push_str("---\n");
        s.push_str(&self.body);
        s
    }

    /// Parse a task-file string back into a `Task`.
    pub fn from_file_string(text: &str) -> Result<Task, ModelError> {
        let rest = text
            .strip_prefix("---\n")
            .ok_or(ModelError::MissingFrontmatter)?;
        // Frontmatter ends at the first line that is exactly "---".
        let end = rest
            .find("\n---\n")
            .map(|i| (i, i + "\n---\n".len()))
            // tolerate a frontmatter-only file ending in "---\n" with no body
            .or_else(|| rest.strip_suffix("---\n").map(|fm| (fm.len(), rest.len())))
            .ok_or(ModelError::UnterminatedFrontmatter)?;
        let (fm, body) = (&rest[..end.0], &rest[end.1..]);

        let mut id = None;
        let mut title = None;
        let mut status = None;
        let mut kind = None;
        let mut priority = None;
        let mut assignee = None;
        let mut created = None;
        let mut updated = None;
        let mut closed = None;
        let mut deps = Vec::new();
        let mut labels = Vec::new();

        let mut lines = fm.lines().peekable();
        while let Some(line) = lines.next() {
            if line.trim().is_empty() {
                continue;
            }
            let (key, val) = line
                .split_once(':')
                .ok_or_else(|| ModelError::BadLine(line.to_string()))?;
            let val = val.trim();
            match key.trim() {
                "id" => id = Some(val.to_string()),
                "title" => title = Some(unquote(val)?),
                "status" => status = Some(val.parse()?),
                "type" => kind = Some(val.parse()?),
                "priority" => {
                    priority = Some(
                        val.parse()
                            .map_err(|_| ModelError::BadEnum("priority", val.to_string()))?,
                    )
                }
                "assignee" => assignee = Some(unquote(val)?),
                "created" => created = Some(val.to_string()),
                "updated" => updated = Some(val.to_string()),
                "closed" => closed = Some(val.to_string()),
                "deps" => {
                    while let Some(p) = lines.peek() {
                        if let Some(entry) = p.strip_prefix("  ") {
                            let (on, k) = entry
                                .split_once(':')
                                .ok_or_else(|| ModelError::BadLine(entry.to_string()))?;
                            deps.push(Dep {
                                on: on.trim().to_string(),
                                kind: k.trim().parse()?,
                            });
                            lines.next();
                        } else {
                            break;
                        }
                    }
                }
                "labels" => {
                    while let Some(p) = lines.peek() {
                        if let Some(entry) = p.strip_prefix("  - ") {
                            labels.push(unquote(entry.trim())?);
                            lines.next();
                        } else {
                            break;
                        }
                    }
                }
                other => return Err(ModelError::UnknownKey(other.to_string())),
            }
        }

        Ok(Task {
            id: id.ok_or(ModelError::MissingField("id"))?,
            title: title.ok_or(ModelError::MissingField("title"))?,
            status: status.ok_or(ModelError::MissingField("status"))?,
            kind: kind.ok_or(ModelError::MissingField("type"))?,
            priority: priority.ok_or(ModelError::MissingField("priority"))?,
            assignee,
            created,
            updated,
            closed,
            deps,
            labels,
            body: body.to_string(),
        })
    }
}

/// Double-quote a string scalar, escaping `\` and `"`. Keeps arbitrary titles
/// (colons, emoji, quotes) safe on a single frontmatter line.
fn quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

fn unquote(s: &str) -> Result<String, ModelError> {
    let inner = s
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| ModelError::BadLine(format!("unquoted scalar: {s}")))?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some('n') => out.push('\n'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum ModelError {
    #[error("file does not start with a `---` frontmatter fence")]
    MissingFrontmatter,
    #[error("frontmatter is not terminated by a `---` line")]
    UnterminatedFrontmatter,
    #[error("missing required frontmatter field: {0}")]
    MissingField(&'static str),
    #[error("unknown frontmatter key: {0}")]
    UnknownKey(String),
    #[error("malformed frontmatter line: {0}")]
    BadLine(String),
    #[error("invalid {0}: {1}")]
    BadEnum(&'static str, String),
}

impl fmt::Display for Task {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} [{}] {}", self.id, self.status.as_str(), self.title)
    }
}
