//! Convert `bd export` JSONL records into `Task`s.
//!
//! This drives the Phase-0 round-trip gate (import a sample of real beads issues,
//! check `ready`/`blocked` parity) and is the reusable core of the Phase-2 data
//! conversion. The bd→tk field mapping it implements is documented in
//! `crates/tk/README.md`; the load-bearing parts are the dependency edges
//! (preserved verbatim, kind and direction) and the status mapping
//! (`tombstone` → `closed`, terminal).

use serde_json::Value;

use crate::model::{Dep, DepKind, Kind, Status, Task};

#[derive(Debug, thiserror::Error)]
pub enum ImportError {
    #[error("record {0}: missing or non-string field `{1}`")]
    MissingField(String, &'static str),
    #[error("record {0}: {1}")]
    Bad(String, String),
    #[error("json parse error: {0}")]
    Json(#[from] serde_json::Error),
}

/// Parse a whole `bd export` JSONL document.
pub fn import_jsonl(text: &str) -> Result<Vec<Task>, ImportError> {
    let mut tasks = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let v: Value = serde_json::from_str(line)?;
        tasks.push(record_to_task(&v)?);
    }
    Ok(tasks)
}

/// Map one bd JSON record to a `Task`.
pub fn record_to_task(v: &Value) -> Result<Task, ImportError> {
    let id = str_field_req(v, "id")?.to_string();
    let title = str_field(v, "title").unwrap_or("").to_string();

    let status = match str_field(v, "status").unwrap_or("open") {
        "open" => Status::Open,
        "in_progress" => Status::InProgress,
        "closed" => Status::Closed,
        // A tombstone is a deleted issue: terminal, so it clears blockers exactly
        // like a closed one. The deletion provenance is preserved as a label.
        "tombstone" => Status::Closed,
        other => return Err(ImportError::Bad(id, format!("unknown status `{other}`"))),
    };
    let is_tombstone = str_field(v, "status") == Some("tombstone");

    let kind = match str_field(v, "issue_type").unwrap_or("task") {
        "task" => Kind::Task,
        "bug" => Kind::Bug,
        "feature" => Kind::Feature,
        "epic" => Kind::Epic,
        "chore" => Kind::Chore,
        other => {
            return Err(ImportError::Bad(
                id,
                format!("unknown issue_type `{other}`"),
            ));
        }
    };

    let priority = v.get("priority").and_then(|p| p.as_u64()).unwrap_or(2) as u8;

    // bd `owner` is the responsible user — map to tk `assignee`.
    let assignee = str_field(v, "owner").map(str::to_string);

    let mut deps = Vec::new();
    if let Some(arr) = v.get("dependencies").and_then(|d| d.as_array()) {
        for d in arr {
            // Each entry on an issue's `dependencies` array has issue_id == this id;
            // the edge is "this depends_on depends_on_id, with relationship `type`".
            let on = str_field(d, "depends_on_id")
                .ok_or_else(|| ImportError::MissingField(id.clone(), "depends_on_id"))?
                .to_string();
            let kind_s = str_field(d, "type")
                .ok_or_else(|| ImportError::MissingField(id.clone(), "type"))?;
            let kind = kind_s
                .parse::<DepKind>()
                .map_err(|e| ImportError::Bad(id.clone(), e.to_string()))?;
            deps.push(Dep { on, kind });
        }
    }

    let mut labels: Vec<String> = v
        .get("labels")
        .and_then(|l| l.as_array())
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    if is_tombstone {
        labels.push("bd:tombstone".to_string());
    }

    let body = assemble_body(v);

    let mut t = Task {
        id,
        title,
        status,
        kind,
        priority,
        assignee,
        created: str_field(v, "created_at").map(str::to_string),
        updated: str_field(v, "updated_at").map(str::to_string),
        closed: str_field(v, "closed_at").map(str::to_string),
        deps,
        labels,
        body,
    };
    t.canonicalize();
    Ok(t)
}

/// Assemble the markdown body from bd's prose fields, in a fixed section order.
fn assemble_body(v: &Value) -> String {
    let sections = [
        ("Description", "description"),
        ("Design", "design"),
        ("Acceptance Criteria", "acceptance_criteria"),
        ("Notes", "notes"),
        ("Close reason", "close_reason"),
    ];
    let mut out = String::new();
    for (heading, field) in sections {
        if let Some(text) = str_field(v, field) {
            if !text.trim().is_empty() {
                out.push_str(&format!("## {heading}\n\n{}\n\n", text.trim()));
            }
        }
    }
    out
}

fn str_field<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v.get(key).and_then(|x| x.as_str())
}

fn str_field_req<'a>(v: &'a Value, key: &'static str) -> Result<&'a str, ImportError> {
    str_field(v, key).ok_or_else(|| {
        let id = str_field(v, "id").unwrap_or("<no id>").to_string();
        ImportError::MissingField(id, key)
    })
}
