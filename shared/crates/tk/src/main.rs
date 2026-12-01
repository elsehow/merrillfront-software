//! `tk` CLI — a thin clap front-end over the `tk` library.

use std::path::PathBuf;
use std::process::Command;

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};

use tk::model::{Dep, DepKind, Kind, Status};
use tk::query::{self, classify};
use tk::{Store, ops};

#[derive(Parser)]
#[command(name = "tk", about = "Tiny in-repo file-per-task tracker (ADR 0069)")]
struct Cli {
    /// Store directory (defaults to `<repo-root>/.tk`, or $TK_DIR).
    #[arg(long, global = true)]
    dir: Option<PathBuf>,
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Create a new task; prints its generated id.
    New {
        #[arg(long)]
        title: String,
        #[arg(long, value_parser = parse_kind, default_value = "task")]
        r#type: Kind,
        #[arg(long, default_value_t = 2)]
        priority: u8,
        #[arg(long)]
        assignee: Option<String>,
        /// Repeatable `--dep <id>[:<kind>]` (kind defaults to `blocks`).
        #[arg(long = "dep")]
        deps: Vec<String>,
    },
    /// Show one task's file.
    Show { id: String },
    /// List tasks, optionally filtered by status.
    List {
        #[arg(long, value_parser = parse_status)]
        status: Option<Status>,
    },
    /// Tasks ready to claim (open, all blockers closed).
    Ready,
    /// Open tasks with at least one unsatisfied blocker.
    Blocked,
    /// Claim a task (open -> in_progress). Exactly one concurrent claim wins.
    Claim {
        id: String,
        #[arg(long)]
        assignee: Option<String>,
    },
    /// Close a task (terminal — uncovers its dependents).
    Close {
        id: String,
        #[arg(long)]
        reason: Option<String>,
    },
    /// Reopen a task back to `open`.
    Reopen { id: String },
    /// Dependency commands.
    Dep {
        #[command(subcommand)]
        cmd: DepCmd,
    },
    /// Sweep closed tasks into `archive/`.
    Archive,
    /// Import a `bd export` JSONL file. Without `--into`, prints the ready/blocked
    /// classification (a read-only parity check); with `--into <dir>`, materializes
    /// one task file per record.
    Import {
        file: PathBuf,
        #[arg(long)]
        into: Option<PathBuf>,
    },
}

#[derive(Subcommand)]
enum DepCmd {
    /// Add `<id> --(kind)--> <on>` (kind defaults to `blocks`).
    Add {
        id: String,
        on: String,
        #[arg(long, value_parser = parse_depkind, default_value = "blocks")]
        kind: DepKind,
    },
    /// Print the dependency tree rooted at `<id>`.
    Tree { id: String },
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let dir = resolve_dir(cli.dir)?;
    let now = tk::now_rfc3339();

    match cli.cmd {
        Cmd::New {
            title,
            r#type,
            priority,
            assignee,
            deps,
        } => {
            let store = Store::init(&dir)?;
            let deps = deps
                .iter()
                .map(|s| parse_dep(s))
                .collect::<Result<Vec<_>>>()?;
            let id = ops::create(&store, &title, r#type, priority, deps, assignee, &now)?;
            println!("{id}");
        }
        Cmd::Show { id } => {
            let store = Store::open(&dir);
            let t = store.get(&id)?;
            let tasks = store.load_all()?;
            print!("{}", query::annotate_deps(&t.to_file_string(), &tasks));
        }
        Cmd::List { status } => {
            let store = Store::open(&dir);
            let mut tasks = store.load_all()?;
            tasks.sort_by(|a, b| a.priority.cmp(&b.priority).then(a.id.cmp(&b.id)));
            for t in tasks
                .iter()
                .filter(|t| status.is_none_or(|s| t.status == s))
            {
                println!("{t}");
            }
        }
        Cmd::Ready => {
            let store = Store::open(&dir);
            let tasks = store.load_all()?;
            let c = classify(&tasks);
            print_list(&c.ready);
            warn_dangling(&c.dangling);
        }
        Cmd::Blocked => {
            let store = Store::open(&dir);
            let tasks = store.load_all()?;
            let c = classify(&tasks);
            print_list(&c.blocked);
            warn_dangling(&c.dangling);
        }
        Cmd::Claim { id, assignee } => {
            let store = Store::open(&dir);
            ops::claim(&store, &id, assignee, &now)?;
            println!("claimed {id}");
        }
        Cmd::Close { id, reason } => {
            let store = Store::open(&dir);
            ops::close(&store, &id, reason.as_deref(), &now)?;
            println!("closed {id}");
        }
        Cmd::Reopen { id } => {
            let store = Store::open(&dir);
            ops::reopen(&store, &id, &now)?;
            println!("reopened {id}");
        }
        Cmd::Dep { cmd } => match cmd {
            DepCmd::Add { id, on, kind } => {
                let store = Store::open(&dir);
                ops::dep_add(&store, &id, &on, kind, &now)?;
                println!("{id} -> {on} ({})", kind.as_str());
            }
            DepCmd::Tree { id } => {
                let store = Store::open(&dir);
                let tasks = store.load_all()?;
                for line in query::dep_tree_lines(&tasks, &id) {
                    println!("{line}");
                }
            }
        },
        Cmd::Archive => {
            let store = Store::open(&dir);
            let n = ops::archive(&store)?;
            println!("archived {n} closed task(s)");
        }
        Cmd::Import { file, into } => {
            let text = std::fs::read_to_string(&file)
                .with_context(|| format!("reading {}", file.display()))?;
            let tasks = tk::import::import_jsonl(&text)?;
            match into {
                Some(dest) => {
                    let store = Store::init(&dest)?;
                    for t in &tasks {
                        store.save(t)?;
                    }
                    println!("imported {} task(s) into {}", tasks.len(), dest.display());
                }
                None => {
                    let c = classify(&tasks);
                    println!("imported {} record(s)", tasks.len());
                    println!("ready: {}", c.ready.len());
                    println!("blocked: {}", c.blocked.len());
                    warn_dangling(&c.dangling);
                }
            }
        }
    }
    Ok(())
}

fn print_list(tasks: &[&tk::Task]) {
    let mut v: Vec<&&tk::Task> = tasks.iter().collect();
    v.sort_by(|a, b| a.priority.cmp(&b.priority).then(a.id.cmp(&b.id)));
    for t in v {
        println!("{t}");
    }
}

fn warn_dangling(dangling: &[query::Dangling]) {
    for d in dangling {
        eprintln!(
            "warning: task {} depends on missing blocker {} (treated as blocked)",
            d.task, d.missing
        );
    }
}

/// Resolve the store directory: explicit `--dir`, else `$TK_DIR`, else the git
/// repo's `<toplevel>/.tk`, else `./.tk`.
fn resolve_dir(explicit: Option<PathBuf>) -> Result<PathBuf> {
    if let Some(d) = explicit {
        return Ok(d);
    }
    if let Ok(d) = std::env::var("TK_DIR") {
        return Ok(PathBuf::from(d));
    }
    if let Some(top) = git_toplevel() {
        return Ok(top.join(".tk"));
    }
    Ok(PathBuf::from(".tk"))
}

fn git_toplevel() -> Option<PathBuf> {
    let out = Command::new("git")
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let s = String::from_utf8(out.stdout).ok()?;
    let t = s.trim();
    (!t.is_empty()).then(|| PathBuf::from(t))
}

fn parse_kind(s: &str) -> Result<Kind> {
    s.parse().map_err(|_| anyhow::anyhow!("invalid type `{s}`"))
}
fn parse_status(s: &str) -> Result<Status> {
    s.parse()
        .map_err(|_| anyhow::anyhow!("invalid status `{s}`"))
}
fn parse_depkind(s: &str) -> Result<DepKind> {
    s.parse()
        .map_err(|_| anyhow::anyhow!("invalid dep kind `{s}`"))
}

/// Parse a `--dep` arg of the form `<id>` or `<id>:<kind>`.
fn parse_dep(s: &str) -> Result<Dep> {
    match s.split_once(':') {
        Some((on, kind)) => {
            let kind = kind
                .parse::<DepKind>()
                .map_err(|_| anyhow::anyhow!("invalid dep kind in `{s}`"))?;
            if on.is_empty() {
                bail!("empty dep id in `{s}`");
            }
            Ok(Dep {
                on: on.to_string(),
                kind,
            })
        }
        None => Ok(Dep {
            on: s.to_string(),
            kind: DepKind::Blocks,
        }),
    }
}
