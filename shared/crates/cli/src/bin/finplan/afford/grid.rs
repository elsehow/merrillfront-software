//! `finplan afford grid` — reduced cells → `grid_afford.json`.
//!
//! Collects every `{key, cell}` document `afford reduce` wrote, keys them into
//! one `cells` map, and stamps the histogram bins and the provenance block.

use anyhow::{Context, Result, bail};
use clap::Args;
use serde_json::{Value, json};
use std::path::PathBuf;

/// Gift and bequest histogram axes, in $M, log-spaced. These are FIXED and
/// cell-independent on purpose: every chart in the viewer shares them, so bars
/// stay comparable as the toggles move. They are also load-bearing beyond this
/// file — `GiftCard.tsx` and `BequestPanel.tsx` hardcode tick labels that only
/// line up with these bounds, so changing a bound silently desyncs the axis
/// labels from the bars.
const GIFT_BINS: (f64, f64, u32) = (0.3, 100.0, 24);
const BEQ_BINS: (f64, f64, u32) = (1.0, 500.0, 24);

#[derive(Args)]
pub struct GridArgs {
    /// Directory of reduced cell JSONs (`afford reduce --out`).
    #[arg(long)]
    pub cells: PathBuf,
    /// Where to write `grid_afford.json`.
    #[arg(long)]
    pub out: PathBuf,
    /// ADR 0108 plan identity the sweep ran against (`finplan plan-fingerprint`).
    #[arg(long)]
    pub plan_hash: Option<String>,
    /// Engine revision the sweep ran at.
    #[arg(long)]
    pub git_rev: Option<String>,
    /// UTC timestamp the sweep finished.
    #[arg(long)]
    pub generated_at: Option<String>,
    /// One-line description of the arm that was swept — rendered verbatim as the
    /// viewer's provenance footer, so it must NAME the strategy that actually
    /// ran — the footer used to be a hardcoded paragraph, which is how it went
    /// on describing a run three engines old.
    #[arg(long)]
    pub engine: Option<String>,
    /// CRN futures per cell.
    #[arg(long)]
    pub seeds: Option<usize>,
}

pub fn run(args: GridArgs) -> Result<()> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&args.cells)
        .with_context(|| format!("reading cell directory {}", args.cells.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .collect();
    entries.sort();

    let mut cells = serde_json::Map::new();
    for path in &entries {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        let doc: Value =
            serde_json::from_str(&text).with_context(|| format!("parsing {}", path.display()))?;
        let key = doc["key"]
            .as_str()
            .with_context(|| format!("{} has no `key`", path.display()))?
            .to_string();
        let cell = doc
            .get("cell")
            .with_context(|| format!("{} has no `cell`", path.display()))?
            .clone();
        if cells.insert(key.clone(), cell).is_some() {
            bail!("two reduced cells claim the key `{key}`");
        }
    }
    if cells.is_empty() {
        bail!("no reduced cells under {}", args.cells.display());
    }

    let mut meta = serde_json::Map::new();
    let mut put = |k: &str, v: Option<Value>| {
        if let Some(v) = v {
            meta.insert(k.into(), v);
        }
    };
    put("plan_hash", args.plan_hash.map(Value::from));
    put("git_rev", args.git_rev.map(Value::from));
    put("generated_at", args.generated_at.map(Value::from));
    put("engine", args.engine.map(Value::from));
    put("seeds", args.seeds.map(|n| json!(n)));
    meta.insert("cells".into(), json!(cells.len()));

    let bins = |(lo, hi, n): (f64, f64, u32)| json!({ "lo": lo, "hi": hi, "n": n });
    let grid = json!({
        "beq_bins": bins(BEQ_BINS),
        "gift_bins": bins(GIFT_BINS),
        "cells": cells,
        "meta": meta,
    });

    let f = std::fs::File::create(&args.out)
        .with_context(|| format!("creating {}", args.out.display()))?;
    serde_json::to_writer(std::io::BufWriter::new(f), &grid)?;
    eprintln!(
        "afford grid: {} cell(s) → {}",
        grid["cells"].as_object().map(|c| c.len()).unwrap_or(0),
        args.out.display()
    );
    Ok(())
}
