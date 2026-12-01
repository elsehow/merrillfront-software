//! `finplan robust-equity` — ADR 0099 reducer.
//!
//! Answers ONE question from a base plan that DECLARES its uncertainty space:
//! *"what single t0 equity % should I hold today, given I don't know <facet(s)>?"*
//!
//! Ensemble corners are enumerated from the plan's `uncertainty:` block; their
//! scorecards are produced offline (the box). This reducer **scores nothing and
//! reimplements no leximin** — it reads each corner's `goalrank.json` for the
//! optimal rt band and delegates per-goal regret to the in-process `goal-diff`
//! core ([`crate::goal_diff::decisive_goal`]). Decision variable = today's equity
//! `E`; two objective stages bracket one elicited stage:
//!   A. Admissibility — feasible t0-equity band reachable in every scored corner.
//!   B. Acceptability — reservation levels (native units, worst-case-over-corners)
//!      prune rts before the minimax. The lever the household drives.
//!   C. Robust select — `E*` minimizes the worst-case leximin deficit over corners.
//! Output: `E*` + cost-of-uncertainty in DOLLARS + the unscored-estate companion.
//!
//! Port of `tools/bo/studies/2026-06-26-rent-vs-buy-3scenario/robust_equity.py`.
//! All manifest paths resolve relative to the manifest file's own directory.

use anyhow::{Context, Result, bail};
use clap::Args;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::stats::median;
#[derive(Args)]
pub struct RobustEquityArgs {
    /// Manifest TOML: `base_plan`, `grid`, `ess_tol`, `strategy`, `[scores]`
    /// (label → corner dir). Paths resolve relative to the manifest's own dir.
    pub manifest: PathBuf,
    /// Optional reservations TOML: `goal_id = native-unit worst-case floor`.
    pub reservations: Option<PathBuf>,
    /// Emit JSON instead of the ASCII report.
    #[arg(long)]
    pub json: bool,
    /// Emit the Plan-Viewer E\* table + hold work-plan (ADR 0113) instead of the
    /// single-selection report: one E\* per retirement selection (keyed by the
    /// sorted value-id list) + the narrowed-hold sweep plan the box re-sims. The
    /// `affects_estar` axes come from the base plan's `plan_view_axes:` block.
    #[arg(long)]
    pub plan_view_holds: bool,
    #[command(flatten)]
    pub comparison: crate::score_provenance::ComparisonOptions,
}

/// One reservation breach: `(goal, reserved_floor, worst_case_observed)`.
type Breach = (String, f64, f64);

/// Columns that are not goals (excluded from the reservation goal-mean table).
const NONGOAL: &[&str] = &[
    "seed",
    "essential_shortfall",
    "lifespan_months",
    "terminal_wealth",
    "prescribed_equity_pct",
];

struct Manifest {
    base_plan: PathBuf,
    strategy: Option<String>,
    ess_tol: Option<String>,
    grid: Vec<String>,
    /// label → corner dir, in manifest declaration order.
    scores: Vec<(String, PathBuf)>,
}

fn parse_manifest(path: &Path) -> Result<Manifest> {
    let text = std::fs::read_to_string(path)
        .with_context(|| format!("reading manifest {}", path.display()))?;
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    let mut section = String::new();
    let (mut base_plan, mut strategy, mut ess_tol) = (None, None, None);
    let mut grid = Vec::new();
    let mut scores = Vec::new();
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].to_string();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let k = k.trim().trim_matches('"');
        let v = v.trim();
        if v.starts_with('[') {
            if k == "grid" {
                grid = v
                    .trim_matches(|c| c == '[' || c == ']')
                    .split(',')
                    .map(|x| x.trim().trim_matches('"').to_string())
                    .filter(|x| !x.is_empty())
                    .collect();
            }
            continue;
        }
        let v = v.trim_matches('"');
        if section == "scores" {
            scores.push((k.to_string(), dir.join(v)));
        } else {
            match k {
                "base_plan" => base_plan = Some(dir.join(v)),
                "strategy" => strategy = Some(v.to_string()),
                "ess_tol" => ess_tol = Some(v.to_string()),
                _ => {}
            }
        }
    }
    Ok(Manifest {
        base_plan: base_plan.context("manifest missing base_plan")?,
        strategy,
        ess_tol,
        grid,
        scores,
    })
}

fn parse_reservations(path: Option<&Path>) -> Result<BTreeMap<String, f64>> {
    let mut res = BTreeMap::new();
    if let Some(p) = path {
        let text = std::fs::read_to_string(p)
            .with_context(|| format!("reading reservations {}", p.display()))?;
        for raw in text.lines() {
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.starts_with('[') || !line.contains('=') {
                continue;
            }
            if let Some((k, v)) = line.split_once('=') {
                if let Ok(f) = v.trim().parse::<f64>() {
                    res.insert(k.trim().to_string(), f);
                }
            }
        }
    }
    Ok(res)
}

// ---- CSV reads (cached per corner-rt) ----

struct Csv {
    header: Vec<String>,
    rows: Vec<Vec<f64>>,
}

fn read_csv(path: &Path) -> Result<Csv> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let mut lines = text.lines();
    let header: Vec<String> = lines
        .next()
        .with_context(|| format!("empty CSV {}", path.display()))?
        .split(',')
        .map(|c| c.trim().to_string())
        .collect();
    let mut rows = Vec::new();
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        rows.push(
            line.split(',')
                .map(|x| x.trim().parse::<f64>().unwrap_or(f64::NAN))
                .collect(),
        );
    }
    Ok(Csv { header, rows })
}

impl Csv {
    fn col(&self, name: &str) -> Option<usize> {
        self.header.iter().position(|c| c == name)
    }
    fn median_of(&self, name: &str) -> f64 {
        let Some(i) = self.col(name) else {
            return f64::NAN;
        };
        median(self.rows.iter().map(|r| r[i]).collect())
    }
    /// goal name → mean, for every column not in NONGOAL.
    fn goal_means(&self) -> BTreeMap<String, f64> {
        let mut out = BTreeMap::new();
        for (i, c) in self.header.iter().enumerate() {
            if NONGOAL.contains(&c.as_str()) {
                continue;
            }
            let m = self.rows.iter().map(|r| r[i]).sum::<f64>() / self.rows.len() as f64;
            out.insert(c.clone(), m);
        }
        out
    }
}

fn rt_num(rt: &str) -> i64 {
    rt.trim_start_matches("rt").parse().unwrap_or(i64::MAX)
}

fn corner_csv(dir: &Path, rt: &str) -> PathBuf {
    dir.join(format!("{rt}_scores.csv"))
}

/// A corner's `goalrank.json` verdict: INFEASIBLE (every rt fell to the
/// essentials gate — no admissible policy exists, first reachable for
/// retire-'28+buy under the ADR 0123 net-0 dividend), or its `co_optimal` rt
/// band (possibly empty = indeterminate), sorted by rt number.
enum CornerBand {
    Infeasible,
    Band(Vec<String>),
}

fn optimum_band(dir: &Path) -> Result<CornerBand> {
    let path = dir.join("goalrank.json");
    let text = std::fs::read_to_string(&path)
        .with_context(|| format!("reading band {}", path.display()))?;
    let v: serde_json::Value =
        serde_json::from_str(&text).with_context(|| format!("parsing {}", path.display()))?;
    if v["infeasible"].as_bool() == Some(true) {
        return Ok(CornerBand::Infeasible);
    }
    let mut band: Vec<String> = v["co_optimal"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default();
    band.sort_by_key(|rt| rt_num(rt));
    Ok(CornerBand::Band(band))
}

/// Piecewise-linear interpolation of `ys` over ascending `xs`, clamped at ends.
fn interp(xs: &[f64], ys: &[f64], x: f64) -> f64 {
    if xs.is_empty() {
        return f64::NAN;
    }
    if x <= xs[0] {
        return ys[0];
    }
    if x >= xs[xs.len() - 1] {
        return ys[ys.len() - 1];
    }
    for i in 0..xs.len() - 1 {
        if xs[i] <= x && x <= xs[i + 1] {
            let t = if xs[i + 1] != xs[i] {
                (x - xs[i]) / (xs[i + 1] - xs[i])
            } else {
                0.0
            };
            return ys[i] + t * (ys[i + 1] - ys[i]);
        }
    }
    ys[ys.len() - 1]
}

/// Per-corner solved state over the acceptable rt grid.
struct CornerP {
    label: String,
    dir: PathBuf,
    band: Vec<String>,
    /// median t0 equity % per `egrid` rt (the equity ladder).
    ladder: Vec<f64>,
    /// leximin deficit (decisive-goal `|Δ÷JND|`) per `egrid` rt (0 in-band).
    defs: Vec<f64>,
    /// decisive-goal detail per `egrid` rt (default = none/in-band).
    meta: Vec<crate::goal_diff::DecisiveGoal>,
    emax: f64,
    emin: f64,
    eopt: f64,
}

#[derive(serde::Serialize)]
struct CostOfUncertainty {
    dollars: Option<i64>,
    goal: Option<String>,
    kind: Option<String>,
}

/// A corner whose `goalrank` co-optimal cluster is **empty** (ADR 0099 §3a). Under
/// the JND tie band the leximin "strictly-beats" relation can contain strict
/// cycles (it is NOT a partial order), so every candidate is beaten by some
/// other and the cluster is empty. This is a *knife-edge*, not a tie or noise — it
/// MUST NOT be folded into a confident `E*` (an earlier "score-saturated top rt"
/// fallback manufactured false precision). Reported as a fork to elicit: the
/// resolution is a **priority decision** (which conflicting goals govern), not a
/// dollar amount. The `[equity_low, equity_high]` envelope is the corner's full
/// reachable t0-equity range over the acceptable grid — the conservative outer
/// bound on where this facet could land once the priority is resolved. (The
/// tighter significance-only / score-saturated horns require a leximin band
/// recompute; per ADR they are emitted by `goal-rank`, deferred follow-up.)
#[derive(serde::Serialize)]
struct IndeterminateCorner {
    label: String,
    equity_low: f64,
    equity_high: f64,
}

/// Solve one determinate corner (non-empty `band`) over the acceptable grid:
/// equity ladder + per-rt leximin deficit (0 in-band, else the decisive-goal
/// `|Δ÷JND|` vs the band's lowest rt) + the optimum t0 equity.
fn solve_corner(
    label: &str,
    dir: &Path,
    band: Vec<String>,
    egrid: &[String],
    base_plan: &Path,
    comparison: &crate::score_provenance::ComparisonOptions,
) -> Result<CornerP> {
    let ref_rt = &band[0];
    let mut ladder = Vec::new();
    let mut defs = Vec::new();
    let mut meta = Vec::new();
    for rt in egrid {
        let eq = read_csv(&corner_csv(dir, rt))?.median_of("prescribed_equity_pct") * 100.0;
        ladder.push(eq);
        if band.contains(rt) {
            defs.push(0.0);
            meta.push(crate::goal_diff::DecisiveGoal::default());
        } else {
            let d = crate::goal_diff::decisive_goal(
                base_plan,
                &corner_csv(dir, rt),
                &corner_csv(dir, ref_rt),
                comparison,
            )?;
            defs.push(d.delta_jnd);
            meta.push(d);
        }
    }
    let emax = ladder.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let emin = ladder.iter().cloned().fold(f64::INFINITY, f64::min);
    let eopt = band
        .iter()
        .map(|rt| {
            read_csv(&corner_csv(dir, rt)).map(|c| c.median_of("prescribed_equity_pct") * 100.0)
        })
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .fold(f64::INFINITY, f64::min);
    Ok(CornerP {
        label: label.to_string(),
        dir: dir.to_path_buf(),
        band,
        ladder,
        defs,
        meta,
        emax,
        emin,
        eopt,
    })
}

/// Minimax over `E` (0.1%-grid) of the worst-case leximin deficit across `corners`,
/// within the all-corner-feasible band. The exact `min(emax)` ceiling is included
/// as a candidate so `E*` is never pushed one tick *above* the binding corner's
/// reachable equity (ADR 0099 §3a). Returns `(E*, worst_regret, per_corner_regret)`
/// or `None` when `corners` is empty (no determinate corner to decide over).
/// Takes references so a subset (one E\*-table selection) can be minimaxed without
/// cloning the solved corners (ADR 0113).
fn minimax(corners: &[&CornerP]) -> Option<(f64, f64, Vec<Option<f64>>)> {
    if corners.is_empty() {
        return None;
    }
    let emin = corners
        .iter()
        .map(|c| c.emin)
        .fold(f64::NEG_INFINITY, f64::max);
    let emax = corners.iter().map(|c| c.emax).fold(f64::INFINITY, f64::min);
    let regret = |e: f64| -> Vec<Option<f64>> {
        corners
            .iter()
            .map(|c| {
                if e > c.emax + 1e-9 {
                    None
                } else {
                    Some(interp(&c.ladder, &c.defs, e))
                }
            })
            .collect()
    };
    // Search the closed band [emin, emax] on a 0.1% grid, plus the EXACT endpoints.
    // Interior candidates are clamped strictly within the band (ceil lo / floor hi)
    // so none overshoots `min(emax)` — a candidate above the binding corner's
    // reachable equity would read `infeasible` there and spuriously escape its
    // constraint (ADR 0099 §3a). The exact `emax` ceiling is always evaluated.
    let mut candidates: Vec<f64> = vec![emin, emax];
    let (lo, hi) = ((emin * 10.0).ceil() as i64, (emax * 10.0).floor() as i64);
    for ei in lo..=hi {
        candidates.push(ei as f64 / 10.0);
    }
    let mut best: Option<(f64, f64, Vec<Option<f64>>)> = None;
    for e in candidates {
        let r = regret(e);
        let mx = r
            .iter()
            .filter_map(|v| *v)
            .fold(f64::NEG_INFINITY, f64::max);
        if best.as_ref().is_none_or(|b| mx < b.1 - 1e-12) {
            best = Some((e, mx, r));
        }
    }
    best
}

/// Value-id canonical string — matches `expand_uncertainty::vid_str` + the web's
/// `String(v)`, so E\* selection keys agree across languages (ADR 0113).
fn vid_str(v: &serde_json::Value) -> String {
    match v {
        serde_json::Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

/// All non-empty subsets of `vals` (order within each subset preserved).
fn nonempty_subsets(vals: &[serde_json::Value]) -> Vec<Vec<serde_json::Value>> {
    let n = vals.len();
    (1u32..(1u32 << n))
        .map(|mask| {
            (0..n)
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| vals[i].clone())
                .collect()
        })
        .collect()
}

/// Cartesian product across axes of their per-axis subset lists.
fn cross_subsets(per_axis: &[Vec<Vec<serde_json::Value>>]) -> Vec<Vec<Vec<serde_json::Value>>> {
    let mut out: Vec<Vec<Vec<serde_json::Value>>> = vec![vec![]];
    for axis in per_axis {
        let mut next = Vec::with_capacity(out.len() * axis.len());
        for prefix in &out {
            for subset in axis {
                let mut p = prefix.clone();
                p.push(subset.clone());
                next.push(p);
            }
        }
        out = next;
    }
    out
}

/// Build the Plan-Viewer E\* table + hold work-plan (ADR 0113) from the solved
/// corners + the facet manifest. A selection's E\* is the minimax over the scored
/// determinate corners in play; its hold-plan corners are EVERY ensemble corner in
/// play (family variants included — family doesn't move E\*, but must be re-simmed
/// at the narrowed hold). The all-open selection is the base sweep (excluded from
/// the plan). Selection keys match the web's `eStarKey`; tags match `toFixed(1)`.
/// The `affects_estar` axes → their value-id lists (manifest order).
fn estar_axes(axes: &serde_json::Value) -> Vec<(String, Vec<serde_json::Value>)> {
    axes.as_array()
        .map(Vec::as_slice)
        .unwrap_or(&[])
        .iter()
        .filter(|a| a.get("affects_estar").and_then(|b| b.as_bool()) == Some(true))
        .filter_map(|a| {
            let key = a.get("key")?.as_str()?.to_string();
            let vals = a
                .get("values")?
                .as_array()?
                .iter()
                .filter_map(|v| v.get("id").cloned())
                .collect();
            Some((key, vals))
        })
        .collect()
}

/// The scored-corner LABEL UNIVERSE + facet maps (ADR 0120). Ensemble axes
/// carry their facet in every corner's map; an `affects_estar` axis NO corner
/// carries (housing) is SWEPT as separate score legs downstream. Cross such
/// axes into the corner-facet space: each ensemble label gains one entry per
/// swept-value combo — the FIRST declared value keeps the bare label (the
/// sweep's unsuffixed convention), later values suffix `+{value}` (so the
/// scored corner "baseline+rent" is the baseline ensemble corner's rent leg).
/// Identity (label → (label, facets)) when nothing is swept. Returns
/// `expanded label -> (base ensemble label, full facet map)`.
fn expanded_corner_facets(
    axes: &serde_json::Value,
    corner_facets: &crate::expand_uncertainty::CornerFacets,
) -> BTreeMap<String, (String, serde_json::Map<String, serde_json::Value>)> {
    let est = estar_axes(axes);
    let swept: Vec<(String, Vec<serde_json::Value>)> = est
        .iter()
        .filter(|(k, _)| corner_facets.values().all(|f| !f.contains_key(k)))
        .cloned()
        .collect();
    let mut expanded: BTreeMap<String, (String, serde_json::Map<String, serde_json::Value>)> =
        BTreeMap::new();
    for (label, facets) in corner_facets {
        let mut combos: Vec<(String, Vec<(String, serde_json::Value)>)> =
            vec![(String::new(), Vec::new())];
        for (k, vals) in &swept {
            let mut next = Vec::with_capacity(combos.len() * vals.len());
            for (suffix, kvs) in &combos {
                for (i, v) in vals.iter().enumerate() {
                    let mut s = suffix.clone();
                    if i > 0 {
                        s.push('+');
                        s.push_str(&vid_str(v));
                    }
                    let mut kv = kvs.clone();
                    kv.push((k.clone(), v.clone()));
                    next.push((s, kv));
                }
            }
            combos = next;
        }
        for (suffix, kvs) in combos {
            let mut f = facets.clone();
            for (k, v) in kvs {
                f.insert(k, v);
            }
            expanded.insert(format!("{label}{suffix}"), (label.clone(), f));
        }
    }
    expanded
}

fn plan_view_holds(
    corners: &[CornerP],
    axes: &serde_json::Value,
    corner_facets: &crate::expand_uncertainty::CornerFacets,
    // Scored-corner labels with an EMPTY co-optimal cluster (knife-edge) and
    // with NO admissible rt (floor breach) — plan_view_holds is the one place
    // all three corner classes meet a selection, so IT classifies each
    // selection (`selection_status`) rather than leaving the viewer to guess
    // from key-absence (which can't tell "livable but tied" from "dead").
    indeterminate: &[String],
    infeasible: &[String],
) -> serde_json::Value {
    use std::collections::BTreeSet;

    let est = estar_axes(axes);
    // hold_plan grouping keeps the BASE ensemble label — the narrowed-hold
    // sweep re-sims both tenure legs per corner, so its contract stays
    // tenure-free.
    let expanded = expanded_corner_facets(axes, corner_facets);

    // facet map satisfies a per-axis selection?
    let in_sel = |facets: &serde_json::Map<String, serde_json::Value>,
                  sel: &[(String, Vec<serde_json::Value>)]| {
        sel.iter().all(|(k, vals)| {
            facets
                .get(k)
                .map(|fv| vals.iter().any(|v| vid_str(v) == vid_str(fv)))
                .unwrap_or(false)
        })
    };
    // selection key: per est axis, sorted-by-string value-ids comma-joined; axes '|'
    let sel_key = |sel: &[(String, Vec<serde_json::Value>)]| -> String {
        sel.iter()
            .map(|(_, vals)| {
                let mut ss: Vec<String> = vals.iter().map(vid_str).collect();
                ss.sort();
                ss.join(",")
            })
            .collect::<Vec<_>>()
            .join("|")
    };
    let round1 = |x: f64| (x * 10.0).round() / 10.0;

    let all_open: Vec<(String, Vec<serde_json::Value>)> =
        est.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    let all_open_key = sel_key(&all_open);

    let per_axis_subsets: Vec<Vec<Vec<serde_json::Value>>> =
        est.iter().map(|(_, vals)| nonempty_subsets(vals)).collect();

    let mut e_star_by_selection = serde_json::Map::new();
    let mut binding_by_selection = serde_json::Map::new();
    // Tri-state per selection (see fn docs): "determinate" | "indeterminate" |
    // "infeasible". A selection with no scored corner at all gets NO status
    // (unknown — the estar axes always carry scored representatives, so this
    // is a guard, not a path).
    let mut selection_status = serde_json::Map::new();
    let mut all_open_estar: Option<f64> = None;
    // narrowed-hold groups: tag -> (e_star fraction, corner labels to re-sim)
    let mut groups: BTreeMap<String, (f64, BTreeSet<String>)> = BTreeMap::new();

    let label_in_sel = |labels: &[String], sel: &[(String, Vec<serde_json::Value>)]| {
        labels.iter().any(|l| {
            expanded
                .get(l)
                .map(|(_, f)| in_sel(f, sel))
                .unwrap_or(false)
        })
    };

    for combo in cross_subsets(&per_axis_subsets) {
        let sel: Vec<(String, Vec<serde_json::Value>)> = est
            .iter()
            .enumerate()
            .map(|(i, (k, _))| (k.clone(), combo[i].clone()))
            .collect();
        let key = sel_key(&sel);
        if selection_status.contains_key(&key) {
            continue;
        }
        // determinate scored corners in play → minimax
        let reps: Vec<&CornerP> = corners
            .iter()
            .filter(|c| {
                expanded
                    .get(&c.label)
                    .map(|(_, f)| in_sel(f, &sel))
                    .unwrap_or(false)
            })
            .collect();
        let Some((estar, _mx, r)) = minimax(&reps) else {
            // No determinate corner in play. Livable-but-tied beats dead: ANY
            // indeterminate corner in the selection means the household can
            // still steer into a floor-safe world there (e.g. retire-'28 with
            // tenure open: buy breaches but rent is livable), so only a
            // selection whose EVERY scored corner breaches is "infeasible".
            if label_in_sel(indeterminate, &sel) {
                selection_status.insert(key, serde_json::json!("indeterminate"));
            } else if label_in_sel(infeasible, &sel) {
                selection_status.insert(key, serde_json::json!("infeasible"));
            }
            continue;
        };
        let estar = round1(estar);
        selection_status.insert(key.clone(), serde_json::json!("determinate"));
        e_star_by_selection.insert(key.clone(), serde_json::json!(estar));
        // binding = rep with the max regret at E*
        if let Some(bi) = (0..reps.len())
            .filter(|&i| r[i].is_some())
            .max_by(|&a, &b| r[a].unwrap().partial_cmp(&r[b].unwrap()).unwrap())
        {
            binding_by_selection.insert(key.clone(), serde_json::json!(reps[bi].label));
        }
        if key == all_open_key {
            all_open_estar = Some(estar);
            continue; // the base sweep already covers the all-open hold
        }
        // hold-plan corners = EVERY ensemble corner in play (family variants incl.)
        let tag = format!("{estar:.1}");
        let entry = groups
            .entry(tag)
            .or_insert((estar / 100.0, BTreeSet::new()));
        for (base, facets) in expanded.values() {
            if in_sel(facets, &sel) {
                entry.1.insert(base.clone());
            }
        }
    }

    // drop any narrowed tag that equals the all-open hold (already the base sweep)
    if let Some(ao) = all_open_estar {
        groups.remove(&format!("{ao:.1}"));
    }
    let hold_plan: Vec<serde_json::Value> = groups
        .iter()
        .map(|(tag, (estar_frac, labels))| {
            serde_json::json!({
                "tag": tag,
                "e_star": estar_frac,
                "corners": labels.iter().cloned().collect::<Vec<_>>(),
            })
        })
        .collect();

    serde_json::json!({
        "e_star_by_selection": e_star_by_selection,
        "binding_by_selection": binding_by_selection,
        "selection_status": selection_status,
        "all_open_e_star": all_open_estar,
        "hold_plan": hold_plan,
    })
}

pub fn run(args: RobustEquityArgs) -> Result<()> {
    let comparison_mode = if args.comparison.allow_unverified {
        eprintln!("WARNING: robust-equity is exploratory: unverified retained scores are allowed");
        "exploratory_unverified"
    } else {
        "receipts_required"
    };
    let m = parse_manifest(&args.manifest)?;
    let reservations = parse_reservations(args.reservations.as_deref())?;
    let grid = &m.grid;
    if grid.is_empty() {
        bail!("manifest declares no rt grid");
    }

    let base_text = std::fs::read_to_string(&m.base_plan)
        .with_context(|| format!("reading base plan {}", m.base_plan.display()))?;
    let base_val: serde_yaml::Value = serde_yaml::from_str(&base_text)
        .with_context(|| format!("parsing base plan {}", m.base_plan.display()))?;
    let facets: Vec<String> = base_val
        .get("uncertainty")
        .and_then(|u| u.as_sequence())
        .map(|s| {
            s.iter()
                .filter_map(|f| f.get("facet").and_then(|x| x.as_str()).map(str::to_string))
                .collect()
        })
        .unwrap_or_default();

    // The scored-corner label universe = ensemble labels × swept affects_estar
    // axes (ADR 0120): a swept axis (housing) scores as separate legs whose
    // labels ("baseline+rent") are NOT ensemble labels — classifying against
    // the raw ensemble silently dropped them (the 2026-07-09 bug: the E* table
    // came back buy-only, every |rent selection missing).
    let (axes_manifest, corner_facets) = crate::expand_uncertainty::axes_and_facets(&base_val)?;
    let labels: Vec<String> = expanded_corner_facets(&axes_manifest, &corner_facets)
        .into_keys()
        .collect();
    let scored: Vec<(String, PathBuf)> = labels
        .iter()
        .filter_map(|l| {
            m.scores
                .iter()
                .find(|(sl, _)| sl == l)
                .map(|(_, d)| (l.clone(), d.clone()))
        })
        .collect();
    let unscored: Vec<String> = labels
        .iter()
        .filter(|l| !m.scores.iter().any(|(sl, _)| sl == *l))
        .cloned()
        .collect();
    if scored.is_empty() {
        bail!("no scored corners in manifest [scores] match the ensemble labels");
    }

    // ---- Stage B: worst-case goal table + reservation prune ----
    // gm[(lab, rt)] = goal means; worst[rt][g] = min over scored corners.
    let mut gm: BTreeMap<(String, String), BTreeMap<String, f64>> = BTreeMap::new();
    for (lab, dir) in &scored {
        for rt in grid {
            let csv = read_csv(&corner_csv(dir, rt))?;
            gm.insert((lab.clone(), rt.clone()), csv.goal_means());
        }
    }
    let goalcols: Vec<String> = gm
        .get(&(scored[0].0.clone(), grid[0].clone()))
        .map(|m| m.keys().cloned().collect())
        .unwrap_or_default();
    let worst: BTreeMap<String, BTreeMap<String, f64>> = grid
        .iter()
        .map(|rt| {
            let row = goalcols
                .iter()
                .map(|g| {
                    let v = scored
                        .iter()
                        .map(|(lab, _)| gm[&(lab.clone(), rt.clone())][g])
                        .fold(f64::INFINITY, f64::min);
                    (g.clone(), v)
                })
                .collect();
            (rt.clone(), row)
        })
        .collect();
    let mut pruned: Vec<(String, Vec<Breach>)> = Vec::new();
    let mut egrid: Vec<String> = Vec::new();
    for rt in grid {
        let fails: Vec<Breach> = reservations
            .iter()
            .filter_map(|(g, &r)| {
                worst[rt]
                    .get(g)
                    .filter(|&&w| w < r)
                    .map(|&w| (g.clone(), r, w))
            })
            .collect();
        if fails.is_empty() {
            egrid.push(rt.clone());
        } else {
            pruned.push((rt.clone(), fails));
        }
    }
    if egrid.is_empty() {
        bail!("all rts pruned by reservations — relax one");
    }

    // ---- classify corners (ADR 0099 §3a): determinate (non-empty co-optimal
    //      cluster) vs INDETERMINATE (empty cluster — the JND knife-edge). Only
    //      determinate corners enter the headline minimax; indeterminate ones are
    //      reported as a fork, never folded into a confident E*. ----
    let mut corners: Vec<CornerP> = Vec::new();
    let mut indeterminate: Vec<IndeterminateCorner> = Vec::new();
    // INFEASIBLE corners (every rt fell to the essentials gate): no admissible
    // policy exists there, so they contribute NOTHING to any E* — not the
    // minimax, not a selection key (the viewer shows its annotated fallback),
    // not an indeterminate "priority fork" (there is no priority to resolve;
    // the world itself breaches the floor). Reported by label.
    let mut infeasible: Vec<String> = Vec::new();
    for (lab, dir) in &scored {
        match optimum_band(dir)? {
            CornerBand::Infeasible => infeasible.push(lab.clone()),
            CornerBand::Band(band) if band.is_empty() => {
                // Reachable t0-equity envelope over the acceptable grid (conservative).
                let eqs: Vec<f64> = egrid
                    .iter()
                    .map(|rt| {
                        read_csv(&corner_csv(dir, rt))
                            .map(|c| c.median_of("prescribed_equity_pct") * 100.0)
                    })
                    .collect::<Result<_>>()?;
                indeterminate.push(IndeterminateCorner {
                    label: lab.clone(),
                    equity_low: (eqs.iter().cloned().fold(f64::INFINITY, f64::min) * 10.0).round()
                        / 10.0,
                    equity_high: (eqs.iter().cloned().fold(f64::NEG_INFINITY, f64::max) * 10.0)
                        .round()
                        / 10.0,
                });
            }
            CornerBand::Band(band) => {
                corners.push(solve_corner(
                    lab,
                    dir,
                    band,
                    &egrid,
                    &m.base_plan,
                    &args.comparison,
                )?);
            }
        }
    }

    // ---- Plan-Viewer E* table + hold work-plan (ADR 0113) ----
    // Emit one E* per retirement selection + the narrowed-hold sweep plan, then
    // stop — this path replaces the old build_estar_table.py + run_estar_match.sh
    // grouping logic. Uses the SAME solved corners as the headline minimax.
    if args.plan_view_holds {
        let indet_labels: Vec<String> = indeterminate.iter().map(|ic| ic.label.clone()).collect();
        let mut out = plan_view_holds(
            &corners,
            &axes_manifest,
            &corner_facets,
            &indet_labels,
            &infeasible,
        );
        // Infeasible corners never enter a selection's minimax; the label list
        // rides along so assemble/viewer layers can say WHY a selection has no
        // E* opinion (floor breach, not a knife-edge).
        out["infeasible_corners"] = serde_json::json!(infeasible);
        out["comparison_mode"] = serde_json::json!(comparison_mode);
        println!("{}", serde_json::to_string_pretty(&out)?);
        return Ok(());
    }

    // ---- robust select: minimax over the determinate corners only ----
    let all_corners: Vec<&CornerP> = corners.iter().collect();
    let (estar, mx, r) = match minimax(&all_corners) {
        Some(v) => v,
        None => {
            // Every scored corner is indeterminate or infeasible — there is NO
            // robust E*. Report the forks/breaches and stop (ADR 0099 §3a).
            let out = serde_json::json!({
                "comparison_mode": comparison_mode,
                "E_star_pct": serde_json::Value::Null,
                "robust_e_star": "none — no determinate scored corner (all indeterminate or infeasible)",
                "indeterminate_corners": indeterminate,
                "infeasible_corners": infeasible,
                "unscored_corners": unscored,
                "feasible_band_pct": serde_json::Value::Null,
            });
            println!("{}", serde_json::to_string_pretty(&out)?);
            return Ok(());
        }
    };
    let emin = corners
        .iter()
        .map(|c| c.emin)
        .fold(f64::NEG_INFINITY, f64::max);
    let emax = corners.iter().map(|c| c.emax).fold(f64::INFINITY, f64::min);
    // binding = corner with the max regret at E* (first on ties, ensemble order).
    let binding_idx = (0..corners.len())
        .filter(|&i| r[i].is_some())
        .max_by(|&a, &b| r[a].unwrap().partial_cmp(&r[b].unwrap()).unwrap())
        .context("no feasible corner at E*")?;
    let bp = &corners[binding_idx];

    // ---- cost of uncertainty (dollars) ----
    // Among egrid rts that are sub-optimal (below eopt equity), the highest-equity
    // one carries the decisive dollar swing; scale it by how far E* sits below eopt.
    let mut cost = CostOfUncertainty {
        dollars: None,
        goal: None,
        kind: None,
    };
    let sub: Vec<(f64, &crate::goal_diff::DecisiveGoal)> = (0..egrid.len())
        .filter(|&i| !bp.band.contains(&egrid[i]) && bp.ladder[i] < bp.eopt)
        .map(|i| (bp.ladder[i], &bp.meta[i]))
        .collect();
    if let Some((e_lo, dg)) = sub
        .iter()
        .cloned()
        .max_by(|a, b| a.0.partial_cmp(&b.0).unwrap())
    {
        if let Some(d_lo) = dg.dollars {
            if bp.eopt > e_lo {
                let frac = ((bp.eopt - estar) / (bp.eopt - e_lo)).max(0.0);
                cost = CostOfUncertainty {
                    dollars: Some((d_lo * frac).round() as i64),
                    goal: dg.goal_id.clone(),
                    kind: Some(dg.kind.clone()),
                };
            }
        }
    }

    // ---- unscored estate companion: terminal-wealth swing eopt vs E* ----
    let tw_lad: Vec<f64> = egrid
        .iter()
        .map(|rt| read_csv(&corner_csv(&bp.dir, rt)).map(|c| c.median_of("terminal_wealth")))
        .collect::<Result<_>>()?;
    let estate_delta =
        (interp(&bp.ladder, &tw_lad, bp.eopt) - interp(&bp.ladder, &tw_lad, estar)).round() as i64;

    // ---- emit ----
    let plan_md5 = {
        use sha2::{Digest, Sha256};
        // PoC stamps md5[:12]; we stamp a sha256 prefix (md5 not a workspace dep).
        let mut h = Sha256::new();
        h.update(base_text.as_bytes());
        format!("{:x}", h.finalize())[..12].to_string()
    };
    let per_instance_regret: BTreeMap<String, serde_json::Value> = corners
        .iter()
        .enumerate()
        .map(|(i, c)| {
            (
                c.label.clone(),
                match r[i] {
                    Some(v) => serde_json::json!((v * 1000.0).round() / 1000.0),
                    None => serde_json::json!("infeasible"),
                },
            )
        })
        .collect();
    let per_instance_eopt: BTreeMap<String, f64> = corners
        .iter()
        .map(|c| (c.label.clone(), (c.eopt * 10.0).round() / 10.0))
        .collect();

    let result = serde_json::json!({
        "comparison_mode": comparison_mode,
        "E_star_pct": (estar * 10.0).round() / 10.0,
        "binding_instance": bp.label,
        "minimax_regret_jnd": (mx * 1000.0).round() / 1000.0,
        "cost_of_uncertainty": cost,
        "estate_delta_unscored": estate_delta,
        "feasible_band_pct": [(emin * 10.0).round() / 10.0, (emax * 10.0).round() / 10.0],
        "reservations": reservations,
        "rts_pruned_by_reservations": pruned.iter().map(|(rt, _)| rt.clone()).collect::<Vec<_>>(),
        "per_instance_regret_jnd": per_instance_regret,
        "per_instance_t0_equity_at_optimum_pct": per_instance_eopt,
        "indeterminate_corners": indeterminate,
        "infeasible_corners": infeasible,
        "unscored_corners": unscored,
        "provenance": {
            "base_plan": m.base_plan.display().to_string(),
            "facets": facets,
            "strategy": m.strategy,
            "ess_tol": m.ess_tol,
            "grid": grid,
            "plan_sha256_12": plan_md5,
            "reservations": reservations,
        },
    });

    if args.json {
        println!("{}", serde_json::to_string_pretty(&result)?);
        return Ok(());
    }

    // ASCII report
    println!("{}", "=".repeat(76));
    println!(
        "ROBUST-EQUITY (ADR 0099)  ·  facets: {}  ·  {}",
        facets.join(", "),
        m.strategy.as_deref().unwrap_or("")
    );
    println!(
        "ensemble from {}'s uncertainty block: {} corners",
        m.base_plan.display(),
        labels.len()
    );
    println!("{}", "=".repeat(76));
    if !unscored.is_empty() {
        println!(
            "  ⚠ UNSCORED corners (need a box run): {}",
            unscored.join(", ")
        );
    }
    if !indeterminate.is_empty() {
        println!(
            "  ⚠ INDETERMINATE corners (empty co-optimal cluster — leximin knife-edge;\n\
             \x20   excluded from E*, a PRIORITY decision to resolve, not a dollar amount):"
        );
        for ic in &indeterminate {
            println!(
                "      {:34} reachable t0 equity {:.1}% .. {:.1}%",
                ic.label, ic.equity_low, ic.equity_high
            );
        }
    }
    if !infeasible.is_empty() {
        println!(
            "  ⚠ INFEASIBLE corners (every rt fell to the essentials gate — the world\n\
             \x20   itself breaches the floor; excluded from E*, a PLAN decision to resolve):"
        );
        for lab in &infeasible {
            println!("      {lab}");
        }
    }
    if !pruned.is_empty() {
        for (rt, fails) in &pruned {
            let why = fails
                .iter()
                .map(|(g, r, w)| format!("{g} {w:.3}<{r:.3}"))
                .collect::<Vec<_>>()
                .join("; ");
            println!("    pruned {rt}: {why}");
        }
    } else if !reservations.is_empty() {
        println!("    reservations cleared by every rt — pruned nothing");
    }
    println!(
        "\ntpawg-feasible-in-ALL-scored-corners (after reservations): {emin:.1}% .. {emax:.1}%"
    );
    for c in &corners {
        println!(
            "   {:36} optimal t0 equity {:5.1}%   (rt band {:?})",
            c.label, c.eopt, c.band
        );
    }
    println!(
        "\n>>> HOLD TODAY:  E* = {estar:.1}% equity   (binding corner: {})",
        bp.label
    );
    if let Some(d) = cost.dollars {
        println!(
            "\n    COST OF UNCERTAINTY ≈ ${} {}  ({}, worst case {})",
            grouped(d),
            cost.kind.as_deref().unwrap_or(""),
            cost.goal.as_deref().unwrap_or(""),
            bp.label
        );
        println!("      -> 0 the instant you decide.");
    }
    println!(
        "    UNSCORED estate companion: also moves median terminal wealth ≈ ${} (not a goal)",
        grouped(estate_delta)
    );
    Ok(())
}

/// Thousands-grouped signed integer (Rust format strings have no grouping).
fn grouped(x: i64) -> String {
    let sign = if x < 0 { "-" } else { "" };
    let digits = x.abs().to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().rev().enumerate() {
        if i > 0 && i % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    format!("{sign}{}", out.chars().rev().collect::<String>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn interp_clamps_and_lerps() {
        let xs = [10.0, 20.0, 40.0];
        let ys = [0.0, 2.0, 6.0];
        assert_eq!(interp(&xs, &ys, 5.0), 0.0); // clamp low
        assert_eq!(interp(&xs, &ys, 50.0), 6.0); // clamp high
        assert_eq!(interp(&xs, &ys, 20.0), 2.0); // knot
        assert_eq!(interp(&xs, &ys, 15.0), 1.0); // mid first seg
        assert_eq!(interp(&xs, &ys, 30.0), 4.0); // mid second seg
    }

    #[test]
    fn rt_num_parses_suffix() {
        assert_eq!(rt_num("rt18"), 18);
        assert_eq!(rt_num("rt8"), 8);
        assert!(rt_num("garbage") == i64::MAX);
    }

    #[test]
    fn grouped_thousands() {
        assert_eq!(grouped(123456), "123,456");
        assert_eq!(grouped(-1234567), "-1,234,567");
        assert_eq!(grouped(42), "42");
        assert_eq!(grouped(0), "0");
    }

    #[test]
    fn manifest_parses_paths_relative_to_its_dir() {
        let dir = std::env::temp_dir().join("adr0099_manifest_test");
        std::fs::create_dir_all(&dir).unwrap();
        let mpath = dir.join("m.toml");
        std::fs::write(
            &mpath,
            "base_plan = \"sub/plan.yaml\"  # comment\n\
             strategy = \"tpawg\"\n\
             ess_tol = 8742.77\n\
             grid = [\"rt14\", \"rt16\"]\n\
             [scores]\n\
             baseline = \"out/baseline\"\n\
             \"a+b\" = \"out/ab\"\n",
        )
        .unwrap();
        let m = parse_manifest(&mpath).unwrap();
        assert_eq!(m.base_plan, dir.join("sub/plan.yaml"));
        assert_eq!(m.strategy.as_deref(), Some("tpawg"));
        assert_eq!(m.ess_tol.as_deref(), Some("8742.77"));
        assert_eq!(m.grid, vec!["rt14", "rt16"]);
        assert_eq!(m.scores.len(), 2);
        assert_eq!(
            m.scores[0],
            ("baseline".to_string(), dir.join("out/baseline"))
        );
        assert_eq!(m.scores[1], ("a+b".to_string(), dir.join("out/ab")));
    }

    fn corner(label: &str, ladder: Vec<f64>, defs: Vec<f64>) -> CornerP {
        let n = ladder.len();
        let emin = ladder.iter().cloned().fold(f64::INFINITY, f64::min);
        let emax = ladder.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        CornerP {
            label: label.into(),
            dir: PathBuf::from("."),
            band: vec!["rt".into()],
            ladder,
            defs,
            meta: vec![crate::goal_diff::DecisiveGoal::default(); n],
            emax,
            emin,
            eopt: emax,
        }
    }

    #[test]
    fn minimax_empty_corners_is_none() {
        // Every scored corner indeterminate ⇒ no determinate corner ⇒ no robust E*.
        assert!(minimax(&[]).is_none());
    }

    #[test]
    fn minimax_balances_opposed_deficits() {
        // A's deficit falls with E, B's rises — symmetric ⇒ worst-case minimized at
        // the midpoint where both regrets equal 1.0.
        let a = corner("a", vec![40.0, 60.0, 80.0], vec![2.0, 1.0, 0.0]);
        let b = corner("b", vec![40.0, 60.0, 80.0], vec![0.0, 1.0, 2.0]);
        let (e, mx, r) = minimax(&[&a, &b]).unwrap();
        assert!((e - 60.0).abs() < 0.2, "E* = {e}");
        assert!((mx - 1.0).abs() < 0.05, "worst regret = {mx}");
        assert_eq!(r.len(), 2);
    }

    #[test]
    fn minimax_respects_the_lower_emax_ceiling() {
        // B tops out at 60 (lower ceiling); E* must not exceed 60 even though A's
        // deficit keeps falling above it — above 60, B reads infeasible and would
        // escape its constraint (ADR 0099 §3a).
        let a = corner("a", vec![40.0, 60.0, 80.0], vec![3.0, 2.0, 0.0]);
        let b = corner("b", vec![40.0, 50.0, 60.0], vec![2.0, 1.0, 0.0]);
        let (e, _mx, _r) = minimax(&[&a, &b]).unwrap();
        assert!(e <= 60.0 + 1e-6, "E* = {e} overshot the binding ceiling 60");
    }

    fn facet_map(v: serde_json::Value) -> serde_json::Map<String, serde_json::Value> {
        v.as_object().unwrap().clone()
    }

    #[test]
    fn plan_view_holds_tables_the_selections_and_groups_the_narrowed_holds() {
        // One affects_estar axis (retirement) with two values; two scored representative
        // corners whose regret curves make each singleton selection pick a distinct
        // E* (baseline→80, retirement_ret→40) and the all-open minimax land at 60.
        let corners = vec![
            corner("baseline", vec![40.0, 60.0, 80.0], vec![2.0, 1.0, 0.0]),
            corner(
                "retirement_ret",
                vec![40.0, 60.0, 80.0],
                vec![0.0, 1.0, 2.0],
            ),
        ];
        let axes = serde_json::json!([
            { "key": "retirement", "affects_estar": true, "values": [{ "id": 2047 }, { "id": 2027 }] }
        ]);
        // corner_facets includes family variants NOT among the scored corners —
        // they don't move E* but MUST ride the hold-plan corners for their group.
        let mut cf = BTreeMap::new();
        cf.insert(
            "baseline".to_string(),
            facet_map(serde_json::json!({ "retirement": 2047 })),
        );
        cf.insert(
            "retirement_ret".to_string(),
            facet_map(serde_json::json!({ "retirement": 2027 })),
        );
        cf.insert(
            "fam3".to_string(),
            facet_map(serde_json::json!({ "retirement": 2047, "family": 3 })),
        );
        cf.insert(
            "retirement_ret+fam3".to_string(),
            facet_map(serde_json::json!({ "retirement": 2027, "family": 3 })),
        );

        let out = plan_view_holds(&corners, &axes, &cf, &[], &[]);

        // E* table keyed by sorted value-id lists (the web's eStarKey format).
        let ebs = &out["e_star_by_selection"];
        assert_eq!(ebs["2047"], serde_json::json!(80.0));
        assert_eq!(ebs["2027"], serde_json::json!(40.0));
        assert_eq!(ebs["2027,2047"], serde_json::json!(60.0));
        assert_eq!(out["all_open_e_star"], serde_json::json!(60.0));

        // hold-plan: one group per narrowed hold (all-open excluded), tag = "%.1f",
        // corners = EVERY ensemble corner in play (family variants included), sorted.
        let plan = out["hold_plan"].as_array().unwrap();
        assert_eq!(plan.len(), 2);
        let by_tag = |t: &str| {
            plan.iter()
                .find(|e| e["tag"] == serde_json::json!(t))
                .unwrap()
        };
        assert_eq!(by_tag("80.0")["e_star"], serde_json::json!(0.8));
        assert_eq!(
            by_tag("80.0")["corners"],
            serde_json::json!(["baseline", "fam3"])
        );
        assert_eq!(by_tag("40.0")["e_star"], serde_json::json!(0.4));
        assert_eq!(
            by_tag("40.0")["corners"],
            serde_json::json!(["retirement_ret", "retirement_ret+fam3"])
        );
    }

    #[test]
    fn optimum_band_reads_the_infeasible_marker() {
        // A goalrank.json with `infeasible: true` (every rt fell to the
        // essentials gate) classifies as Infeasible — never an empty band
        // (which would misread as an indeterminate priority fork).
        let dir = std::env::temp_dir().join(format!("re_infeasible_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("goalrank.json"),
            r#"{"co_optimal": [], "candidates": [], "infeasible": true}"#,
        )
        .unwrap();
        assert!(matches!(
            optimum_band(&dir).unwrap(),
            CornerBand::Infeasible
        ));
        std::fs::write(
            dir.join("goalrank.json"),
            r#"{"co_optimal": ["rt22", "rt18"]}"#,
        )
        .unwrap();
        let CornerBand::Band(band) = optimum_band(&dir).unwrap() else {
            panic!("expected a band");
        };
        assert_eq!(band, vec!["rt18".to_string(), "rt22".to_string()]);
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn selection_status_classifies_dead_vs_livable_vs_solved() {
        // One retirement axis × one tenure axis; scored corners: work+buy
        // determinate, retire+buy INFEASIBLE (floor breach), retire+rent
        // INDETERMINATE (knife-edge), work+rent determinate.
        let corners = vec![
            corner("work_buy", vec![40.0, 60.0, 80.0], vec![2.0, 1.0, 0.0]),
            corner("work_rent", vec![40.0, 60.0, 80.0], vec![0.0, 1.0, 2.0]),
        ];
        let axes = serde_json::json!([
            { "key": "retirement", "affects_estar": true,
              "values": [{ "id": 2047 }, { "id": 2027 }] },
            { "key": "housing", "affects_estar": true,
              "values": [{ "id": "buy" }, { "id": "rent" }] }
        ]);
        let mut cf = BTreeMap::new();
        for (lab, retirement, housing) in [
            ("work_buy", 2047, "buy"),
            ("work_rent", 2047, "rent"),
            ("ret_buy", 2027, "buy"),
            ("ret_rent", 2027, "rent"),
        ] {
            cf.insert(
                lab.to_string(),
                facet_map(serde_json::json!({ "retirement": retirement, "housing": housing })),
            );
        }
        let out = plan_view_holds(
            &corners,
            &axes,
            &cf,
            &["ret_rent".to_string()],
            &["ret_buy".to_string()],
        );
        let st = out["selection_status"].as_object().unwrap();
        // Fully-committed dead world: every scored corner breaches → infeasible.
        assert_eq!(st["2027|buy"], serde_json::json!("infeasible"));
        // Same retirement with tenure OPEN: the rent leg is livable-but-tied,
        // so the selection is INDETERMINATE, never dead — the household can
        // still steer out (graying must not claim
        // "you can't retire early").
        assert_eq!(st["2027|buy,rent"], serde_json::json!("indeterminate"));
        assert_eq!(st["2027|rent"], serde_json::json!("indeterminate"));
        // Determinate selections say so.
        assert_eq!(st["2047|buy"], serde_json::json!("determinate"));
        assert_eq!(st["2027,2047|buy,rent"], serde_json::json!("determinate"));
        // The E* table itself is untouched: no key for non-determinate.
        let ebs = out["e_star_by_selection"].as_object().unwrap();
        assert!(ebs.get("2027|buy").is_none());
        assert!(ebs.get("2027|buy,rent").is_none());
    }

    #[test]
    fn plan_view_holds_omits_selections_with_no_determinate_corner() {
        // An infeasible corner never reaches plan_view_holds (run() filters it
        // out of the determinate set) — a selection whose ONLY corner was
        // infeasible must be ABSENT from the table (the viewer then shows its
        // annotated fallback), never 0 or a stale value. Here the rent leg is
        // missing (classified infeasible upstream): "2047|rent" has no key.
        let corners = vec![corner(
            "baseline",
            vec![40.0, 60.0, 80.0],
            vec![2.0, 1.0, 0.0],
        )];
        let axes = serde_json::json!([
            { "key": "retirement", "affects_estar": true, "values": [{ "id": 2047 }] },
            { "key": "housing", "affects_estar": true,
              "values": [{ "id": "buy" }, { "id": "rent" }] }
        ]);
        let mut cf = BTreeMap::new();
        cf.insert(
            "baseline".to_string(),
            facet_map(serde_json::json!({ "retirement": 2047 })),
        );
        let out = plan_view_holds(&corners, &axes, &cf, &[], &[]);
        let ebs = out["e_star_by_selection"].as_object().unwrap();
        assert_eq!(ebs.get("2047|buy"), Some(&serde_json::json!(80.0)));
        assert!(
            ebs.get("2047|rent").is_none(),
            "no determinate corner ⇒ no key"
        );
        // buy leg still governs the mixed selection alone.
        assert_eq!(ebs.get("2047|buy,rent"), Some(&serde_json::json!(80.0)));
    }

    #[test]
    fn plan_view_holds_crosses_a_swept_axis_into_the_selection_space() {
        // ADR 0120: housing is affects_estar but NOT an uncertainty facet — no
        // ensemble corner carries a `housing` key. The scored corners arrive as
        // separate tenure legs: bare label = first declared value (buy),
        // `+rent` = the second. Ruling out a tenure must move E*; hold-plan
        // corners stay BASE ensemble labels (the sweep re-sims both legs).
        let corners = vec![
            corner("baseline", vec![40.0, 60.0, 80.0], vec![2.0, 1.0, 0.0]),
            corner("baseline+rent", vec![40.0, 60.0, 80.0], vec![0.0, 1.0, 2.0]),
        ];
        let axes = serde_json::json!([
            { "key": "retirement", "affects_estar": true, "values": [{ "id": 2047 }] },
            { "key": "housing", "affects_estar": true,
              "values": [{ "id": "buy" }, { "id": "rent" }] }
        ]);
        let mut cf = BTreeMap::new();
        cf.insert(
            "baseline".to_string(),
            facet_map(serde_json::json!({ "retirement": 2047 })),
        );
        cf.insert(
            "fam3".to_string(),
            facet_map(serde_json::json!({ "retirement": 2047, "family": 3 })),
        );

        let out = plan_view_holds(&corners, &axes, &cf, &[], &[]);
        let ebs = &out["e_star_by_selection"];
        // commit to buy → the buy leg's optimum; to rent → the rent leg's;
        // tenure open → the minimax across both legs.
        assert_eq!(ebs["2047|buy"], serde_json::json!(80.0));
        assert_eq!(ebs["2047|rent"], serde_json::json!(40.0));
        assert_eq!(ebs["2047|buy,rent"], serde_json::json!(60.0));
        assert_eq!(out["all_open_e_star"], serde_json::json!(60.0));

        // Narrowed groups name BASE ensemble labels (incl. unscored family
        // variants), never tenure-suffixed ones.
        let plan = out["hold_plan"].as_array().unwrap();
        assert_eq!(plan.len(), 2);
        for entry in plan {
            assert_eq!(
                entry["corners"],
                serde_json::json!(["baseline", "fam3"]),
                "hold-plan corners are tenure-free ensemble labels"
            );
        }
    }

    #[test]
    fn reservations_parse_and_skip_comments() {
        let dir = std::env::temp_dir().join("adr0099_res_test");
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("r.toml");
        std::fs::write(
            &p,
            "# header\n[res]\nintl_travel = 0.8\ngift = 0.55  # inline\n",
        )
        .unwrap();
        let res = parse_reservations(Some(&p)).unwrap();
        assert_eq!(res.get("intl_travel"), Some(&0.8));
        assert_eq!(res.get("gift"), Some(&0.55));
        assert_eq!(res.len(), 2);
        assert!(parse_reservations(None).unwrap().is_empty());
    }
}
