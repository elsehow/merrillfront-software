//! `finplan goal-diff` — JND-normalized, CRN-paired two-plan goal-achievement
//! diff (ADR 0088).
//!
//! Sibling to `goal-rank`: where `goal-rank` ranks N candidates and reports the
//! leximin co-optimal cluster, `goal-diff` explains the pairwise difference
//! between EXACTLY TWO plans — what changes, by how much, and how the shared household comparator resolves it. Like `goal-rank` it is an offline reducer over the
//! retained per-path goal scores (`score --emit_goal_scorecard
//! --goal_scores_per_path_csv`); no re-simulation.
//!
//! Per goal, over the two candidates' COMMON seeds (CRN), it reports the paired
//! delta on two independent gates (ADR 0088):
//!
//! - **material** — `|Δ| > JND` (large enough to decide at the priority stage).
//! - **real** — the 95% CI of the *paired* delta excludes 0 (CRN cancels the shared
//!   market/mortality variance, so the paired CI is far tighter than the per-arm SEs).
//!
//! The common axis is `Δ ÷ JND` — dimensionless, comparable across goals, and NOT
//! a cross-goal weight (each goal self-calibrates against its own JND).

use anyhow::{Context, bail};
use rust_decimal::prelude::ToPrimitive;
use scoring::{GoalPlan, GoalUnit};
use std::collections::{BTreeSet, HashMap};
use std::path::PathBuf;

use crate::stats::median;
#[derive(clap::Args)]
pub struct GoalDiffArgs {
    /// Plan YAML — read for its `goals:` stack (priority/JND/unit/binds) and the
    /// bound flexible-line dollar amounts used for native-unit consequences.
    #[arg(long)]
    pub plan: PathBuf,

    /// A candidate: `LABEL=path/to/goal_scores.csv` (the per-path scores CSV
    /// `score --emit_goal_scorecard --goal_scores_per_path_csv` writes). EXACTLY
    /// TWO, order significant: the diff is reported as `second − first`
    /// ("second vs first").
    #[arg(long = "candidate", value_parser = parse_candidate, required = true)]
    pub candidates: Vec<(String, PathBuf)>,

    /// Number of predeclared pairs in this comparison family; adjusts improvement evidence only.
    #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u32).range(1..))]
    pub comparison_family_pairs: u32,

    /// Emit the diff as JSON instead of the ASCII chart.
    #[arg(long)]
    pub compact: bool,
    #[command(flatten)]
    pub comparison: crate::score_provenance::ComparisonOptions,
}

fn parse_candidate(s: &str) -> Result<(String, PathBuf), String> {
    let (label, path) = s
        .split_once('=')
        .ok_or_else(|| format!("expected LABEL=path, got {s:?}"))?;
    if label.is_empty() {
        return Err(format!("empty label in {s:?}"));
    }
    Ok((label.to_string(), PathBuf::from(path)))
}

// ---------------------------------------------------------------------------
// Per-goal paired statistics (pure — unit-tested)
// ---------------------------------------------------------------------------

/// The paired-delta statistics for one goal, plus its two-gate classification.
#[derive(Debug, Clone)]
struct GoalStat {
    delta: f64,
    ci95: f64,
    delta_jnd: f64,
    material: bool,
    real: bool,
}

/// Paired delta `b − a` (aligned element-wise — callers pass common-seed-ordered
/// vectors), with the 95% CI of the *paired* difference and the JND-normalized
/// magnitude + two-gate classification. `a`/`b` must be equal length ≥ 2.
fn paired_diff(a: &[f64], b: &[f64], jnd: f64) -> GoalStat {
    let (delta, variance) = scoring::paired_moments(b, a);
    let ci95 = 1.96 * (variance / a.len() as f64).sqrt();
    GoalStat {
        delta,
        ci95,
        delta_jnd: delta / jnd,
        material: delta.abs() > jnd,
        real: delta.abs() - ci95 > 0.0,
    }
}

/// Native-unit human consequence for a delta, given the goal's unit and (for
/// `FractionOfCostFunded`) the resolved annual USD of its bound flexible lines.
fn consequence(unit: &GoalUnit, delta: f64, annual_usd: Option<(f64, bool)>) -> String {
    match unit {
        GoalUnit::FractionOfTimesFunded { available, .. } => {
            format!("{:+.1} of {} times", delta * *available as f64, available)
        }
        GoalUnit::FractionOfClaimantsCleared { claimants, .. } => {
            format!(
                "{:+.2} of {} claimants",
                delta * *claimants as f64,
                claimants
            )
        }
        GoalUnit::FractionOfPeriodsCovered { .. } => format!("{:+.1}% of periods", delta * 100.0),
        GoalUnit::PNoSustainedBreach { .. } => format!("{:+.1} pp of paths", delta * 100.0),
        GoalUnit::FractionOfCostFunded => match annual_usd {
            // Recurring lines → a per-year flow; one-shot lines (start==end year,
            // e.g. a gift at age 30) → a single lump, NOT a $/yr rate.
            Some((amt, true)) => format!(
                "{:+.1}% of cost (≈ {} $/yr)",
                delta * 100.0,
                grouped_dollars(delta * amt)
            ),
            Some((amt, false)) => format!(
                "{:+.1}% of cost (≈ {} $ one-shot)",
                delta * 100.0,
                grouped_dollars(delta * amt)
            ),
            None => format!("{:+.1}% of cost", delta * 100.0),
        },
    }
}

/// Signed dollar amount with thousands separators (Rust format strings have no
/// `,` grouping): `1234.5 → "+1,234"`, `-1234.5 → "-1,234"`.
fn grouped_dollars(x: f64) -> String {
    let sign = if x < 0.0 { "-" } else { "+" };
    let mag = x.abs().round() as u64;
    let digits = mag.to_string();
    let mut out = String::new();
    for (i, ch) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    format!("{sign}{out}")
}

// ---------------------------------------------------------------------------
// Dominance verdict (pure — unit-tested)
// ---------------------------------------------------------------------------
// ASCII bar field
// ---------------------------------------------------------------------------

const JND_SCALE: usize = 6; // chars per JND unit
const JND_MAX: f64 = 3.0; // axis half-range, in JND
const HALF: usize = JND_SCALE * (JND_MAX as usize); // 18 cols each side

/// One goal's diverging bar in JND units. Center `│`; the ±1-JND deadband is
/// dotted (`·`); the bar is bold `█` when the difference is REAL (CI excludes 0)
/// and light `░` when it is a tie (within CI). Overflow past ±`JND_MAX` is capped
/// with an arrow.
fn bar_field(delta_jnd: f64, real: bool) -> String {
    let glyph = if real { '█' } else { '░' };
    let mut cells = vec![' '; 2 * HALF + 1];
    let c = HALF;
    for k in 1..=JND_SCALE {
        cells[c - k] = '·';
        cells[c + k] = '·';
    }
    cells[c] = '│';
    let mag = ((delta_jnd.abs() * JND_SCALE as f64).round() as usize).min(HALF);
    let overflow = delta_jnd.abs() > JND_MAX;
    if delta_jnd >= 0.0 {
        for k in 1..=mag {
            cells[c + k] = glyph;
        }
        if overflow {
            cells[2 * HALF] = '►';
        }
    } else {
        for k in 1..=mag {
            cells[c - k] = glyph;
        }
        if overflow {
            cells[0] = '◄';
        }
    }
    cells.into_iter().collect()
}

/// The JND ruler aligned to [`bar_field`].
fn ruler() -> String {
    let mut cells = vec![' '; 2 * HALF + 1];
    for j in -(JND_MAX as i32)..=(JND_MAX as i32) {
        let pos = (HALF as i32 + j * JND_SCALE as i32) as usize;
        let d = j.unsigned_abs().to_string();
        cells[pos] = d.chars().next().unwrap();
    }
    cells.into_iter().collect()
}

// ---------------------------------------------------------------------------
// Candidate CSV (seed-keyed, for CRN pairing)
// ---------------------------------------------------------------------------

struct Cand {
    /// seed → goal scores (priority order, aligned to `goal_ids`).
    goals: HashMap<u64, Vec<f64>>,
    /// seed → (terminal_wealth, prescribed_equity_pct, essential_shortfall).
    aux: HashMap<u64, [Option<f64>; 3]>,
}

fn read_candidate(label: &str, path: &std::path::Path, goal_ids: &[&str]) -> anyhow::Result<Cand> {
    let text = std::fs::read_to_string(path)
        .with_context(|| format!("reading candidate {label} {}", path.display()))?;
    parse_candidate_scores(label, &text, goal_ids)
}

fn parse_candidate_scores(label: &str, text: &str, goal_ids: &[&str]) -> anyhow::Result<Cand> {
    let mut lines = text.lines();
    let header = lines.next().context("empty CSV (no header)")?;
    let cols: Vec<&str> = header.split(',').map(|c| c.trim()).collect();
    crate::score_csv::validate_columns(&cols)?;
    let col_of: HashMap<&str, usize> = cols.iter().enumerate().map(|(i, c)| (*c, i)).collect();
    let idx = |name: &str| {
        col_of
            .get(name)
            .copied()
            .ok_or_else(|| anyhow::anyhow!("candidate {label}: CSV missing column {name:?}"))
    };
    let seed_i = idx("seed")?;
    let goal_idx: Vec<usize> = goal_ids
        .iter()
        .map(|id| idx(id))
        .collect::<anyhow::Result<_>>()?;
    // Aux columns are optional (the price footer is best-effort).
    let tw_i = idx("terminal_wealth").ok();
    let eq_i = idx("prescribed_equity_pct").ok();
    let ess_i = idx("essential_shortfall").ok();

    let mut goals = HashMap::new();
    let mut aux = HashMap::new();
    for (lineno, line) in lines.enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split(',').collect();
        let field = |i: usize| -> anyhow::Result<&str> {
            f.get(i)
                .copied()
                .ok_or_else(|| anyhow::anyhow!("candidate {label}: row {} short", lineno + 2))
        };
        let get = |i| crate::score_csv::finite_number(field(i)?);
        let seed = crate::score_csv::parse_seed(field(seed_i)?)?;
        let row: Vec<f64> = goal_idx
            .iter()
            .map(|&c| crate::score_csv::goal_score(field(c)?))
            .collect::<anyhow::Result<_>>()?;
        if goals.insert(seed, row).is_some() {
            bail!(
                "candidate {label}: duplicate seed {seed} at row {}",
                lineno + 2
            );
        }
        let pick = |i: Option<usize>| -> anyhow::Result<Option<f64>> {
            match i {
                Some(i) if !field(i)?.trim().is_empty() => get(i).map(Some),
                _ => Ok(None),
            }
        };
        aux.insert(seed, [pick(tw_i)?, pick(eq_i)?, pick(ess_i)?]);
    }
    if goals.is_empty() {
        bail!("candidate {label}: no path rows");
    }
    Ok(Cand { goals, aux })
}

fn price_footer(c: &Cand, common: &[u64]) -> (Option<f64>, Option<f64>, Option<f64>) {
    let values = |column| {
        common
            .iter()
            .map(|seed| c.aux[seed][column])
            .collect::<Option<Vec<f64>>>()
    };
    let equity = values(1).map(|v| v.iter().sum::<f64>() / v.len() as f64 * 100.0);
    (equity, values(0).map(median), values(2).map(median))
}

fn price_line(
    a_label: &str,
    a: Option<f64>,
    b_label: &str,
    b: Option<f64>,
    scale: f64,
    unit: &str,
) -> String {
    let display = |v: Option<f64>| {
        v.map(|v| format!("{:.1} {unit}", v / scale))
            .unwrap_or_else(|| "unavailable".into())
    };
    let change = match (a, b) {
        (Some(a), Some(b)) => format!(" ({:+.1} {unit})", (b - a) / scale),
        _ => String::new(),
    };
    format!(
        "{a_label} {} → {b_label} {}{change}",
        display(a),
        display(b)
    )
}

// ---------------------------------------------------------------------------
// Bound-line USD resolution (for FractionOfCostFunded consequences)
// ---------------------------------------------------------------------------

/// Sum of the goal's bound flexible lines' USD-numéraire amounts (CAD converted
/// at the path-independent `FX_BASE_LEVEL` anchor, as the scorer's buffer-sizing
/// does), plus whether the goal is a *recurring* flow vs a one-shot lump. The
/// flag is `true` if ANY bound line spans more than one year (recurring → the
/// amount is a per-year rate); `false` only when every bound line is one-shot
/// (start year == end year, e.g. a gift at age 30 → the amount is a single lump).
/// `None` if no bound line resolves — then the consequence falls back to
/// `% of cost`.
fn goal_annual_usd(
    plan: &GoalPlan,
    flex_usd: &HashMap<String, (f64, bool)>,
) -> Option<(f64, bool)> {
    let mut total = 0.0;
    let mut any = false;
    let mut recurring = false;
    for b in &plan.bindings {
        for line in &b.lines {
            if let Some((amt, line_recurring)) = flex_usd.get(line) {
                total += amt;
                recurring |= *line_recurring;
                any = true;
            }
        }
    }
    any.then_some((total, recurring))
}

/// Map each flexible line name → (USD amount, is_recurring). A line is one-shot
/// when it names an explicit single year (`start_year == Some(end_year)`); any
/// multi-year span (incl. an absent `start_year`, which means "always active
/// through `end_year`") is recurring.
fn flexible_usd_by_line(schema: &plan_loader::schema::Plan) -> HashMap<String, (f64, bool)> {
    use plan_loader::schema::CurrencyYaml;
    let cad_per_usd = market::historical::fx::FX_BASE_LEVEL
        .to_f64()
        .unwrap_or(1.0);
    schema
        .expenses
        .flexible
        .iter()
        .map(|l| {
            let usd = match l.currency.unwrap_or_default() {
                CurrencyYaml::Cad => l.amount_per_yr / cad_per_usd,
                CurrencyYaml::Usd => l.amount_per_yr,
            };
            let recurring = l.start_year != Some(l.end_year);
            (l.name.clone(), (usd, recurring))
        })
        .collect()
}

// ---------------------------------------------------------------------------
// In-process decisive-goal core (reused by `robust-equity`, ADR 0099)
// ---------------------------------------------------------------------------

/// The leximin-decisive goal of a two-candidate diff: the FIRST goal in priority
/// order that is both `material` and `real` (ADR 0088). `robust-equity` uses its
/// JND deficit as the per-corner regret and its native-unit dollar swing as the
/// cost-of-uncertainty — computed IN-PROCESS rather than shelling out to the
/// `goal-diff` binary (the PoC's `subprocess` call).
#[derive(Debug, Clone, Default)]
pub(crate) struct DecisiveGoal {
    /// `|Δ ÷ JND|` of the decisive goal (0.0 if no goal is material ∧ real).
    pub delta_jnd: f64,
    /// The decisive goal's id (`None` if none qualifies).
    pub goal_id: Option<String>,
    /// `|dollar swing|` for a `FractionOfCostFunded` goal (`None` otherwise).
    pub dollars: Option<f64>,
    /// `"one-shot"` (single lump) or `"/yr"` (recurring flow); `""` when no dollar
    /// consequence applies. Mirrors `goal-diff`'s consequence kind.
    pub kind: String,
}

/// Structured native-unit dollar consequence (parallel to [`consequence`], which
/// formats it for display). `robust-equity` needs the raw number + kind, not the
/// rendered string the PoC regex-parsed back out.
fn dollars_and_kind(
    unit: &GoalUnit,
    delta: f64,
    annual_usd: Option<(f64, bool)>,
) -> (Option<f64>, String) {
    match (unit, annual_usd) {
        (GoalUnit::FractionOfCostFunded, Some((amt, recurring))) => (
            Some((delta * amt).abs()),
            if recurring {
                "/yr".to_string()
            } else {
                "one-shot".to_string()
            },
        ),
        _ => (None, String::new()),
    }
}

/// Compute the decisive goal of `cand` vs `ref` over their CRN-common seeds. The
/// magnitude is order-independent (we take `|Δ|`), so caller-passed orientation
/// doesn't matter. The base plan loads from its own directory (its `lots_file:`
/// resolve there); pass the canonical `base_plan`, not an instance.
pub(crate) fn decisive_goal(
    plan_path: &std::path::Path,
    cand_csv: &std::path::Path,
    ref_csv: &std::path::Path,
    comparison: &crate::score_provenance::ComparisonOptions,
) -> anyhow::Result<DecisiveGoal> {
    let loaded = plan_loader::load_for_scoring(plan_path, plan_path.parent(), None, 0, None)
        .with_context(|| format!("loading plan {}", plan_path.display()))?;
    let goal_plans = scoring::goal_plans_from_specs(&loaded.compiled.goals);
    let goal_ids: Vec<&str> = goal_plans.iter().map(|g| g.goal.id.as_str()).collect();
    crate::score_provenance::check(&[cand_csv, ref_csv], &loaded.compiled.goals, comparison)?;
    let flex_usd = flexible_usd_by_line(&loaded.authored);

    let cand = read_candidate("cand", cand_csv, &goal_ids)?;
    let refc = read_candidate("ref", ref_csv, &goal_ids)?;
    let common: Vec<u64> = {
        let sa: BTreeSet<u64> = cand.goals.keys().copied().collect();
        let sb: BTreeSet<u64> = refc.goals.keys().copied().collect();
        sa.intersection(&sb).copied().collect()
    };
    if common.is_empty() {
        bail!(
            "candidates {} and {} share no common seeds",
            cand_csv.display(),
            ref_csv.display()
        );
    }

    crate::score_csv::require_paired_paths(common.len())?;

    let goals: Vec<_> = goal_plans.iter().map(|g| g.goal.clone()).collect();
    let paired = |c: &Cand| scoring::PairedScores {
        by_goal: (0..goals.len())
            .map(|i| common.iter().map(|seed| c.goals[seed][i]).collect())
            .collect(),
    };
    let decision = scoring::compare_household(&goals, &paired(&cand), &paired(&refc));
    if let Some(id) = decision.decisive_goal.as_deref() {
        let gi = goals.iter().position(|g| g.id.as_str() == id).unwrap();
        let gp = &goal_plans[gi];
        let delta = decision.goals[gi].delta;
        let (dollars, kind) =
            dollars_and_kind(&gp.goal.unit, delta, goal_annual_usd(gp, &flex_usd));
        return Ok(DecisiveGoal {
            delta_jnd: (delta / gp.goal.jnd).abs(),
            goal_id: Some(id.to_owned()),
            dollars,
            kind,
        });
    }
    Ok(DecisiveGoal::default())
}

// ---------------------------------------------------------------------------
// run
// ---------------------------------------------------------------------------

pub fn run(args: GoalDiffArgs) -> anyhow::Result<()> {
    if args.candidates.len() != 2 {
        bail!(
            "goal-diff compares EXACTLY two candidates (got {}); use goal-rank for N-way selection",
            args.candidates.len()
        );
    }
    let loaded = plan_loader::load_for_scoring(&args.plan, args.plan.parent(), None, 0, None)
        .with_context(|| format!("loading plan {}", args.plan.display()))?;
    if loaded.compiled.goals.is_empty() {
        bail!("plan {} declares no `goals:` stack", args.plan.display());
    }
    let goal_plans = scoring::goal_plans_from_specs(&loaded.compiled.goals);
    let goal_ids: Vec<&str> = goal_plans.iter().map(|g| g.goal.id.as_str()).collect();

    let flex_usd = flexible_usd_by_line(&loaded.authored);

    let (la, pa) = &args.candidates[0];
    let (lb, pb) = &args.candidates[1];
    let evidence =
        crate::score_provenance::check(&[pa, pb], &loaded.compiled.goals, &args.comparison)?;
    let a = read_candidate(la, pa, &goal_ids)?;
    let b = read_candidate(lb, pb, &goal_ids)?;

    // CRN common seeds (sorted, deterministic).
    let common: Vec<u64> = {
        let sa: BTreeSet<u64> = a.goals.keys().copied().collect();
        let sb: BTreeSet<u64> = b.goals.keys().copied().collect();
        sa.intersection(&sb).copied().collect()
    };
    if common.is_empty() {
        bail!("candidates {la} and {lb} share no common seeds — goal-diff needs CRN-paired paths");
    }

    crate::score_csv::require_paired_paths(common.len())?;

    // Per-goal paired stats.
    let stats: Vec<(usize, GoalStat, String)> = goal_plans
        .iter()
        .enumerate()
        .map(|(gi, gp)| {
            let av: Vec<f64> = common.iter().map(|s| a.goals[s][gi]).collect();
            let bv: Vec<f64> = common.iter().map(|s| b.goals[s][gi]).collect();
            let st = paired_diff(&av, &bv, gp.goal.jnd);
            let cons = consequence(&gp.goal.unit, st.delta, goal_annual_usd(gp, &flex_usd));
            (gi, st, cons)
        })
        .collect();

    // Missing observations remain unknown; never change the cohort per metric.
    let (eqa, beqa, essa) = price_footer(&a, &common);
    let (eqb, beqb, essb) = price_footer(&b, &common);

    let goals: Vec<_> = goal_plans.iter().map(|g| g.goal.clone()).collect();
    let paired = |c: &Cand| scoring::PairedScores {
        by_goal: (0..goals.len())
            .map(|i| common.iter().map(|seed| c.goals[seed][i]).collect())
            .collect(),
    };
    let mut decision = scoring::compare_household_in_family(
        &goals,
        &paired(&b),
        &paired(&a),
        args.comparison_family_pairs as usize,
    );
    if evidence.summary["status"] == "verified"
        && crate::score_provenance::identical_opening_interventions(pa, pb)?
    {
        decision = decision.certify_identical_intervention();
    }
    let winner = match decision.direction {
        1 => Some(lb),
        -1 => Some(la),
        _ => None,
    };
    let verdict_line = match decision.reason {
        scoring::DecisionReason::SupportedImprovement => format!("{}: supported improvement across household goal means", winner.unwrap()),
        scoring::DecisionReason::GoalPriority => format!("{}: preferred at goal {} under existing priorities and materiality", winner.unwrap(), decision.decisive_goal.as_deref().unwrap()),
        scoring::DecisionReason::StructuralEquality => "Identical opening actions, starting household and continuation: equal modeled consequences.".to_owned(),
        scoring::DecisionReason::Unresolved => "Unresolved: evidence and household preferences do not identify a winner; this is not zero economic value.".to_owned(),
    };

    if args.compact {
        let goals_json: Vec<_> = stats
            .iter()
            .map(|(gi, st, cons)| {
                let gp = &goal_plans[*gi];
                serde_json::json!({
                    "id": gp.goal.id.as_str(),
                    "priority": gp.goal.priority,
                    "jnd": gp.goal.jnd,
                    "delta": st.delta,
                    "ci95": st.ci95,
                    "delta_jnd": st.delta_jnd,
                    "material": st.material,
                    "real": st.real,
                    "consequence": cons,
                })
            })
            .collect();
        let verdict_json = serde_json::json!({
            "kind": if decision.direction == 0 { "wash" } else { "preference" },
            "winner": winner, "reason": decision.reason,
        });
        let out = serde_json::json!({
            "provenance": evidence.summary,
            "plan": args.plan.display().to_string(),
            "candidate_a": la, "candidate_b": lb,
            "direction": format!("{lb} vs {la}"),
            "n_common_seeds": common.len(),
            "verdict": verdict_json,
            "decision": decision,
            "goals": goals_json,
            "price": {
                "equity_pct_a": eqa, "equity_pct_b": eqb,
                "median_bequest_a": beqa, "median_bequest_b": beqb,
                "median_ess_es_a": essa, "median_ess_es_b": essb,
            },
        });
        println!("{}", serde_json::to_string(&out)?);
        return Ok(());
    }

    // ASCII chart.
    println!("evidence: {}", evidence.summary["status"].as_str().unwrap());
    println!(
        "goal-diff: {lb} vs {la}   (Δ = {lb} − {la}, over {} CRN-common seeds)",
        common.len()
    );
    println!(
        "  bar = Δ÷JND   █ real (CI excludes 0)   ░ tie (within CI)   · = ±1-JND deadband\n  ◄ {la} favored                                            {lb} favored ►"
    );
    // Header literals live in the format string (clippy::print_literal); only the
    // ruler is dynamic. "goal" is padded to the 22-wide id column of the rows below.
    println!(
        "  # goal                   {}   Δ/JND  consequence",
        ruler()
    );
    for (gi, st, cons) in &stats {
        let gp = &goal_plans[*gi];
        let note = if st.real { cons.as_str() } else { "(tie)" };
        let flag = if st.real && st.material { "*" } else { " " };
        println!(
            "{:>3} {:<22} {} {}{:+7.1}  {}",
            gp.goal.priority,
            gp.goal.id.as_str(),
            bar_field(st.delta_jnd, st.real),
            flag,
            st.delta_jnd,
            note,
        );
    }
    println!("\n  VERDICT  {verdict_line}");
    println!(
        "  PRICE  prescribed equity %:  {}",
        price_line(la, eqa, lb, eqb, 1.0, "%")
    );
    println!(
        "         median bequest:       {}",
        price_line(la, beqa, lb, beqb, 1e6, "$M")
    );
    println!(
        "         median shortfall:     {}",
        price_line(la, essa, lb, essb, 1.0, "$")
    );
    println!(
        "  * = real (CI excludes 0) AND material (|Δ| > JND) — priority-stage signal; see the shared decision above"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_footer_metrics_are_not_observed_zeros() {
        let c = parse_candidate_scores("test", "seed,a,terminal_wealth\n1,1,0\n2,1,0\n", &["a"])
            .unwrap();
        let (equity, wealth, shortfall) = price_footer(&c, &[1, 2]);
        assert_eq!(equity, None);
        assert_eq!(wealth, Some(0.0));
        assert_eq!(shortfall, None);
        assert_eq!(
            serde_json::to_value((equity, wealth, shortfall)).unwrap(),
            serde_json::json!([null, 0.0, null])
        );
        let c = parse_candidate_scores("test", "seed,a,terminal_wealth\n1,1,10\n2,1,\n", &["a"])
            .unwrap();
        assert_eq!(price_footer(&c, &[1, 2]).1, None);
        assert!(
            price_line("a", None, "b", Some(0.0), 1.0, "$").contains("a unavailable → b 0.0 $")
        );
        assert!(!price_line("a", None, "b", Some(0.0), 1.0, "$").contains('('));
        assert_eq!(
            price_line("a", None, "b", None, 1.0, "$"),
            "a unavailable → b unavailable"
        );
    }

    #[test]
    fn retained_scores_preserve_world_identity_and_reject_corruption() {
        let csv = "seed,a\n9007199254740992,0.2\n9007199254740993,0.8\n";
        let c = parse_candidate_scores("test", csv, &["a"]).unwrap();
        assert_eq!(c.goals.len(), 2);
        assert_eq!(c.goals[&9_007_199_254_740_993], vec![0.8]);
        for csv in [
            "seed,a\n1,0.2\n1.0,0.8\n",
            "seed,a\n1,NaN\n",
            "seed,a\n1,1.1\n",
            "seed,a,a\n1,0.2,0.8\n",
            "seed,a,terminal_wealth\n1,0.2,inf\n",
        ] {
            assert!(
                parse_candidate_scores("test", csv, &["a"]).is_err(),
                "{csv}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "at least two paths")]
    fn one_path_is_not_a_zero_width_confidence_interval() {
        paired_diff(&[0.0], &[1.0], 0.03);
    }

    #[test]
    fn paired_diff_basic_and_gates() {
        // Constant +0.1 every seed: delta 0.1, zero variance → CI 0 → real;
        // 0.1 ≥ jnd 0.03 → material.
        let a = [0.5, 0.5, 0.5, 0.5];
        let b = [0.6, 0.6, 0.6, 0.6];
        let s = paired_diff(&a, &b, 0.03);
        assert!((s.delta - 0.1).abs() < 1e-12);
        assert!(s.ci95 < 1e-9);
        assert!(s.real && s.material);
        assert!((s.delta_jnd - 0.1 / 0.03).abs() < 1e-9);
    }

    #[test]
    fn paired_diff_tie_when_ci_straddles_zero() {
        // Tiny mean, large spread → CI exceeds |Δ| → not real; |Δ| < jnd → not material.
        let a = [0.50, 0.50, 0.50, 0.50, 0.50];
        let b = [0.60, 0.40, 0.61, 0.39, 0.51]; // mean diff +0.002, big swing
        let s = paired_diff(&a, &b, 0.03);
        assert!(
            !s.real,
            "ci {:.4} should exceed |delta| {:.4}",
            s.ci95,
            s.delta.abs()
        );
        assert!(!s.material);
    }

    #[test]
    fn real_but_immaterial_is_possible() {
        // Reliable but tiny: constant +0.005 with jnd 0.03 → real (CI 0) yet sub-JND.
        let a = [0.9; 6];
        let b = [0.905; 6];
        let s = paired_diff(&a, &b, 0.03);
        assert!(s.real && !s.material);
    }

    #[test]
    fn consequence_translates_native_units() {
        let trips = consequence(
            &GoalUnit::FractionOfTimesFunded {
                fund_threshold: 0.8,
                available: 22,
            },
            0.0568,
            None,
        );
        assert!(trips.contains("of 22 times"), "{trips}");
        // Recurring flow → $/yr; one-shot lump → "$ one-shot" (never $/yr).
        let foc = consequence(
            &GoalUnit::FractionOfCostFunded,
            0.063,
            Some((90_000.0, true)),
        );
        assert!(foc.contains("$/yr"), "{foc}");
        let foc_oneshot = consequence(
            &GoalUnit::FractionOfCostFunded,
            0.041,
            Some((8_000_000.0, false)),
        );
        assert!(
            foc_oneshot.contains("one-shot") && !foc_oneshot.contains("$/yr"),
            "{foc_oneshot}"
        );
        let foc_nodollar = consequence(&GoalUnit::FractionOfCostFunded, 0.063, None);
        assert!(!foc_nodollar.contains("$/yr") && foc_nodollar.contains("% of cost"));
        let paths = consequence(
            &GoalUnit::PNoSustainedBreach {
                short_threshold: 0.8,
                sustained_periods: 1,
            },
            -0.016,
            None,
        );
        assert!(paths.contains("pp of paths"), "{paths}");
    }

    /// Build a `stats`-shaped row with explicit gate flags (delta sign is what
    /// the verdict reads; magnitude/ci are irrelevant once flags are set).
    #[test]
    fn bar_field_weight_and_direction() {
        let strong = bar_field(2.1, true);
        assert!(strong.contains('█') && !strong.contains('░'));
        let tie = bar_field(-0.5, false);
        assert!(tie.contains('░') && !tie.contains('█'));
        // overflow arrow past the axis
        assert!(bar_field(5.0, true).contains('►'));
        assert!(bar_field(-5.0, true).contains('◄'));
    }
}
