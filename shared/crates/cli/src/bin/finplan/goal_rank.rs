//! `finplan goal-rank` — the ADR 0076 enumerate-and-rank reducer.
//!
//! Leximin selection is a **comparator over candidates**, not a scalar to
//! maximize (ADR 0076 Decision 5). This subcommand is the offline reducer: given
//! a set of candidate plans (rt×ρ×tilt points), each with its retained per-path
//! goal native scores (the `--goal_scores_per_path_csv` emitted by `finplan score
//! --emit_goal_scorecard`), it
//!
//! 1. reads the plan's goal stack (priority order + per-goal JND),
//! 2. computes each candidate's scorecard over the **full distribution** — all
//!    worlds, the canonical basis (ADR 0076; scoring is all-worlds by
//!    construction, no tail conditioning — ADR 0082),
//! 3. applies the essentials [`AdmissibilityGate`] (ADR 0072) and takes the
//!    leximin **co-optimal cluster** ([`scoring::co_optimal`]) over the
//!    **CRN-paired** per-goal band (ADR 0089: each goal decides on the paired
//!    per-seed delta over the candidates' common seeds, not on marginal SEs added
//!    in quadrature) — the honest answer under a JND tie band is a *set*, not a
//!    forced single winner; a linear "ranking" would be intransitive and is
//!    deliberately not emitted,
//! 4. and reports `decides_at`: the goal at which the cluster separates from the
//!    best excluded candidate (the priority the recommendation turns on).
//!
//! Enumerate-and-rank: no GP / acquisition / surrogate anywhere — the candidate
//! set is enumerated upstream (the grid of box runs) and ranked here from
//! retained data, no re-sim.

use anyhow::{Context, bail};
use scoring::{AdmissibilityGate, Goal, GoalScoreStat};
use std::collections::HashMap;
use std::path::PathBuf;

#[derive(clap::Args)]
pub struct GoalRankArgs {
    /// Plan YAML — read only for its `goals:` stack (priority order + JND).
    #[arg(long)]
    pub plan: PathBuf,

    /// A candidate: `LABEL=path/to/goal_scores.csv` (the per-path scores CSV
    /// `finplan score --emit_goal_scorecard --goal_scores_per_path_csv` writes).
    /// Repeat once per rt×ρ×tilt point in the enumerated grid.
    #[arg(long = "candidate", value_parser = parse_candidate, required = true)]
    pub candidates: Vec<(String, PathBuf)>,

    /// Essentials admissibility gate (ADR 0072): reject any candidate whose
    /// `ess_es` exceeds this tolerance BEFORE leximin — essentials are a hard
    /// floor, never a traded goal. Read from each candidate's sibling scorecard
    /// JSON (the `<tag>.scorecard.json` next to its `<tag>_scores.csv`, or
    /// `<csv>.scorecard.json`). When unset, no gate is applied (all candidates
    /// rank). The caller supplies the tolerance explicitly.
    #[arg(long = "ess-tol")]
    pub ess_tol: Option<f64>,

    /// Include per-pair decision evidence (for small declared candidate sets).
    #[arg(long)]
    pub emit_comparisons: bool,

    /// Emit compact single-line JSON instead of pretty.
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

pub fn run(args: GoalRankArgs) -> anyhow::Result<()> {
    // 1. Goal stack (priority order + JND) from the plan.
    let compiled = plan_loader::load_for_scoring(&args.plan, args.plan.parent(), None, 0, None)
        .with_context(|| format!("loading plan {}", args.plan.display()))?
        .compiled;
    if compiled.goals.is_empty() {
        bail!(
            "plan {} declares no `goals:` stack — nothing to rank",
            args.plan.display()
        );
    }
    // The essentials admissibility gate (ADR 0072) — a hard floor applied BEFORE
    // ranking. `None` ⇒ no gate.
    let gate = args.ess_tol.map(AdmissibilityGate::new);

    let goal_plans = scoring::goal_plans_from_specs(&compiled.goals);
    let goals: Vec<Goal> = goal_plans.iter().map(|g| g.goal.clone()).collect();
    let goal_ids: Vec<&str> = goals.iter().map(|g| g.id.as_str()).collect();
    let paths: Vec<&std::path::Path> = args.candidates.iter().map(|(_, p)| p.as_path()).collect();
    let evidence = crate::score_provenance::check(&paths, &compiled.goals, &args.comparison)?;

    // 2. Read each admissible candidate's retained per-path goal scores.
    //    Essentials gate first (ADR 0072: a hard floor, never a traded goal — an
    //    inadmissible candidate is dropped).
    let mut loaded: Vec<Candidate> = Vec::with_capacity(args.candidates.len());
    let mut rejected: Vec<serde_json::Value> = Vec::new();
    for (i, (label, csv_path)) in args.candidates.iter().enumerate() {
        if let Some(gate) = &gate {
            let ess = match evidence.ess_es[i] {
                Some(ess) => ess,
                None => read_ess_es(csv_path)
                    .with_context(|| format!("reading ess_es for candidate {label}"))?,
            };
            if !gate.admits(ess) {
                rejected.push(
                    serde_json::json!({ "label": label, "ess_es": ess, "tol": gate.ess_tol }),
                );
                continue;
            }
        }
        let rows = read_scores_csv(csv_path, &goal_ids)
            .with_context(|| format!("reading candidate {label} {}", csv_path.display()))?;
        if rows.is_empty() {
            bail!("candidate {label}: no path rows in {}", csv_path.display());
        }
        loaded.push(Candidate {
            label: label.clone(),
            rows,
        });
    }
    if loaded.is_empty() {
        // Every candidate fell to the essentials gate: this corner/arm is
        // INFEASIBLE — a finding, not a CLI failure. The gate is
        // lexicographically prior to every ranked goal (ADR 0072), so "no
        // admissible risk level exists" is the ranking's honest answer here
        // (first reachable: retire-'28 + buy under the ADR 0123 net-0
        // dividend). Emit a parseable artifact so sweeps keep going and
        // robust-equity can classify the corner; downstream must treat it as
        // no-opinion for E* and as a gate-loss in cross-arm verdicts.
        if rejected.is_empty() {
            bail!("no candidates loaded and none rejected — nothing to rank");
        }
        let out = serde_json::json!({
            "provenance": evidence.summary,
            "decision_framework": scoring::DECISION_FRAMEWORK,
            "goals": goal_ids,
            "candidates": [],
            "co_optimal": [],
            "decides_at": serde_json::Value::Null,
            "basis": "full_distribution",
            "ess_gate_rejected": rejected,
            "infeasible": true,
        });
        let s = if args.compact {
            serde_json::to_string(&out)?
        } else {
            serde_json::to_string_pretty(&out)?
        };
        println!("{s}");
        return Ok(());
    }

    // Common CRN seeds across ALL admissible candidates. Leximin now decides each
    // goal on the PAIRED per-seed delta (ADR 0089), which requires the candidates
    // to share seeds; an enumerated grid scored from one seed set shares them all.
    let common: Vec<u64> = {
        let mut iter = loaded.iter();
        let mut set: std::collections::BTreeSet<u64> =
            iter.next().unwrap().rows.keys().copied().collect();
        for c in iter {
            let s: std::collections::BTreeSet<u64> = c.rows.keys().copied().collect();
            set = set.intersection(&s).copied().collect();
        }
        set.into_iter().collect()
    };
    if common.is_empty() {
        bail!(
            "admissible candidates share no common CRN seeds — leximin pairing (ADR 0089) \
             needs a shared seed set; re-score the grid from one seed set"
        );
    }

    crate::score_csv::require_paired_paths(common.len())?;

    // 3. Per candidate, over the common-seed-aligned path-major score matrix (one
    //    row per common seed, priority-order goal columns): the displayed mean+SE
    //    scorecard AND the paired comparator's seed-aligned columns, from one
    //    source so they cannot diverge.
    let all = scoring::all_paths(common.len());
    let prepared: Vec<(String, scoring::PairedScores, Vec<GoalScoreStat>)> = loaded
        .iter()
        .map(|c| {
            let rows: Vec<Vec<f64>> = common.iter().map(|s| c.rows[s].clone()).collect();
            let by_goal: Vec<Vec<f64>> = (0..goal_ids.len())
                .map(|gi| rows.iter().map(|r| r[gi]).collect())
                .collect();
            let card = scoring::goal_scorecard(&goal_plans, &rows, &all);
            (c.label.clone(), scoring::PairedScores { by_goal }, card)
        })
        .collect();

    let cards: Vec<(String, Vec<GoalScoreStat>)> = prepared
        .iter()
        .map(|(l, _, c)| (l.clone(), c.clone()))
        .collect();
    let paired: Vec<(String, scoring::PairedScores)> = prepared
        .iter()
        .map(|(l, p, _)| (l.clone(), p.clone()))
        .collect();

    // 4. Leximin co-optimal cluster on the CRN-paired band (ADR 0089) — the honest
    //    answer can be a set OR empty under a strict preference cycle (ADR
    //    0099 §3a); do not force a winner.
    let family_pairs = (args.candidates.len() * args.candidates.len().saturating_sub(1) / 2).max(1);
    let survivors: Vec<String> = scoring::co_optimal_in_family(&goals, &paired, family_pairs)
        .into_iter()
        .cloned()
        .collect();

    // A cluster has a single deciding goal only if EVERY survivor beats EVERY
    // excluded candidate at that same goal. Choosing the first pair makes the
    // explanation depend on CLI argument order and can even select a tie.
    let decides_at = cluster_decides_at(&goals, &paired, &survivors, family_pairs)
        .map(|gi| goal_ids[gi].to_string());

    let mut comparisons = Vec::new();
    for (i, (reference, a)) in paired.iter().enumerate().filter(|_| args.emit_comparisons) {
        for (candidate, b) in &paired[i + 1..] {
            let mut decision = scoring::compare_household_in_family(&goals, b, a, family_pairs);
            let path = |label: &str| &args.candidates.iter().find(|(l, _)| l == label).unwrap().1;
            if evidence.summary["status"] == "verified"
                && crate::score_provenance::identical_opening_interventions(
                    path(reference),
                    path(candidate),
                )?
            {
                decision = decision.certify_identical_intervention();
            }
            comparisons.push(serde_json::json!({
                "reference": reference, "candidate": candidate,
                "decision": decision,
            }));
        }
    }
    let out = serde_json::json!({
        "provenance": evidence.summary,
        "decision_framework": scoring::DECISION_FRAMEWORK,
        "n_common_seeds": common.len(),
        "goals": goal_ids,
        "candidates": cards.iter().map(|(label, card)| {
            serde_json::json!({
                "label": label,
                "scores": card.iter().map(|st| serde_json::json!({
                    "goal": st.score.goal().as_str(),
                    "mean": st.score.value(),
                    "se": st.se,
                })).collect::<Vec<_>>(),
            })
        }).collect::<Vec<_>>(),
        "indeterminate": survivors.is_empty(),
        "comparisons": comparisons,
        "comparison_family_pairs": family_pairs,
        "co_optimal": survivors,
        "decides_at": decides_at,
        "basis": "full_distribution",
        "ess_gate_rejected": rejected,
    });

    let s = if args.compact {
        serde_json::to_string(&out)?
    } else {
        serde_json::to_string_pretty(&out)?
    };
    println!("{s}");
    Ok(())
}

/// A truthful single-goal explanation, or None for mixed/absent separation.
fn cluster_decides_at(
    goals: &[Goal],
    candidates: &[(String, scoring::PairedScores)],
    survivors: &[String],
    family_pairs: usize,
) -> Option<usize> {
    let mut decision = None;
    for (_, a) in candidates
        .iter()
        .filter(|(label, _)| survivors.contains(label))
    {
        for (_, b) in candidates
            .iter()
            .filter(|(label, _)| !survivors.contains(label))
        {
            let comparison = scoring::compare_household_in_family(goals, a, b, family_pairs);
            let id = comparison.decisive_goal.as_deref()?;
            let gi = goals.iter().position(|g| g.id.as_str() == id)?;
            let ordering = comparison.ordering();
            if ordering != std::cmp::Ordering::Greater || decision.is_some_and(|d| d != gi) {
                return None;
            }
            decision = Some(gi);
        }
    }
    decision
}

/// Read a candidate's `ess_es` (the L1 essentials shortfall, the admissibility
/// metric) from its sibling scorecard JSON. By convention the scores CSV is
/// `<tag>_scores.csv` and the scorecard is `<tag>.scorecard.json` beside it; if
/// the CSV doesn't carry the `_scores.csv` suffix, falls back to appending
/// `.scorecard.json`. Reads `policy_score.ess_es` (or top-level `ess_es`).
fn read_ess_es(csv_path: &std::path::Path) -> anyhow::Result<f64> {
    let s = csv_path.to_string_lossy();
    let json_path = if let Some(stem) = s.strip_suffix("_scores.csv") {
        PathBuf::from(format!("{stem}.scorecard.json"))
    } else {
        PathBuf::from(format!("{s}.scorecard.json"))
    };
    let text = std::fs::read_to_string(&json_path).with_context(|| {
        format!(
            "ess-tol gate needs the sibling scorecard JSON {} (emitted by \
             `score --emit_goal_scorecard`)",
            json_path.display()
        )
    })?;
    let v: serde_json::Value = serde_json::from_str(&text)?;
    let ps = v.get("policy_score").unwrap_or(&v);
    ps.get("ess_es")
        .and_then(|x| x.as_f64())
        .ok_or_else(|| anyhow::anyhow!("no `ess_es` in {}", json_path.display()))
}

/// A loaded candidate: its label and its **seed-keyed** goal-score rows
/// (`rows[seed][goal]`, priority order). Seed-keyed so candidates can be aligned
/// on common CRN seeds for the paired leximin band (ADR 0089).
struct Candidate {
    label: String,
    rows: HashMap<u64, Vec<f64>>,
}

/// Read a candidate's per-path scores CSV, keyed by `seed`, with the goal columns
/// joined to `goal_ids` (priority order). Thin wrapper over [`parse_scores`].
pub(super) fn read_scores_csv(
    path: &std::path::Path,
    goal_ids: &[&str],
) -> anyhow::Result<HashMap<u64, Vec<f64>>> {
    let text = std::fs::read_to_string(path)?;
    parse_scores(&text, goal_ids)
}

/// Parse the scores CSV text into seed → goal-score vector (priority order).
/// Tolerates extra columns / any column order (joined by name); the `seed` column
/// (needed for CRN pairing, ADR 0089) and every goal column must be present.
fn parse_scores(text: &str, goal_ids: &[&str]) -> anyhow::Result<HashMap<u64, Vec<f64>>> {
    let mut lines = text.lines();
    let header = lines.next().context("empty CSV (no header)")?;
    let cols: Vec<&str> = header.split(',').map(|c| c.trim()).collect();
    crate::score_csv::validate_columns(&cols)?;
    let col_of: HashMap<&str, usize> = cols.iter().enumerate().map(|(i, c)| (*c, i)).collect();
    let seed_i = *col_of.get("seed").ok_or_else(|| {
        anyhow::anyhow!("CSV missing `seed` column (needed for CRN pairing, ADR 0089)")
    })?;
    let goal_idx: Vec<usize> = goal_ids
        .iter()
        .map(|id| {
            col_of
                .get(id)
                .copied()
                .ok_or_else(|| anyhow::anyhow!("CSV missing column for goal {id:?}"))
        })
        .collect::<anyhow::Result<_>>()?;

    let mut rows = HashMap::new();
    for (lineno, line) in lines.enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let fields: Vec<&str> = line.split(',').collect();
        let get = |i: usize| -> anyhow::Result<&str> {
            fields
                .get(i)
                .copied()
                .ok_or_else(|| anyhow::anyhow!("row {} short of column {i}", lineno + 2))
        };
        let seed = crate::score_csv::parse_seed(get(seed_i)?)?;
        let mut row = Vec::with_capacity(goal_ids.len());
        for &c in &goal_idx {
            row.push(crate::score_csv::goal_score(get(c)?)?);
        }
        if rows.insert(seed, row).is_some() {
            bail!("duplicate seed {seed} at row {}", lineno + 2);
        }
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cluster_explanation_does_not_depend_on_the_first_excluded_candidate() {
        let goals: Vec<Goal> = ["senior", "junior"]
            .into_iter()
            .enumerate()
            .map(|(i, id)| Goal {
                id: scoring::GoalId::new(id),
                priority: i as u32,
                jnd: 0.03,
                unit: scoring::GoalUnit::FractionOfCostFunded,
            })
            .collect();
        let scores = |a, b| scoring::PairedScores {
            by_goal: vec![vec![a; 4], vec![b; 4]],
        };
        let mut candidates = vec![
            ("a".into(), scores(0.9, 0.8)),
            ("b".into(), scores(0.9, 0.6)),
            ("c".into(), scores(0.5, 0.8)),
        ];
        let survivors = vec!["a".into()];
        assert_eq!(cluster_decides_at(&goals, &candidates, &survivors, 3), None);
        candidates.reverse();
        assert_eq!(cluster_decides_at(&goals, &candidates, &survivors, 3), None);
        candidates.retain(|(label, _)| label != "b");
        assert_eq!(
            cluster_decides_at(&goals, &candidates, &survivors, 3),
            Some(0)
        );
    }

    #[test]
    fn parse_scores_keys_by_seed_and_aligns_goal_columns() {
        // Column order differs from goal_ids order; extra columns tolerated; seed
        // float-formatted. Rows are joined by name and keyed by seed.
        let csv = "seed,b,terminal_wealth,a\n10.0,0.8,100,0.9\n20,0.6,200,0.7\n";
        let rows = parse_scores(csv, &["a", "b"]).unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[&10], vec![0.9, 0.8]); // priority order [a, b]
        assert_eq!(rows[&20], vec![0.7, 0.6]);
    }

    #[test]
    fn retained_scores_preserve_world_identity_and_reject_corruption() {
        let rows = parse_scores(
            "seed,a\n9007199254740992,0.2\n9007199254740993,0.8\n",
            &["a"],
        )
        .unwrap();
        assert_eq!(rows.len(), 2);
        assert_eq!(rows[&9_007_199_254_740_993], vec![0.8]);
        for csv in [
            "seed,a\n1,0.2\n1.0,0.8\n",
            "seed,a\n1,NaN\n",
            "seed,a\n1,-0.1\n",
            "seed,a,a\n1,0.2,0.8\n",
            "seed,a\n-1,0.2\n",
        ] {
            assert!(parse_scores(csv, &["a"]).is_err(), "{csv}");
        }
    }

    #[test]
    fn parse_scores_errors_without_seed_column() {
        // No seed column → cannot CRN-pair → hard error (ADR 0089).
        let csv = "a,b\n0.9,0.8\n";
        assert!(parse_scores(csv, &["a", "b"]).is_err());
    }

    #[test]
    fn parse_scores_errors_on_missing_goal_column() {
        let csv = "seed,a\n10,0.9\n";
        assert!(parse_scores(csv, &["a", "b"]).is_err());
    }
}
