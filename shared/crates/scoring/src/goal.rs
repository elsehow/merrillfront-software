//! Goal scoring (ADR 0076) — native-unit, per-goal scores on a common `[0,1]`
//! scale that are deliberately **not summable**, plus a lexicographic
//! ("leximin") comparator over an ordinal priority.
//!
//! This is the scoring-layer implementation of ADR 0076 Decision (1)–(2):
//!
//! - Each goal is measured in its **native unit** — a success probability, an
//!   occurrence count, a coverage fraction — *normalized to `[0,1]` as the
//!   fraction of the goal achieved* (more is always better). The common scale
//!   is for legibility and tie-banding only; it does **not** license summing
//!   scores across goals (1 unit of college ≠ 1 unit of luxe). [`NativeScore`]
//!   carries its [`GoalId`] and has no `Add`/`Sum` impl, so the prohibition is
//!   enforced by the type rather than by discipline.
//! - Candidate plans are ranked **lexicographically over the owner's ordinal
//!   priority** — no cardinal weights. At each goal, a paired delta within the
//!   tie band `max(1.96·SE_paired, JND_g)` is indistinguishable and the decision
//!   passes to the next goal ([`leximin_compare`]). ADR 0141 checks supported
//!   improvements first through the shared household comparator. The noise floor is the
//!   **CRN-paired** per-seed-delta SE (ADR 0089), which cancels the shared market
//!   /mortality variance — not the marginal SEs added in quadrature.
//!
//! ## Scope (increment 1)
//!
//! Pure core: the types, the per-shape scorers (consuming already-derived
//! per-path funding), and the comparator. Deriving per-goal funding from a
//! `finplan score` per-path stream via the strict-priority waterfall — binding
//! a [`Goal`] to its `RecurringCashflow.name` group — is increment 2.

use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

/// Stable, human-legible key for a goal (e.g. `"college"`, `"housing"`). The
/// domain wrapper that keeps native scores from being compared across goals.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GoalId(String);

impl GoalId {
    pub fn new(key: impl Into<String>) -> Self {
        Self(key.into())
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A goal's score in its native unit, normalized to *fraction of the goal
/// achieved* in `[0,1]` (higher is always better), tagged with the goal it
/// measures.
///
/// Deliberately **not** summable: there is no `Add`/`Sum` impl, and
/// [`NativeScore::checked_cmp`] refuses to compare two scores from different
/// goals. The lexicographic order — not addition — combines goals (ADR 0076).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct NativeScore {
    goal: GoalId,
    value: f64,
}

impl NativeScore {
    /// Construct a score. `value` is clamped into `[0,1]`; a value materially
    /// outside the unit interval is a scorer bug and trips a debug assertion.
    pub fn new(goal: GoalId, value: f64) -> Self {
        debug_assert!(
            (-1e-9..=1.0 + 1e-9).contains(&value),
            "native score {value} for goal {} outside [0,1]",
            goal.as_str()
        );
        Self {
            goal,
            value: value.clamp(0.0, 1.0),
        }
    }
    pub fn value(&self) -> f64 {
        self.value
    }
    pub fn goal(&self) -> &GoalId {
        &self.goal
    }
    /// Compare two scores, but only when they measure the *same* goal — the
    /// runtime form of the no-cross-goal-arithmetic rule. `None` when the goals
    /// differ (a programming error at the call site).
    pub fn checked_cmp(&self, other: &NativeScore) -> Option<Ordering> {
        if self.goal != other.goal {
            return None;
        }
        self.value.partial_cmp(&other.value)
    }
}

/// One period's funding for a goal on one path: dollars actually `funded`
/// against dollars `planned`, with an optional `claimant` tag (e.g. which child
/// a college period belongs to). The unit of `funded`/`planned` is arbitrary so
/// long as it is consistent within a goal.
#[derive(Debug, Clone, Copy)]
pub struct PeriodFunding {
    pub funded: f64,
    pub planned: f64,
    pub claimant: Option<u32>,
}

impl PeriodFunding {
    /// Funded fraction of this period; a period with nothing planned is
    /// vacuously fully funded (matches the reducer's `t>0 ? f/t : 1.0`).
    fn fraction(&self) -> f64 {
        if self.planned > 0.0 {
            (self.funded / self.planned).clamp(0.0, 1.0)
        } else {
            1.0
        }
    }
    fn is_active(&self) -> bool {
        self.planned > 0.0
    }
}

/// The native unit a goal is scored in — named for *what it measures*. Every
/// variant yields a `[0,1]` fraction-of-goal-achieved (higher is better). The
/// threshold parameters *define the unit* (ADR 0076 Decision (4)); they are
/// per-goal definitions, not cross-goal exchange rates.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum GoalUnit {
    /// Windowed recurring need (early childhood, schooling): fraction of active
    /// periods funded to at least `cover_threshold`.
    FractionOfPeriodsCovered { cover_threshold: f64 },
    /// One-shot / fixed-window / threshold liability (college): fraction of
    /// `claimants` whose total funded fraction clears `clear_threshold`.
    FractionOfClaimantsCleared {
        clear_threshold: f64,
        claimants: u32,
    },
    /// Persistent commitment, not skippable (housing): `1.0` iff no run of
    /// `sustained_periods` consecutive periods falls below `short_threshold`.
    PNoSustainedBreach {
        short_threshold: f64,
        sustained_periods: u32,
    },
    /// Repeating / skippable / divisible (travel): count of active periods
    /// funded to at least `fund_threshold`, normalized by `available`
    /// opportunities.
    FractionOfTimesFunded { fund_threshold: f64, available: u32 },
    /// Continuous / divisible (luxe): dollar-weighted average funding level.
    FractionOfCostFunded,
}

impl GoalUnit {
    /// Score one path in `[0,1]` (fraction of the goal achieved on this path).
    pub fn score_path(&self, periods: &[PeriodFunding]) -> f64 {
        match self {
            GoalUnit::FractionOfPeriodsCovered { cover_threshold } => {
                let active: Vec<f64> = periods
                    .iter()
                    .filter(|p| p.is_active())
                    .map(|p| p.fraction())
                    .collect();
                if active.is_empty() {
                    return 1.0;
                }
                let covered = active.iter().filter(|f| **f >= *cover_threshold).count();
                covered as f64 / active.len() as f64
            }
            GoalUnit::FractionOfClaimantsCleared {
                clear_threshold,
                claimants,
            } => {
                if *claimants == 0 {
                    return 1.0;
                }
                let cleared = (0..*claimants)
                    .filter(|c| {
                        let (f, p): (f64, f64) = periods
                            .iter()
                            .filter(|pf| pf.claimant == Some(*c))
                            .fold((0.0, 0.0), |(af, ap), pf| (af + pf.funded, ap + pf.planned));
                        let frac = if p > 0.0 { f / p } else { 1.0 };
                        frac >= *clear_threshold
                    })
                    .count();
                cleared as f64 / *claimants as f64
            }
            GoalUnit::PNoSustainedBreach {
                short_threshold,
                sustained_periods,
            } => {
                let mut run = 0u32;
                let mut max_run = 0u32;
                for p in periods.iter().filter(|p| p.is_active()) {
                    if p.fraction() < *short_threshold {
                        run += 1;
                        max_run = max_run.max(run);
                    } else {
                        run = 0;
                    }
                }
                if max_run < *sustained_periods {
                    1.0
                } else {
                    0.0
                }
            }
            GoalUnit::FractionOfTimesFunded {
                fund_threshold,
                available,
            } => {
                if *available == 0 {
                    return 1.0;
                }
                let funded = periods
                    .iter()
                    .filter(|p| p.is_active() && p.fraction() >= *fund_threshold)
                    .count();
                (funded as f64 / *available as f64).clamp(0.0, 1.0)
            }
            GoalUnit::FractionOfCostFunded => {
                let (f, p): (f64, f64) = periods
                    .iter()
                    .fold((0.0, 0.0), |(af, ap), pf| (af + pf.funded, ap + pf.planned));
                if p > 0.0 {
                    (f / p).clamp(0.0, 1.0)
                } else {
                    1.0
                }
            }
        }
    }
}

/// A goal: its identity, ordinal `priority` (rank 1 is highest), the practical
/// just-noticeable-difference `jnd` on the `[0,1]` scale, and its [`GoalUnit`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Goal {
    pub id: GoalId,
    /// Ordinal priority; **lower = more important** (rank 1 is the top goal).
    pub priority: u32,
    /// Priority-stage materiality band on the `[0,1]` scale. Supported
    /// improvements need not clear it (ADR 0141).
    pub jnd: f64,
    pub unit: GoalUnit,
}

impl Goal {
    /// Aggregate this goal's native score over the given `selection` of path
    /// indices: the mean native score plus its standard error (population
    /// stdev / √n, matching the study reducer). The canonical basis is **all
    /// worlds** — the full per-path distribution (ADR 0076 report basis; scoring
    /// is all-worlds by construction, ADR 0082). `selection` is therefore always
    /// [`all_paths`](crate::all_paths); the parameter remains for the reducer's
    /// generality.
    pub fn score_over(&self, paths: &[Vec<PeriodFunding>], selection: &[usize]) -> GoalScoreStat {
        assert!(
            !selection.is_empty(),
            "empty path selection for goal {}",
            self.id.as_str()
        );
        let xs: Vec<f64> = selection
            .iter()
            .map(|&i| self.unit.score_path(&paths[i]))
            .collect();
        let n = xs.len() as f64;
        let mean = xs.iter().sum::<f64>() / n;
        let var = xs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / n;
        GoalScoreStat {
            score: NativeScore::new(self.id.clone(), mean),
            se: (var / n).sqrt(),
        }
    }
}

/// A goal's aggregated native score (mean over the path selection) and its
/// standard error — the unit the comparator consumes. Canonically aggregated
/// over the full distribution (all paths); see [`Goal::score_over`].
#[derive(Debug, Clone)]
pub struct GoalScoreStat {
    pub score: NativeScore,
    pub se: f64,
}

/// Aggregate already-computed per-path native scores for `goal` over the given
/// `selection` of path indices into a [`GoalScoreStat`]: the mean plus its
/// standard error (population stdev / √n, matching the study reducer). The
/// companion to [`Goal::score_over`] for the **full-distribution** pipeline
/// (ADR 0076 Decision 1, br5enh), which retains the per-path native scores
/// directly — a lean `f64` per path/goal — rather than the per-path
/// `PeriodFunding`. Pass [`all_paths`] — scoring is over all worlds by
/// construction (ADR 0082).
pub fn aggregate_scores(goal: GoalId, scores: &[f64], selection: &[usize]) -> GoalScoreStat {
    assert!(
        !selection.is_empty(),
        "empty path selection for goal {}",
        goal.as_str()
    );
    let xs: Vec<f64> = selection.iter().map(|&i| scores[i]).collect();
    let n = xs.len() as f64;
    let mean = xs.iter().sum::<f64>() / n;
    let var = xs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / n;
    GoalScoreStat {
        score: NativeScore::new(goal, mean),
        se: (var / n).sqrt(),
    }
}

/// One candidate's seed-aligned per-goal native scores, ready for CRN-paired
/// leximin comparison (ADR 0089). `by_goal[g]` is this candidate's native score
/// on each common seed for goal `g` (priority order, aligned to `goals` by
/// index), in the **shared common-seed ordering** every candidate uses — so
/// `a.by_goal[g][i]` and `b.by_goal[g][i]` are the SAME seed (a CRN pair). The
/// caller intersects candidates' seed sets and builds each `PairedScores` over
/// that common order before comparing.
#[derive(Debug, Clone)]
pub struct PairedScores {
    pub by_goal: Vec<Vec<f64>>,
}

/// One goal's paired-delta decision inputs: the mean paired delta `a − b` over
/// common seeds, and the tie band `max(1.96·SE_paired, jnd)`. The noise floor is
/// the **paired** SE — `1.96·SD(Δ_s)/√n` over the per-seed differences — which
/// cancels the shared CRN variance, unlike the old `2·√(se_a²+se_b²)` quadrature
/// of marginal SEs that assumed independence and so over-stated the noise (ADR
/// 0089). `a`/`b` are equal-length (≥2) scores in the shared common-seed order.
/// At least two common seeds are required to estimate paired uncertainty.
#[cfg(test)]
fn paired_goal_band(a: &[f64], b: &[f64], jnd: f64) -> (f64, f64) {
    let (mean, var) = crate::paired_moments(a, b);
    let n = a.len();
    let band = (1.96 * (var / n as f64).sqrt()).max(jnd);
    (mean, band)
}

/// Lexicographic comparison of two candidate plans over `goals` (which **must**
/// be in priority order, rank 1 first; `a`/`b` are seed-aligned per-goal scores
/// indexed to `goals`). Walks the priority order; at the first goal whose mean
/// paired delta exceeds its CRN-paired tie band the comparison decides. Supported
/// improvements are checked first (ADR 0141). Otherwise a tie is unresolved.
///
/// Returns [`Ordering::Greater`] when `a` is the *better* plan. Higher native
/// scores are better for every goal by construction (fraction-of-goal-achieved).
pub fn leximin_compare(goals: &[Goal], a: &PairedScores, b: &PairedScores) -> Ordering {
    crate::compare_household(goals, a, b).ordering()
}

/// The index of the first goal (priority order) at which `a` and `b` separate
/// beyond their CRN-paired tie band, together with the resulting [`Ordering`]
/// (`Greater` ⇒ `a` better). `None` if every goal ties (leximin-indistinguishable).
/// Diagnostic for the material priority stage only. `compare_household` also
/// recognizes supported improvements below the materiality bands.
pub fn first_discriminating_goal(
    goals: &[Goal],
    a: &PairedScores,
    b: &PairedScores,
) -> Option<(usize, Ordering)> {
    let decision = crate::compare_household(goals, a, b);
    let id = decision.decisive_goal.as_deref()?;
    Some((
        goals.iter().position(|g| g.id.as_str() == id)?,
        decision.ordering(),
    ))
}

/// The **co-optimal cluster**: every candidate that no other candidate strictly
/// leximin-beats. This is the honest answer to "which plans survive" — under a
/// JND band the preference relation can contain strict cycles; it is NOT a
/// partial order. The result may be empty even with nonempty input (ADR 0099
/// §3a). Callers must report that as indeterminate, never as infeasible or a
/// reason to choose an arbitrary winner.
pub fn co_optimal<'a, L>(goals: &[Goal], candidates: &'a [(L, PairedScores)]) -> Vec<&'a L> {
    let pairs = (candidates.len() * candidates.len().saturating_sub(1) / 2).max(1);
    co_optimal_in_family(goals, candidates, pairs)
}

/// Preserve the originally declared comparison family when an admissibility
/// gate filters candidates using the same sampled futures.
pub fn co_optimal_in_family<'a, L>(
    goals: &[Goal],
    candidates: &'a [(L, PairedScores)],
    pairs: usize,
) -> Vec<&'a L> {
    assert!(pairs >= (candidates.len() * candidates.len().saturating_sub(1) / 2).max(1));
    candidates
        .iter()
        .filter(|(_, sa)| {
            !candidates.iter().any(|(_, sb)| {
                crate::compare_household_in_family(goals, sb, sa, pairs).ordering()
                    == Ordering::Greater
            })
        })
        .map(|(label, _)| label)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn series(fracs: &[f64]) -> Vec<PeriodFunding> {
        fracs
            .iter()
            .map(|&f| PeriodFunding {
                funded: f,
                planned: 1.0,
                claimant: None,
            })
            .collect()
    }

    #[test]
    fn native_score_clamps_and_tags() {
        let s = NativeScore::new(GoalId::new("luxe"), 1.0 + 1e-12);
        assert_eq!(s.value(), 1.0);
        assert_eq!(s.goal().as_str(), "luxe");
    }

    #[test]
    fn cross_goal_comparison_refused() {
        let a = NativeScore::new(GoalId::new("college"), 0.5);
        let b = NativeScore::new(GoalId::new("luxe"), 0.9);
        assert_eq!(a.checked_cmp(&b), None);
        let c = NativeScore::new(GoalId::new("college"), 0.7);
        assert_eq!(a.checked_cmp(&c), Some(Ordering::Less));
    }

    #[test]
    fn windowed_coverage_is_fraction_of_covered_periods() {
        let g = GoalUnit::FractionOfPeriodsCovered {
            cover_threshold: 0.99,
        };
        // 3 of 4 active periods clear 0.99
        assert!((g.score_path(&series(&[1.0, 1.0, 0.5, 1.0])) - 0.75).abs() < 1e-12);
    }

    #[test]
    fn repeating_skippable_normalizes_by_available_not_active() {
        let g = GoalUnit::FractionOfTimesFunded {
            fund_threshold: 0.8,
            available: 22,
        };
        // 11 trip-years funded >= 0.8, out of 22 available
        let mut p = series(&[1.0; 11]);
        p.extend(series(&[0.0; 5]));
        assert!((g.score_path(&p) - 11.0 / 22.0).abs() < 1e-12);
    }

    #[test]
    fn persistent_commitment_fires_only_on_sustained_run() {
        let g = GoalUnit::PNoSustainedBreach {
            short_threshold: 0.8,
            sustained_periods: 2,
        };
        // isolated single short years -> no sustained breach -> 1.0
        assert_eq!(g.score_path(&series(&[1.0, 0.5, 1.0, 0.5, 1.0])), 1.0);
        // two consecutive short years -> breach -> 0.0
        assert_eq!(g.score_path(&series(&[1.0, 0.5, 0.5, 1.0])), 0.0);
    }

    #[test]
    fn one_shot_threshold_is_fraction_of_claimants_cleared() {
        let g = GoalUnit::FractionOfClaimantsCleared {
            clear_threshold: 0.95,
            claimants: 2,
        };
        // kid 0 fully funded (clears), kid 1 half funded (fails) -> 0.5
        let periods = vec![
            PeriodFunding {
                funded: 1.0,
                planned: 1.0,
                claimant: Some(0),
            },
            PeriodFunding {
                funded: 0.5,
                planned: 1.0,
                claimant: Some(1),
            },
        ];
        assert!((g.score_path(&periods) - 0.5).abs() < 1e-12);
    }

    #[test]
    fn continuous_is_dollar_weighted() {
        let g = GoalUnit::FractionOfCostFunded;
        // $90 funded of $100 planned across uneven periods
        let periods = vec![
            PeriodFunding {
                funded: 80.0,
                planned: 80.0,
                claimant: None,
            },
            PeriodFunding {
                funded: 10.0,
                planned: 20.0,
                claimant: None,
            },
        ];
        assert!((g.score_path(&periods) - 0.9).abs() < 1e-12);
    }

    // ----- comparator -----

    fn goals() -> Vec<Goal> {
        vec![
            Goal {
                id: GoalId::new("housing"),
                priority: 1,
                jnd: 0.03,
                unit: GoalUnit::FractionOfCostFunded,
            },
            Goal {
                id: GoalId::new("domestic"),
                priority: 2,
                jnd: 0.045,
                unit: GoalUnit::FractionOfCostFunded,
            },
        ]
    }
    /// A candidate with constant per-seed scores `[housing, domestic]` repeated
    /// over `n` common seeds — zero paired variance, so the band is the JND floor
    /// and the mean delta is exact (the analogue of the old `se → 0` stats).
    fn paired(housing: f64, domestic: f64, n: usize) -> PairedScores {
        PairedScores {
            by_goal: vec![vec![housing; n], vec![domestic; n]],
        }
    }

    #[test]
    fn leximin_descends_past_a_tie_to_the_first_separating_goal() {
        let g = goals();
        // goal 1 (housing) within JND -> tie; goal 2 (domestic) separates
        let a = paired(0.90, 0.80, 8);
        let b = paired(0.91, 0.60, 8);
        assert_eq!(leximin_compare(&g, &a, &b), Ordering::Greater); // a wins on domestic
        assert_eq!(first_discriminating_goal(&g, &a, &b).unwrap().0, 1);
    }

    #[test]
    fn leximin_decides_at_top_goal_and_ignores_lower() {
        let g = goals();
        // goal 1 separates (>0.03) -> goal 2 never consulted
        let a = paired(0.95, 0.10, 8);
        let b = paired(0.80, 0.99, 8);
        assert_eq!(leximin_compare(&g, &a, &b), Ordering::Greater); // a wins on housing alone
        assert_eq!(first_discriminating_goal(&g, &a, &b).unwrap().0, 0);
    }

    #[test]
    fn co_optimal_returns_the_tie_cluster_not_a_single_winner() {
        let g = goals();
        let cands = vec![
            ("rt_a", paired(0.90, 0.80, 8)),
            ("rt_b", paired(0.91, 0.81, 8)), // ties a on both (within JND)
            ("rt_c", paired(0.90, 0.50, 8)), // loses domestic
        ];
        let surv = co_optimal(&g, &cands);
        assert!(surv.contains(&&"rt_a") && surv.contains(&&"rt_b"));
        assert!(!surv.contains(&&"rt_c"));
    }

    #[test]
    fn cyclic_preferences_are_explicitly_indeterminate_in_every_input_order() {
        let g = goals();
        let cands = [
            ("a", paired(0.90, 0.80, 8)),
            ("b", paired(0.92, 0.70, 8)),
            ("c", paired(0.94, 0.60, 8)),
        ];
        assert_eq!(
            leximin_compare(&g, &cands[0].1, &cands[1].1),
            Ordering::Greater
        );
        assert_eq!(
            leximin_compare(&g, &cands[1].1, &cands[2].1),
            Ordering::Greater
        );
        assert_eq!(
            leximin_compare(&g, &cands[2].1, &cands[0].1),
            Ordering::Greater
        );
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let reordered: Vec<_> = order.into_iter().map(|i| cands[i].clone()).collect();
            assert!(co_optimal(&g, &reordered).is_empty());
        }
    }

    #[test]
    #[should_panic(expected = "at least two paths")]
    fn a_single_path_cannot_establish_a_ranking() {
        leximin_compare(&goals(), &paired(0.9, 0.8, 1), &paired(0.1, 0.2, 1));
    }

    #[test]
    fn paired_band_resolves_what_unpaired_quadrature_would_tie() {
        // A material (> JND 0.045) separation on `domestic` carried by per-seed
        // deltas that are noisy MARGINALLY but tightly PAIRED under CRN: each
        // candidate swings ±0.30 across seeds (marginal SE huge), yet every
        // paired delta is exactly +0.10 (b is a-0.10 on every seed). The paired
        // band is ~0 so +0.10 decides; the old 2·√(se_a²+se_b²) band (≈ 2·0.30·√2
        // / … ) would have been enormous and called it a tie.
        let g = goals();
        let swing = [0.30, 0.90, 0.20, 0.80, 0.40, 0.70, 0.10, 0.60];
        let a = PairedScores {
            by_goal: vec![vec![0.90; 8], swing.to_vec()],
        };
        let b = PairedScores {
            by_goal: vec![vec![0.90; 8], swing.iter().map(|x| x - 0.10).collect()],
        };
        let (mean, band) = paired_goal_band(&a.by_goal[1], &b.by_goal[1], g[1].jnd);
        assert!((mean - 0.10).abs() < 1e-12);
        assert!(
            band < 0.10,
            "paired band {band} should not tie a +0.10 delta"
        );
        assert_eq!(leximin_compare(&g, &a, &b), Ordering::Greater);
    }
}
