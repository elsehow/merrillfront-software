//! One household comparison: supported improvements, then existing priorities.
//!
//! Goal means are the declared preference coordinates, not additive utility.
//! The improvement check uses simultaneous bounded-mean intervals, not failure
//! to reject harm. In particular, identical sampled scores are NOT a structural
//! equality certificate. See ADR 0141 for scope, assumptions and limitations.

use crate::{Goal, PairedScores};
use serde::Serialize;
use std::cmp::Ordering;

pub const DECISION_FRAMEWORK: &str = "household-improvement-first-v1";
const ALPHA: f64 = 0.05;

#[derive(Debug, Clone, Serialize)]
pub struct PairedGoalEvidence {
    pub goal: String,
    pub delta: f64,
    /// Descriptive normal approximation; not the improvement decision bound.
    pub ci95: f64,
    pub materiality: f64,
    pub improvement_lower: f64,
    pub improvement_upper: f64,
    pub unchanged_on_sample: bool,
    pub structurally_unchanged: bool,
    pub both_saturated_on_sample: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DecisionReason {
    SupportedImprovement,
    StructuralEquality,
    GoalPriority,
    Unresolved,
}

#[derive(Debug, Clone, Serialize)]
pub struct HouseholdComparison {
    pub framework: &'static str,
    /// Candidate minus reference: +1 preferred, -1 worse, 0 unresolved.
    pub direction: i8,
    pub reason: DecisionReason,
    pub decisive_goal: Option<String>,
    pub goals: Vec<PairedGoalEvidence>,
    pub improvement_confidence: f64,
    pub comparison_family_pairs: usize,
    pub improvement_method: &'static str,
}

impl HouseholdComparison {
    /// The native producer/reducer has verified the identical intervention,
    /// starting facts, worlds and policy. There is no external proof-flag API.
    pub fn certify_identical_intervention(mut self) -> Self {
        assert!(
            self.goals
                .iter()
                .all(|g| g.unchanged_on_sample && g.delta == 0.0),
            "identical modeled interventions produced different scores"
        );
        for goal in &mut self.goals {
            goal.structurally_unchanged = true;
            goal.improvement_lower = 0.0;
            goal.improvement_upper = 0.0;
        }
        self.direction = 0;
        self.decisive_goal = None;
        self.reason = DecisionReason::StructuralEquality;
        self.improvement_method = "native_identical_intervention_and_continuation";
        self
    }

    pub fn ordering(&self) -> Ordering {
        self.direction.cmp(&0)
    }
}

/// Candidate minus reference, with sample variance (ddof=1).
pub fn paired_moments(candidate: &[f64], reference: &[f64]) -> (f64, f64) {
    assert_eq!(candidate.len(), reference.len());
    assert!(
        candidate.len() >= 2,
        "paired uncertainty requires at least two paths"
    );
    assert!(
        candidate
            .iter()
            .chain(reference)
            .all(|x| x.is_finite() && (0.0..=1.0).contains(x)),
        "goal scores must be finite and in [0,1]"
    );
    let n = candidate.len() as f64;
    let mean = candidate
        .iter()
        .zip(reference)
        .map(|(a, b)| a - b)
        .sum::<f64>()
        / n;
    let variance = candidate
        .iter()
        .zip(reference)
        .map(|(a, b)| (a - b - mean).powi(2))
        .sum::<f64>()
        / (n - 1.0);
    (mean, variance)
}

pub fn compare_household(
    goals: &[Goal],
    candidate: &PairedScores,
    reference: &PairedScores,
) -> HouseholdComparison {
    compare_household_in_family(goals, candidate, reference, 1)
}

/// `family_pairs` is the number of predeclared unordered comparisons sharing
/// these futures. Union-bound both tails, all goals and all pairs. The 95%
/// coverage applies only to the new improvement check under iid modeled paths;
/// it is not a familywise guarantee for the legacy priority rule or model error.
pub fn compare_household_in_family(
    goals: &[Goal],
    candidate: &PairedScores,
    reference: &PairedScores,
    family_pairs: usize,
) -> HouseholdComparison {
    assert_eq!(goals.len(), candidate.by_goal.len());
    assert_eq!(goals.len(), reference.by_goal.len());
    assert!(goals.windows(2).all(|g| g[0].priority <= g[1].priority));
    assert!(family_pairs >= 1);
    let paths = candidate.by_goal.first().map_or(0, Vec::len);
    // Maurer & Pontil (2009), Theorem 4, scaled from [0,1] to [-1,1].
    // delta_tail = 0.05 / (2 * goals * pairs), hence ln(2/delta_tail).
    // Use the analytical range 2, NEVER the smaller observed sample range.
    let log = (4.0 * goals.len().max(1) as f64 * family_pairs as f64 / ALPHA).ln();
    let evidence: Vec<_> = goals
        .iter()
        .enumerate()
        .map(|(i, g)| {
            assert!(g.jnd.is_finite() && g.jnd >= 0.0);
            let a = &candidate.by_goal[i];
            let b = &reference.by_goal[i];
            assert_eq!(a.len(), paths, "goals must share the same paths");
            let (delta, variance) = paired_moments(a, b);
            let n = paths as f64;
            let radius = (2.0 * variance * log / n).sqrt() + 14.0 * log / (3.0 * (n - 1.0));
            PairedGoalEvidence {
                goal: g.id.as_str().to_owned(),
                delta,
                ci95: 1.96 * (variance / n).sqrt(),
                materiality: g.jnd,
                improvement_lower: (delta - radius).max(-1.0),
                improvement_upper: (delta + radius).min(1.0),
                unchanged_on_sample: a == b,
                structurally_unchanged: false,
                both_saturated_on_sample: a.iter().chain(b).all(|x| *x == 1.0),
            }
        })
        .collect();
    let improves = evidence.iter().all(|g| g.improvement_lower >= 0.0)
        && evidence.iter().any(|g| g.improvement_lower > 0.0);
    let worsens = evidence.iter().all(|g| g.improvement_upper <= 0.0)
        && evidence.iter().any(|g| g.improvement_upper < 0.0);
    let (direction, reason, decisive_goal) = if improves || worsens {
        (
            if improves { 1 } else { -1 },
            DecisionReason::SupportedImprovement,
            None,
        )
    } else if let Some(g) = evidence
        .iter()
        .find(|g| g.delta.abs() > g.ci95.max(g.materiality))
    {
        (
            if g.delta > 0.0 { 1 } else { -1 },
            DecisionReason::GoalPriority,
            Some(g.goal.clone()),
        )
    } else {
        (0, DecisionReason::Unresolved, None)
    };
    HouseholdComparison {
        framework: DECISION_FRAMEWORK,
        direction,
        reason,
        decisive_goal,
        goals: evidence,
        improvement_confidence: 1.0 - ALPHA,
        comparison_family_pairs: family_pairs,
        improvement_method: "simultaneous_empirical_bernstein_bounded_goal_differences",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{GoalId, GoalUnit};

    fn goals() -> Vec<Goal> {
        ["housing", "travel"]
            .iter()
            .enumerate()
            .map(|(i, id)| Goal {
                id: GoalId::new(*id),
                priority: i as u32 + 1,
                jnd: 0.03,
                unit: GoalUnit::FractionOfCostFunded,
            })
            .collect()
    }
    fn scores(a: f64, b: f64, n: usize) -> PairedScores {
        PairedScores {
            by_goal: vec![vec![a; n], vec![b; n]],
        }
    }

    #[test]
    fn small_supported_benefits_do_not_need_to_clear_materiality() {
        let a = scores(0.805, 0.605, 10_000);
        let b = scores(0.8, 0.6, 10_000);
        let d = compare_household(&goals(), &a, &b);
        assert_eq!(d.reason, DecisionReason::SupportedImprovement);
        assert_eq!(d.direction, 1);
        assert!(
            d.goals
                .iter()
                .all(|g| g.delta < g.materiality && g.improvement_lower > 0.0)
        );
        assert_eq!(compare_household(&goals(), &b, &a).direction, -1);
        assert_eq!(crate::leximin_compare(&goals(), &a, &b), Ordering::Greater);
        let candidates = vec![("a", a), ("b", b)];
        assert_eq!(crate::co_optimal(&goals(), &candidates), vec![&"a"]);
    }

    #[test]
    fn unseen_rare_harm_is_not_certified_away_by_zero_sample_variance() {
        let a = scores(1.0, 0.605, 10_000);
        let b = scores(1.0, 0.6, 10_000);
        let d = compare_household(&goals(), &a, &b);
        assert_eq!(d.reason, DecisionReason::Unresolved);
        assert!(d.goals[0].unchanged_on_sample && d.goals[0].both_saturated_on_sample);
        assert!(d.goals[0].improvement_lower < 0.0 && d.goals[0].improvement_upper > 0.0);
        // Even a seemingly exact positive delta is inconclusive with few paths.
        assert_eq!(
            compare_household(&goals(), &scores(0.805, 0.605, 64), &scores(0.8, 0.6, 64)).direction,
            0
        );
    }

    #[test]
    fn uncertain_harm_and_small_conflicts_remain_unresolved() {
        let mut a = scores(0.805, 0.6, 10_000);
        for (i, x) in a.by_goal[1].iter_mut().enumerate() {
            *x += if i % 2 == 0 { 0.1 } else { -0.1001 };
        }
        let b = scores(0.8, 0.6, 10_000);
        assert_eq!(compare_household(&goals(), &a, &b).direction, 0);
        assert_eq!(
            compare_household(&goals(), &scores(0.805, 0.595, 10_000), &b).direction,
            0
        );
    }

    #[test]
    fn material_conflicts_use_the_existing_priority_rule() {
        let d = compare_household(&goals(), &scores(0.801, 0.4, 64), &scores(0.8, 0.6, 64));
        assert_eq!(d.reason, DecisionReason::GoalPriority);
        assert_eq!(d.direction, -1);
        assert_eq!(d.decisive_goal.as_deref(), Some("travel"));
    }

    #[test]
    fn more_paths_help_but_searching_more_pairs_does_not_create_evidence() {
        let a = scores(0.805, 0.605, 10_000);
        let b = scores(0.8, 0.6, 10_000);
        let single = compare_household(&goals(), &a, &b);
        let family = compare_household_in_family(&goals(), &a, &b, 1_000);
        assert!(family.goals[0].improvement_lower < single.goals[0].improvement_lower);
        assert_eq!(family.direction, 0);
    }

    #[test]
    fn bound_uses_sample_variance_and_analytical_range() {
        let d = compare_household(
            &goals(),
            &scores(0.805, 0.605, 10_000),
            &scores(0.8, 0.6, 10_000),
        );
        let radius = 14.0 * (160.0_f64).ln() / (3.0 * 9999.0);
        assert!((d.goals[0].improvement_lower - (0.005 - radius)).abs() < 1e-12);
        let (mean, variance) = paired_moments(&[0.4, 0.6], &[0.5, 0.5]);
        assert!(mean.abs() < 1e-12 && (variance - 0.02).abs() < 1e-12);
    }
}
