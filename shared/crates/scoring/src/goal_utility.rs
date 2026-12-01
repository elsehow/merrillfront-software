//! Explicit goal attainment -> one bounded utility per realized future.
//!
//! U = (weighted mean attainment)^(1 - RRA). Estate and spending are
//! deliberately absent from this interface. Native scores become cardinal
//! inputs only under an explicit, versioned interpretation and weight profile.
//! See the bounded-goal-scalar design note; no household defaults are inferred.

pub mod admissibility;
pub mod funding;
pub mod housing;
pub mod packet;

use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const FRAMEWORK: &str = "goal-attainment-crra-v1";
pub const ESSENTIALS: &str = "__essentials__";
pub const ESSENTIAL_MAPPING: &str = "lifetime_need_coverage_v1";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReviewStatus {
    Draft,
    Reviewed,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GoalPreference {
    pub id: String,
    pub priority: u32,
    pub score_definition: String,
    /// Meaning of using this native attainment as an incremental benefit.
    pub interpretation: String,
    /// None records an unanswered preference, never an equal-weight default.
    pub weight: Option<f64>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EssentialPreference {
    pub mapping: String,
    pub interpretation: String,
    pub weight: Option<f64>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    pub schema_version: u32,
    pub kind: String,
    pub id: String,
    pub respondent: String,
    /// A declared review status is provenance, not proof of consent.
    pub review_status: ReviewStatus,
    pub review_source: String,
    pub rra: f64,
    pub rra_source: String,
    /// Household, scoring and accounting identities; worlds/engine may vary.
    pub bindings: BTreeMap<String, String>,
    pub essentials: EssentialPreference,
    pub goals: Vec<GoalPreference>,
    /// Version 2 replaces native housing grades with monthly product attainment.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub housing: Vec<housing::Phase>,
    /// Version 3: essentials eligibility, never an essential utility weight.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub admissibility: Option<admissibility::Policy>,
    /// Version 3: native dollar-funded goals replacing threshold native scores.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spending: Vec<String>,
}

impl Profile {
    pub fn validate(&self) -> Result<Vec<String>> {
        ensure!(
            [1, 2, 3].contains(&self.schema_version) && self.kind == FRAMEWORK,
            "unsupported goal utility profile"
        );
        ensure!(
            self.schema_version == 3 || (self.schema_version == 1) == self.housing.is_empty(),
            "housing mapping requires profile version 2 or 3"
        );
        ensure!(
            (self.schema_version == 3) == self.admissibility.is_some(),
            "admissibility requires profile version 3"
        );
        ensure!(
            self.schema_version == 3 || self.spending.is_empty(),
            "funding mapping requires profile version 3"
        );
        if let Some(policy) = &self.admissibility {
            policy.validate()?;
            ensure!(
                self.essentials.weight.is_none(),
                "essentials gate cannot have a utility weight"
            );
            ensure!(
                !self.essentials.interpretation.trim().is_empty(),
                "essential event interpretation required"
            );
        }
        housing::validate(&self.housing)?;
        ensure!(
            !self.id.trim().is_empty() && !self.respondent.trim().is_empty(),
            "profile identity and respondent required"
        );
        ensure!(
            self.rra.is_finite() && (0.0..1.0).contains(&self.rra),
            "bounded goal utility requires 0 <= RRA < 1; no zero floor is inferred"
        );
        ensure!(!self.rra_source.trim().is_empty(), "RRA source required");
        ensure!(
            self.review_status != ReviewStatus::Reviewed || !self.review_source.trim().is_empty(),
            "reviewed profile requires a review source"
        );
        ensure!(
            self.bindings
                .keys()
                .map(String::as_str)
                .collect::<BTreeSet<_>>()
                == BTreeSet::from(["accounting", "household", "scoring"]),
            "profile needs exact household/scoring/accounting bindings"
        );
        ensure!(
            self.bindings.values().all(|h| valid_hash(h)),
            "invalid profile identity hash"
        );
        ensure!(
            self.essentials.mapping == ESSENTIAL_MAPPING,
            "unsupported essential benefit mapping"
        );
        ensure!(!self.goals.is_empty(), "explicit economic goals required");
        let mut ids = BTreeSet::new();
        let mut missing = Vec::new();
        let mut check = |name: &str, weight: Option<f64>, interpretation: &str| -> Result<()> {
            if let Some(weight) = weight {
                ensure!(
                    weight.is_finite() && weight > 0.0,
                    "{name} weight must be positive and finite"
                );
            } else {
                missing.push(format!("{name}.weight"));
            }
            if interpretation.trim().is_empty() {
                missing.push(format!("{name}.interpretation"));
            }
            Ok(())
        };
        if self.admissibility.is_none() {
            check(
                ESSENTIALS,
                self.essentials.weight,
                &self.essentials.interpretation,
            )?;
        }
        for g in &self.goals {
            ensure!(
                !g.id.trim().is_empty() && g.id != ESSENTIALS && ids.insert(&g.id),
                "duplicate or invalid economic goal ID"
            );
            ensure!(
                g.priority > 0 && !g.score_definition.trim().is_empty(),
                "goal priority and score definition required"
            );
            check(&g.id, g.weight, &g.interpretation)?;
        }
        for phase in &self.housing {
            let goal = self
                .goals
                .iter()
                .find(|g| g.id == phase.goal)
                .ok_or_else(|| anyhow::anyhow!("missing housing quality preference"))?;
            ensure!(
                goal.score_definition == housing::MAPPING,
                "incorrect housing score definition"
            );
            ensure!(
                phase.replaces.iter().all(|id| !ids.contains(id)),
                "housing quality and grades would be counted twice"
            );
        }
        let mut spending = BTreeSet::new();
        for id in &self.spending {
            ensure!(
                spending.insert(id)
                    && self
                        .goals
                        .iter()
                        .any(|g| &g.id == id && g.score_definition == funding::MAPPING),
                "invalid or duplicate spending mapping"
            );
            ensure!(
                !self.housing.iter().any(|p| &p.goal == id),
                "housing cannot also be dollar funding"
            );
        }
        ensure!(
            self.goals
                .iter()
                .all(|g| g.score_definition != funding::MAPPING || spending.contains(&g.id)),
            "funding definition without spending mapping"
        );
        // Same-rank goals may have different weights. All cross-rank pairs
        // must honor the declared ordinal preference, including rank gaps.
        for a in &self.goals {
            for b in &self.goals {
                if a.priority < b.priority
                    && let (Some(wa), Some(wb)) = (a.weight, b.weight)
                {
                    ensure!(
                        wa >= wb,
                        "goal weights contradict priority: {} before {}",
                        a.id,
                        b.id
                    );
                }
            }
        }
        ensure!(
            self.review_status != ReviewStatus::Reviewed || missing.is_empty(),
            "reviewed profile still has unanswered preferences"
        );
        Ok(missing)
    }

    pub fn compile(&self) -> Result<Scorer> {
        let missing = self.validate()?;
        ensure!(
            missing.is_empty(),
            "unanswered preferences: {}",
            missing.join(", ")
        );
        let mut weights: BTreeMap<_, _> = self
            .goals
            .iter()
            .map(|g| (g.id.clone(), g.weight.unwrap()))
            .collect();
        if self.admissibility.is_none() {
            weights.insert(ESSENTIALS.into(), self.essentials.weight.unwrap());
        }
        // Scaling first avoids overflowing large but finite user weights.
        let max = weights.values().copied().fold(0.0, f64::max);
        for w in weights.values_mut() {
            *w /= max;
            ensure!(*w > 0.0, "weight range exceeds floating-point resolution");
        }
        let total = sum(weights.values().copied());
        for w in weights.values_mut() {
            *w /= total;
            ensure!(*w > 0.0, "normalized weight underflow");
        }
        Ok(Scorer {
            rra: self.rra,
            weights,
            include_essentials: self.admissibility.is_none(),
        })
    }

    /// Explicit opt-in for a draft; never silently fill household preferences.
    /// Positions in the ordered economic-goal list, not numeric priority gaps.
    pub fn apply_priority_gradient(&mut self, ratio: f64) -> Result<()> {
        ensure!(
            self.review_status == ReviewStatus::Draft,
            "cannot rewrite reviewed preferences"
        );
        ensure!(
            ratio.is_finite() && ratio > 0.0 && ratio <= 1.0,
            "invalid priority gradient"
        );
        let mut ranks: Vec<_> = self.goals.iter().map(|g| g.priority).collect();
        ranks.sort_unstable();
        ensure!(
            !ranks.is_empty() && ranks.windows(2).all(|w| w[0] < w[1]),
            "gradient requires distinct explicit goal ranks"
        );
        let mut weights = BTreeMap::new();
        let mut weight = 1.0;
        for rank in ranks {
            ensure!(weight > 0.0, "priority gradient underflow");
            weights.insert(rank, weight);
            weight *= ratio;
        }
        for g in &mut self.goals {
            g.weight = Some(weights[&g.priority]);
        }
        Ok(())
    }
}

pub(crate) fn valid_hash(h: &str) -> bool {
    h.len() == 64 && h.bytes().all(|c| c.is_ascii_hexdigit())
}

/// Compensated summation in canonical goal/world order.
pub(crate) fn sum(xs: impl IntoIterator<Item = f64>) -> f64 {
    let mut total = 0.0;
    let mut correction = 0.0;
    for x in xs {
        let next = total + x;
        correction += if total.abs() >= x.abs() {
            (total - next) + x
        } else {
            (x - next) + total
        };
        total = next;
    }
    total + correction
}

#[derive(Clone, Debug)]
pub struct Scorer {
    rra: f64,
    weights: BTreeMap<String, f64>,
    include_essentials: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct PathUtility {
    pub attainment: BTreeMap<String, f64>,
    pub weighted_attainment: BTreeMap<String, f64>,
    pub aggregate_attainment: f64,
    pub utility: f64,
}

impl Scorer {
    pub fn normalized_weights(&self) -> &BTreeMap<String, f64> {
        &self.weights
    }

    pub fn score(
        &self,
        goals: &BTreeMap<String, f64>,
        essential_coverage: f64,
    ) -> Result<PathUtility> {
        ensure!(
            !goals.contains_key(ESSENTIALS),
            "essential coverage is a separate native input"
        );
        let mut attainment = goals.clone();
        ensure!(
            essential_coverage.is_finite() && (0.0..=1.0).contains(&essential_coverage),
            "invalid essential coverage"
        );
        if self.include_essentials {
            attainment.insert(ESSENTIALS.into(), essential_coverage);
        }
        ensure!(
            attainment.keys().eq(self.weights.keys()),
            "missing or extra economic goal"
        );
        ensure!(
            attainment
                .values()
                .all(|x| x.is_finite() && (0.0..=1.0).contains(x)),
            "attainment must be finite in [0,1]"
        );
        let total = sum(self.weights.values().copied());
        let weighted_attainment: BTreeMap<_, _> = attainment
            .iter()
            .map(|(k, a)| (k.clone(), self.weights[k] * a / total))
            .collect();
        let z = sum(attainment.iter().map(|(k, a)| self.weights[k] * a)) / total;
        ensure!(
            z.is_finite() && (0.0..=1.0).contains(&z),
            "aggregate attainment outside [0,1]"
        );
        Ok(PathUtility {
            attainment,
            weighted_attainment,
            aggregate_attainment: z,
            utility: z.powf(1.0 - self.rra),
        })
    }

    /// Candidate minus reference; stable for tiny paired differences and
    /// exactly antisymmetric on swapped inputs. No numerical tie band.
    pub fn delta(&self, reference: &PathUtility, candidate: &PathUtility) -> f64 {
        let a = reference.aggregate_attainment;
        let b = candidate.aggregate_attainment;
        if a == b {
            return 0.0;
        }
        let (lo, hi) = (a.min(b), a.max(b));
        let p = 1.0 - self.rra;
        let magnitude = if lo > 0.0 && hi - lo < lo {
            lo.powf(p) * (p * ((hi - lo) / lo).ln_1p()).exp_m1()
        } else {
            hi.powf(p) - lo.powf(p)
        };
        if b > a { magnitude } else { -magnitude }
    }
}
