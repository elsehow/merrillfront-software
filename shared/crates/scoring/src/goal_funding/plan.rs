//! Plan compilation: the authored `GoalSpec`s → priority-sorted [`GoalPlan`]s,
//! the path-independent goal roster every waterfall/scoring pass binds against.

use crate::goal::{Goal, GoalId, GoalUnit};
use plan_loader::schema::{GoalSpec, GoalUnitYaml};

/// A goal compiled from the plan, ready to bind against any path. **Path-
/// independent**: it holds line *names*, not event ids, because the cashflow
/// `RecurringExpenseStarted` envelopes get fresh `EventId`s on every path — the
/// names are resolved to this path's ids inside
/// [`goal_funding_for_path`](super::goal_funding_for_path).
#[derive(Debug, Clone, PartialEq)]
pub struct GoalPlan {
    pub goal: Goal,
    /// Human display name (authored `GoalSpec.label`), surfaced to the Plan Viewer
    /// / spending monitor so `/check` names goals identically to `/plan` instead of
    /// humanizing the raw `id`. `None` ⇒ the viewer falls back to humanizing `id`.
    /// SCORING-INERT — the leximin objective never reads it.
    pub label: Option<String>,
    /// One group per claimant slice. A goal that doesn't split by claimant has a
    /// single group with `claimant == None`; a college-style goal has one group
    /// per claimant (`Some(0)`, `Some(1)`, …).
    pub bindings: Vec<GoalBindingPlan>,
    /// Present iff this is an `own_and_hold` goal (ADR 0074 Stage B, tk 215qsp).
    /// When set, [`goal_funding_for_path`](super::goal_funding_for_path) bypasses
    /// the flexible-spending waterfall and derives this goal's funding from the
    /// per-path home-ownership trajectory instead (the `bindings` are empty for
    /// such a goal).
    pub own_and_hold: Option<OwnAndHoldSpec>,
    /// Present iff this is an ADR 0119 GRADE goal: the bound rent-premium
    /// funding is MERGED with the ownership trajectory — a year at/after a
    /// purchase of rung >= `min_rung` is fully funded (the grade is lived by
    /// owning), a year after a smaller purchase is an active zero (the rent
    /// lines are suppressed and the grade is not lived), pre-purchase years
    /// keep their waterfall funding.
    pub grade_own: Option<OwnAndHoldSpec>,
    /// Shared cumulative rental demand, separate from presentation grouping.
    pub rent_grade: Option<RentGradePlan>,
}

/// Identity of one phase's shared rental budget. Separate phases never credit
/// one another even if they happen to have the same dollar targets.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct RentPhaseId(pub(super) String);

#[derive(Debug, Clone, PartialEq)]
pub struct RentGradePlan {
    pub phase: RentPhaseId,
    pub cumulative_lines: Vec<String>,
}

/// The window of an `own_and_hold` goal: the household scores the fraction of
/// possible ownership years (`[window_start_year, sale_year)`, over the lived
/// horizon) it actually owned the home.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OwnAndHoldSpec {
    pub window_start_year: i32,
    pub sale_year: i32,
    /// Minimum purchased rung that credits this goal (ADR 0118 monotone
    /// credit): buying rung `k` satisfies every ownership goal with
    /// `min_rung <= k`.
    pub min_rung: u8,
}

/// One claimant slice of a [`GoalPlan`]: the flexible line names this slice sums
/// and the claimant its funding is attributed to.
#[derive(Debug, Clone, PartialEq)]
pub struct GoalBindingPlan {
    pub claimant: Option<u32>,
    pub lines: Vec<String>,
}

/// Convert the plan's goal specs into **priority-sorted** [`GoalPlan`]s (rank 1
/// first), the order the waterfall and the leximin comparator both require.
/// Priorities are validated distinct by the compiler (`validate_goals`), so the
/// sort is a total order.
pub fn goal_plans_from_specs(specs: &[GoalSpec]) -> Vec<GoalPlan> {
    let mut plans: Vec<GoalPlan> = specs
        .iter()
        .map(|s| GoalPlan {
            goal: Goal {
                id: GoalId::new(s.id.clone()),
                priority: s.priority,
                jnd: s.jnd,
                unit: unit_from_yaml(&s.unit),
            },
            label: s.label.clone(),
            bindings: s
                .binds
                .iter()
                .map(|b| GoalBindingPlan {
                    claimant: b.claimant,
                    lines: b.lines.clone(),
                })
                .collect(),
            own_and_hold: match &s.unit {
                GoalUnitYaml::OwnAndHold {
                    window_start_year,
                    sale_year,
                    min_rung,
                } => Some(OwnAndHoldSpec {
                    window_start_year: *window_start_year,
                    sale_year: *sale_year,
                    min_rung: *min_rung,
                }),
                _ => None,
            },
            grade_own: s.grade_own.map(|g| OwnAndHoldSpec {
                window_start_year: g.window_start_year,
                sale_year: g.sale_year,
                min_rung: g.min_rung,
            }),
            rent_grade: s.rent_grade.as_ref().map(|g| RentGradePlan {
                phase: RentPhaseId(g.phase.clone()),
                cumulative_lines: g.cumulative_lines.clone(),
            }),
        })
        .collect();
    plans.sort_by_key(|p| p.goal.priority);
    plans
}

/// Map the plan-loader YAML unit DTO onto the runtime [`GoalUnit`]. The
/// dependency runs scoring → plan-loader, so this 1:1 conversion lives here.
fn unit_from_yaml(u: &GoalUnitYaml) -> GoalUnit {
    match u {
        GoalUnitYaml::FractionOfPeriodsCovered { cover_threshold } => {
            GoalUnit::FractionOfPeriodsCovered {
                cover_threshold: *cover_threshold,
            }
        }
        GoalUnitYaml::FractionOfClaimantsCleared {
            clear_threshold,
            claimants,
        } => GoalUnit::FractionOfClaimantsCleared {
            clear_threshold: *clear_threshold,
            claimants: *claimants,
        },
        GoalUnitYaml::PNoSustainedBreach {
            short_threshold,
            sustained_periods,
        } => GoalUnit::PNoSustainedBreach {
            short_threshold: *short_threshold,
            sustained_periods: *sustained_periods,
        },
        GoalUnitYaml::FractionOfTimesFunded {
            fund_threshold,
            available,
        } => GoalUnit::FractionOfTimesFunded {
            fund_threshold: *fund_threshold,
            available: *available,
        },
        GoalUnitYaml::FractionOfCostFunded => GoalUnit::FractionOfCostFunded,
        // `own_and_hold` reuses the dollar-weighted average scorer: its
        // state-derived `PeriodFunding` carries `planned = 1` per possible year
        // and `funded = 1` per owned year, so `FractionOfCostFunded` yields
        // `(years owned) / (possible years)` directly (tk 215qsp).
        GoalUnitYaml::OwnAndHold { .. } => GoalUnit::FractionOfCostFunded,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_conversion_is_one_to_one() {
        let specs = vec![GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: "housing".into(),
            priority: 1,
            jnd: 0.03,
            unit: GoalUnitYaml::PNoSustainedBreach {
                short_threshold: 0.8,
                sustained_periods: 3,
            },
            binds: vec![plan_loader::schema::GoalBinding {
                claimant: None,
                lines: vec!["rent_premium".into()],
                ..Default::default()
            }],
            group: None,
            label: None,
            description: None,
        }];
        let plans = goal_plans_from_specs(&specs);
        assert_eq!(plans.len(), 1);
        assert_eq!(plans[0].goal.priority, 1);
        assert_eq!(
            plans[0].goal.unit,
            GoalUnit::PNoSustainedBreach {
                short_threshold: 0.8,
                sustained_periods: 3,
            }
        );
        assert_eq!(plans[0].bindings[0].lines, vec!["rent_premium".to_string()]);
    }

    #[test]
    fn goal_plans_sort_by_priority() {
        let mk = |id: &str, pri: u32| GoalSpec {
            grade_own: None,
            rent_grade: None,
            natural_unit: None,
            id: id.into(),
            priority: pri,
            jnd: 0.03,
            unit: GoalUnitYaml::FractionOfCostFunded,
            binds: vec![plan_loader::schema::GoalBinding {
                claimant: None,
                lines: vec![format!("{id}_line")],
                ..Default::default()
            }],
            group: None,
            label: None,
            description: None,
        };
        let plans = goal_plans_from_specs(&[mk("luxe", 5), mk("housing", 1), mk("travel", 3)]);
        let prios: Vec<u32> = plans.iter().map(|p| p.goal.priority).collect();
        assert_eq!(prios, vec![1, 3, 5]);
    }
}
