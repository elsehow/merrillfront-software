//! Across-path reduction: the per-goal, per-year **spending null** (ADR 0105)
//! — the goal-itemized parallel of [`crate::aggregate_spending_null`], consumed
//! by the spending-adherence monitor (`/check`).

use super::plan::GoalPlan;
use super::waterfall::GoalYearFunding;
use crate::profile_output::{quantiles_101, year_month_of_index};
use crate::stats::median_of;
use domain::time::Timestamp;

/// Per-path per-goal funding, paired with the path's lived-month count, the input
/// [`aggregate_goal_spending_null`] reduces across paths. `cap` gates the
/// survivor-consistent per-year coverage test (a path counts toward year Y only
/// if it lived all of Y's horizon months).
pub struct PathGoalFunding {
    pub cap: u32,
    /// Aligned to the goal roster (priority order); each goal's years ascending.
    pub goals: Vec<Vec<GoalYearFunding>>,
}

/// One calendar-year row of a single goal's spending null (ADR 0105) — the
/// across-path distributions of that goal's annualized DEMAND and its realized
/// FUNDING for the year. `state` goals carry the ownership fraction.
///
/// The two are distinct measurements and `/check` needs the demand one. Placing
/// observed spend inside `funded` asks "is this typical of the simulated
/// OUTCOMES?"; placing it inside `planned` asks "is this what the plan said we
/// would spend?" — which is the adherence question the tab exists to answer.
/// They coincide only while the waterfall fully funds the goal: in the current
/// production null they agree to the dollar in 2026 and drift apart with the
/// horizon (the summed recurring demand sits at the 50th percentile of `funded`
/// in 2026, the 59th by 2034) as the leximin waterfall starts throttling the
/// low-priority rungs. So scoring against `funded` flatters adherence exactly
/// when the plan is under strain — the case the tab most needs to be honest in.
#[derive(Debug, Clone, serde::Serialize)]
pub struct GoalSpendingNullYear {
    pub year: i32,
    /// Paths that lived the whole of this calendar year *and* had the goal active.
    pub n: usize,
    /// 101-pt P0..P100 quantiles of annualized realized funding (real USD;
    /// ownership-fraction for `state` goals).
    pub funded: Vec<f64>,
    /// 101-pt P0..P100 quantiles of annualized plan DEMAND over the same paths,
    /// in the same units — the adherence comparand. Demand is path-dependent
    /// (TPAW-leximin flex goals scale with wealth, so the plan authors a
    /// priority order, not a constant); for fixed-schedule goals every path
    /// carries the same figure and this collapses to a flat array.
    pub planned: Vec<f64>,
    /// Median annualized plan demand — `planned[50]`, kept as its own field
    /// because the lump-schedule reader keys activity off it (`planned_p50 > 0`).
    pub planned_p50: f64,
}

/// A goal's derived lifecycle (ADR 0105 Decision 2) — derived, not authored:
/// [`State`](Self::State) iff `own_and_hold`; else [`Lump`](Self::Lump) iff the
/// goal's planned demand spans at most a short burst of active years; else
/// [`Recurring`](Self::Recurring). Serialized as the lowercase wire strings
/// (`"state"` / `"lump"` / `"recurring"`) the spending-monitor JSON carries
/// (the web viewer's `LifecycleSchema` — do not change the rename).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub enum GoalLifecycle {
    State,
    Lump,
    Recurring,
}

/// One goal's spending null across all emitted years (ADR 0105).
#[derive(Debug, Clone, serde::Serialize)]
pub struct GoalSpendingNull {
    pub id: String,
    /// Authored human display name (`GoalSpec.label`), so the spending monitor
    /// (`/check`) titles goals identically to the Plan Viewer (`/plan`) instead of
    /// humanizing `id`. `None` (serialized `null`) ⇒ the client humanizes `id`.
    pub label: Option<String>,
    /// Derived, not authored (ADR 0105 Decision 2) — see [`GoalLifecycle`].
    pub lifecycle: GoalLifecycle,
    pub years: Vec<GoalSpendingNullYear>,
}

/// Reduce per-path per-goal funding into the per-goal, per-year spending null
/// (ADR 0105) — the goal-itemized parallel of
/// [`crate::aggregate_spending_null`]. For each goal and each calendar year, the
/// across-path distribution of annualized realized funding over paths that fully
/// covered that year's horizon months and had the goal active (planned entry
/// present). Partial boundary years (horizon start/end mid-year) are annualized
/// by `12 / ym_count`; a mid-year death drops the path from that year. Years with
/// no covering active path are omitted. Lifecycle is derived from the result.
pub fn aggregate_goal_spending_null(
    goals: &[GoalPlan],
    per_path: &[PathGoalFunding],
    horizon_start: Timestamp,
) -> Vec<GoalSpendingNull> {
    let max_cap = per_path.iter().map(|p| p.cap).max().unwrap_or(0);
    // Calendar year → its horizon month-indices (BTreeMap ⇒ ascending), the same
    // bucketing `aggregate_spending_null` uses for coverage + annualization.
    let mut idx_by_year: std::collections::BTreeMap<i32, Vec<u32>> = Default::default();
    for m in 0..max_cap {
        let (y, _) = year_month_of_index(horizon_start, m);
        idx_by_year.entry(y).or_default().push(m);
    }

    goals
        .iter()
        .enumerate()
        .map(|(gi, g)| {
            let mut years: Vec<GoalSpendingNullYear> = Vec::new();
            for (&year, months) in &idx_by_year {
                let ym_count = months.len() as u32;
                let scale = 12.0 / ym_count as f64;
                let mut funded: Vec<f64> = Vec::new();
                let mut planned: Vec<f64> = Vec::new();
                for p in per_path {
                    // Survivor-consistent: path lived all of this year's months.
                    if !months.iter().all(|&m| m < p.cap) {
                        continue;
                    }
                    // Goal active this year iff it has an entry (planned > 0 month).
                    if let Some(gy) = p
                        .goals
                        .get(gi)
                        .and_then(|ys| ys.iter().find(|gy| gy.year == year))
                    {
                        funded.push(gy.funded * scale);
                        planned.push(gy.planned * scale);
                    }
                }
                if funded.is_empty() {
                    continue;
                }
                funded.sort_by(|a, b| a.partial_cmp(b).expect("goal funding is finite"));
                // `planned_p50` is taken BEFORE the sort so it stays bit-identical
                // to what this emitter has always produced; `quantiles_101` then
                // needs the sorted copy (it indexes, it does not sort).
                let planned_p50 = median_of(&planned);
                planned.sort_by(|a, b| a.partial_cmp(b).expect("plan demand is finite"));
                years.push(GoalSpendingNullYear {
                    year,
                    n: funded.len(),
                    funded: quantiles_101(&funded),
                    planned: quantiles_101(&planned),
                    planned_p50,
                });
            }
            // Lifecycle (ADR 0105 Decision 2): derived, not authored. `state` for
            // housing; else a one-shot transfer reads as a short BURST of active
            // years — a lump completes within ~the number of near-aged
            // beneficiaries (the household's children), whereas every genuinely
            // recurring goal (luxe, travel, schooling, college) spans many more.
            // `LUMP_MAX_ACTIVE_YEARS` is a display knob on the card style, not a
            // scoring parameter (ADR 0104: display/alerting knobs are not objective
            // parameters). `per_child_lines` sums siblings into one claimant slice,
            // so per-claimant single-year detection can't see it — the burst test
            // can. (A 0-active-year goal — no captured demand — is inert recurring.)
            const LUMP_MAX_ACTIVE_YEARS: usize = 2;
            let active = years.iter().filter(|y| y.planned_p50 > 0.0).count();
            let lifecycle = if g.own_and_hold.is_some() {
                GoalLifecycle::State
            } else if (1..=LUMP_MAX_ACTIVE_YEARS).contains(&active) {
                GoalLifecycle::Lump
            } else {
                GoalLifecycle::Recurring
            };
            GoalSpendingNull {
                id: g.goal.id.as_str().to_string(),
                label: g.label.clone(),
                lifecycle,
                years,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::plan::OwnAndHoldSpec;
    use super::*;
    use crate::goal::{Goal, GoalId, GoalUnit};

    fn goalplan(id: &str, priority: u32, own_and_hold: bool) -> GoalPlan {
        GoalPlan {
            grade_own: None,
            rent_grade: None,
            goal: Goal {
                id: GoalId::new(id),
                priority,
                jnd: 0.02,
                unit: GoalUnit::FractionOfCostFunded,
            },
            label: None,
            bindings: vec![],
            own_and_hold: own_and_hold.then_some(OwnAndHoldSpec {
                window_start_year: 2026,
                sale_year: 2100,
                min_rung: 1,
            }),
        }
    }
    fn gyf(year: i32, funded: f64, planned: f64) -> GoalYearFunding {
        GoalYearFunding {
            year,
            funded,
            planned,
        }
    }

    /// The lifecycle enum serializes to the exact lowercase wire strings the
    /// spending-monitor JSON (web `LifecycleSchema`) expects.
    #[test]
    fn lifecycle_serializes_to_lowercase_wire_strings() {
        for (v, s) in [
            (GoalLifecycle::State, "\"state\""),
            (GoalLifecycle::Lump, "\"lump\""),
            (GoalLifecycle::Recurring, "\"recurring\""),
        ] {
            assert_eq!(serde_json::to_string(&v).unwrap(), s);
        }
    }

    /// The per-goal null (ADR 0105): lifecycle is derived (recurring/lump/state),
    /// the funded cloud is quantiled per year over paths that covered the year and
    /// had the goal active, and a mid-year-dead path is dropped from the years it
    /// didn't fully live.
    #[test]
    fn goal_spending_null_derives_lifecycle_and_survivor_consistent_cloud() {
        use domain::time::{Date, Timestamp};
        // January start ⇒ 2026 = months 0..11, 2027 = months 12..23 (full years).
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        // luxe (recurring: planned in both years), gift (lump: planned only 2027),
        // home (own_and_hold ⇒ state regardless of demand shape).
        let goals = vec![
            goalplan("luxe", 1, false),
            goalplan("gift", 2, false),
            goalplan("home", 3, true),
        ];
        // Path C dies at end of 2026 (cap 12) ⇒ excluded from every 2027+ cloud.
        // luxe spans 3 years (recurring); gift one (lump); home is own_and_hold.
        let per_path = vec![
            PathGoalFunding {
                cap: 36,
                goals: vec![
                    vec![
                        gyf(2026, 10.0, 10.0),
                        gyf(2027, 10.0, 10.0),
                        gyf(2028, 10.0, 10.0),
                    ],
                    vec![gyf(2027, 300.0, 300.0)],
                    vec![gyf(2026, 1.0, 1.0), gyf(2027, 1.0, 1.0)],
                ],
            },
            PathGoalFunding {
                cap: 36,
                goals: vec![
                    vec![
                        gyf(2026, 20.0, 10.0),
                        gyf(2027, 20.0, 10.0),
                        gyf(2028, 20.0, 10.0),
                    ],
                    vec![gyf(2027, 300.0, 300.0)],
                    vec![gyf(2026, 0.0, 1.0), gyf(2027, 1.0, 1.0)],
                ],
            },
            PathGoalFunding {
                cap: 12,
                goals: vec![
                    vec![gyf(2026, 30.0, 10.0)],
                    vec![],
                    vec![gyf(2026, 1.0, 1.0)],
                ],
            },
        ];

        let out = aggregate_goal_spending_null(&goals, &per_path, start);
        assert_eq!(out.len(), 3);

        let luxe = &out[0];
        assert_eq!(luxe.id, "luxe");
        assert_eq!(luxe.lifecycle, GoalLifecycle::Recurring);
        assert_eq!(luxe.years.len(), 3);
        let y26 = &luxe.years[0];
        assert_eq!(y26.year, 2026);
        assert_eq!(y26.n, 3); // all three covered 2026
        assert!((y26.funded[50] - 20.0).abs() < 1e-9); // median of {10,20,30}
        assert!((y26.planned_p50 - 10.0).abs() < 1e-9);
        let y27 = &luxe.years[1];
        assert_eq!(y27.year, 2027);
        assert_eq!(y27.n, 2); // C dropped (cap 12)
        assert!((y27.funded[50] - 15.0).abs() < 1e-9); // median of {10,20}

        let gift = &out[1];
        assert_eq!(gift.lifecycle, GoalLifecycle::Lump); // 1..=2 active years ⇒ one-shot burst
        assert_eq!(gift.years.len(), 1);
        assert_eq!(gift.years[0].year, 2027);
        assert_eq!(gift.years[0].n, 2);
        assert!((gift.years[0].planned_p50 - 300.0).abs() < 1e-9);

        let home = &out[2];
        assert_eq!(home.lifecycle, GoalLifecycle::State); // own_and_hold
        // 2026 ownership cloud over {0,1,1} ⇒ median 1.0.
        assert!((home.years[0].funded[50] - 1.0).abs() < 1e-9);
    }

    /// A two-consecutive-year burst (e.g. a per-child gift summed into one
    /// claimant slice: kid 1 then kid 2) still reads as a `lump`, not recurring.
    #[test]
    fn goal_spending_null_two_year_burst_is_lump() {
        use domain::time::{Date, Timestamp};
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let goals = vec![goalplan("gift", 1, false)];
        let per_path = vec![PathGoalFunding {
            cap: 60,
            goals: vec![vec![
                gyf(2030, 1_000_000.0, 1_000_000.0),
                gyf(2031, 1_000_000.0, 1_000_000.0),
            ]],
        }];
        let out = aggregate_goal_spending_null(&goals, &per_path, start);
        assert_eq!(out[0].lifecycle, GoalLifecycle::Lump); // 2 active years ⇒ still a burst
    }

    /// Boundary-year annualization: a horizon starting mid-year scales the lived
    /// sum by `12 / ym_count`, matching `aggregate_spending_null`.
    #[test]
    fn goal_spending_null_annualizes_partial_boundary_year() {
        use domain::time::{Date, Timestamp};
        // July start ⇒ 2026 has 6 horizon months (0..5) ⇒ scale 12/6 = 2.
        let start = Timestamp::from_date(Date::from_ymd(2026, 7, 1).unwrap());
        let goals = vec![goalplan("luxe", 1, false)];
        let per_path = vec![PathGoalFunding {
            cap: 6,
            goals: vec![vec![gyf(2026, 5.0, 5.0)]],
        }];
        let out = aggregate_goal_spending_null(&goals, &per_path, start);
        let y26 = &out[0].years[0];
        assert_eq!(y26.year, 2026);
        assert!((y26.funded[50] - 10.0).abs() < 1e-9); // 5 * (12/6)
        assert!((y26.planned_p50 - 10.0).abs() < 1e-9);
    }

    /// Demand and delivery are separate distributions, and a THROTTLED goal is
    /// exactly where they part. This is the case `/check` must not conflate: with
    /// demand flat at 100 and the waterfall delivering 60/80/100, spending the
    /// authored 100 is perfectly on-plan — it reads P50 against `planned` and
    /// P100 against `funded`. Scoring adherence on `funded` would call an
    /// on-plan household the most extravagant future in the book.
    #[test]
    fn planned_is_its_own_distribution_and_diverges_from_funded_when_throttled() {
        use domain::time::{Date, Timestamp};
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let goals = vec![goalplan("luxe", 1, false)];
        let per_path = vec![
            PathGoalFunding {
                cap: 12,
                goals: vec![vec![gyf(2026, 60.0, 100.0)]],
            },
            PathGoalFunding {
                cap: 12,
                goals: vec![vec![gyf(2026, 80.0, 100.0)]],
            },
            PathGoalFunding {
                cap: 12,
                goals: vec![vec![gyf(2026, 100.0, 100.0)]],
            },
        ];

        let y26 = &aggregate_goal_spending_null(&goals, &per_path, start)
            .remove(0)
            .years[0];

        // Both are full 101-point clouds, and the median field still names the
        // same number the lump-schedule reader has always keyed off.
        assert_eq!(y26.planned.len(), 101);
        assert_eq!(y26.funded.len(), 101);
        assert!((y26.planned[50] - y26.planned_p50).abs() < 1e-9);

        // Fixed demand ⇒ every path carries the same figure ⇒ a flat cloud.
        assert!(y26.planned.iter().all(|p| (p - 100.0).abs() < 1e-9));

        // Delivery spreads BELOW demand; the divergence is the whole point.
        assert!((y26.funded[0] - 60.0).abs() < 1e-9);
        assert!((y26.funded[50] - 80.0).abs() < 1e-9);
        assert!((y26.funded[100] - 100.0).abs() < 1e-9);
        assert!(y26.funded[50] < y26.planned[50]);
    }
}
