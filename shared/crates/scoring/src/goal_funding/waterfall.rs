//! The **pure core**: the strict-priority waterfall over per-month demand and
//! pool vectors, plus the yearly aggregation of its slices and the state-derived
//! `own_and_hold` funding. No log parsing, no `SimView` — everything here is a
//! function of plain vectors (see `bindings` for how those are resolved).

use super::plan::{OwnAndHoldSpec, RentPhaseId};
use crate::goal::PeriodFunding;
use std::collections::BTreeMap;

/// One goal's planned demand on a path, per claimant slice — the pure
/// waterfall's input. Each `Vec<f64>` is the per-month planned demand over the
/// path's lived horizon (`0..cap`), already valued in USD.
pub struct GoalDemand {
    /// `(claimant, planned[0..cap])` per binding slice.
    pub claimants: Vec<(Option<u32>, Vec<f64>)>,
    /// A cumulative rental target with one unsplit slice. All targets in a
    /// phase share dollars; ordinary claimant demands remain additive.
    pub rent_phase: Option<RentPhaseId>,
}

/// One active slice-month from the waterfall: a goal's claimant slice funded
/// `funded` of `planned` dollars in month `month`. Month-tagged so the yearly
/// scoring aggregation ([`aggregate_yearly`]) can bucket it; the allocation
/// itself is monthly (the realized pool arrives monthly).
#[derive(Debug, Clone, Copy)]
pub(super) struct SliceFunding {
    pub(super) month: usize,
    pub(super) claimant: Option<u32>,
    pub(super) funded: f64,
    pub(super) planned: f64,
}

/// Pure strict-priority waterfall. `goals` is priority-sorted (rank 1 first);
/// `pool[m]` is the realized flexible dollars in month `m`. Within a month, each
/// goal draws `min(remaining_pool, planned)` before the next; within a goal the
/// funded amount is split across claimant slices **pro-rata by planned share**
/// (claimants carry no relative priority). Emits one [`SliceFunding`] per active
/// slice-month (planned > 0), in chronological order per goal.
/// Rental grades instead draw only the additional cost of their shared phase
/// target, then all receive credit from the final phase budget (ADR 0132).
pub(super) fn waterfall(pool: &[f64], goals: &[GoalDemand]) -> Vec<Vec<SliceFunding>> {
    let cap = pool.len();
    let mut out: Vec<Vec<SliceFunding>> = vec![Vec::new(); goals.len()];
    for m in 0..cap {
        let mut remaining = pool[m].max(0.0);
        let mut rent_funded: BTreeMap<&RentPhaseId, f64> = BTreeMap::new();
        for (gi, g) in goals.iter().enumerate() {
            let total: f64 = g.claimants.iter().map(|(_, p)| p[m]).sum();
            if let Some(phase) = &g.rent_phase {
                let paid = rent_funded.entry(phase).or_default();
                let additional = remaining.min((total - *paid).max(0.0));
                *paid += additional;
                remaining -= additional;
                continue;
            }
            let funded_total = remaining.min(total).max(0.0);
            remaining -= funded_total;
            for (claimant, planned) in &g.claimants {
                let d = planned[m];
                if d <= 0.0 {
                    continue;
                }
                let share = if total > 0.0 {
                    funded_total * (d / total)
                } else {
                    0.0
                };
                out[gi].push(SliceFunding {
                    month: m,
                    claimant: *claimant,
                    funded: share,
                    planned: d,
                });
            }
        }
        // A home delivers every grade whose target it reaches, regardless of
        // the order in which those goals were prioritized. This is shared
        // outcome credit, NOT additional cash spending (ADR 0132).
        for (gi, g) in goals.iter().enumerate() {
            if let Some(phase) = &g.rent_phase {
                let planned: f64 = g.claimants.iter().map(|(_, p)| p[m]).sum();
                if planned > 0.0 {
                    out[gi].push(SliceFunding {
                        month: m,
                        claimant: None,
                        funded: rent_funded[phase].min(planned),
                        planned,
                    });
                }
            }
        }
    }
    out
}

/// One `(goal, calendar-year)` funding datum on one path — the year-preserving
/// twin of [`PeriodFunding`] (which drops the year label inside [`aggregate_yearly`]).
/// `funded`/`planned` are real USD summed across the goal's claimant slices for
/// that year; for an `own_and_hold` goal `funded` is 1.0 (owned) / 0.0 (not),
/// `planned` 1.0 (ADR 0105 — the spending-adherence null needs the year to place
/// an observed run-rate in the *current* year's cloud).
/// Housing rental grades carry overlapping cumulative outcome credit, so these
/// goal records MUST NOT be summed as household spending. Use cashflow/withdrawal
/// traces for actual additive spending totals.
#[derive(Debug, Clone, Copy, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct GoalYearFunding {
    pub year: i32,
    pub funded: f64,
    pub planned: f64,
}

/// Shared fold behind the two yearly aggregations: bucket a goal's monthly
/// waterfall slices by `key(slice, calendar_year)`, accumulating
/// `(funded, planned)` sums per bucket **in slice-emission order** (waterfall
/// emission is chronological, so per-bucket f64 accumulation order — and hence
/// the bits — is identical for both keyings).
fn bucket_yearly<K: Ord>(
    slices: &[SliceFunding],
    year_of_month: &[i32],
    key: impl Fn(&SliceFunding, i32) -> K,
) -> BTreeMap<K, (f64, f64)> {
    let mut buckets: BTreeMap<K, (f64, f64)> = BTreeMap::new();
    for s in slices {
        let y = year_of_month[s.month];
        let e = buckets.entry(key(s, y)).or_insert((0.0, 0.0));
        e.0 += s.funded;
        e.1 += s.planned;
    }
    buckets
}

/// Aggregate a goal's per-month waterfall slices into per-`(claimant,
/// calendar-year)` [`PeriodFunding`] — the uniform yearly scoring granularity.
/// Years are kept in chronological order (the `PNoSustainedBreach` scorer counts
/// consecutive year periods), claimant slices kept distinct (college sums per
/// claimant across years downstream).
pub(super) fn aggregate_yearly(
    slices: &[SliceFunding],
    year_of_month: &[i32],
) -> Vec<PeriodFunding> {
    // (claimant, year) buckets: BTreeMap orders by claimant then year; for a
    // single (None) claimant that is plain chronological year order.
    bucket_yearly(slices, year_of_month, |s, y| (s.claimant, y))
        .into_iter()
        .map(|((claimant, _y), (funded, planned))| PeriodFunding {
            funded,
            planned,
            claimant,
        })
        .collect()
}

/// Year-preserving twin of [`aggregate_yearly`]: folds a goal's monthly waterfall
/// slices into one [`GoalYearFunding`] per calendar year, summing across claimant
/// slices (college's per-claimant slices combine; the observed LM spend is not
/// per-claimant). Same [`bucket_yearly`] fold, keyed by year alone.
pub(super) fn aggregate_yearly_keep_year(
    slices: &[SliceFunding],
    year_of_month: &[i32],
) -> Vec<GoalYearFunding> {
    bucket_yearly(slices, year_of_month, |_s, y| y)
        .into_iter()
        .map(|(year, (funded, planned))| GoalYearFunding {
            year,
            funded,
            planned,
        })
        .collect()
}

/// State-derived `own_and_hold` funding, year-labelled (the primary form): one
/// [`GoalYearFunding`] per lived calendar year in `[window_start_year,
/// sale_year)` — `planned = 1` always, `funded = 1` for years at/after the
/// realized purchase year (the household owned the home then) **when the
/// purchased rung credits this goal** (`rung >= min_rung`, ADR 0118 monotone
/// credit — the bigger house delivers every smaller-grade outcome), else `0`.
pub(super) fn own_and_hold_funding_by_year(
    spec: &OwnAndHoldSpec,
    purchase: Option<(i32, u8)>,
    year_of_month: &[i32],
) -> Vec<GoalYearFunding> {
    use std::collections::BTreeSet;
    let lived_years: BTreeSet<i32> = year_of_month
        .iter()
        .copied()
        .filter(|y| *y >= spec.window_start_year && *y < spec.sale_year)
        .collect();
    lived_years
        .into_iter()
        .map(|y| GoalYearFunding {
            year: y,
            funded: match purchase {
                Some((py, rung)) if y >= py && rung >= spec.min_rung => 1.0,
                _ => 0.0,
            },
            planned: 1.0,
        })
        .collect()
}

/// ADR 0119 GRADE funding, year-labelled: the goal's bound rent-premium
/// waterfall funding MERGED with the ownership trajectory over the grade's
/// window. Per lived window year:
/// - owned at rung >= `min_rung` (year >= purchase year) ⇒ fully funded (1/1) —
///   the grade is lived by owning;
/// - owned at a SMALLER rung ⇒ an active zero (0/1) — the rent lines are
///   suppressed at purchase and the grade is NOT lived (without this the
///   suppressed years would vanish from the breach scorer as inactive);
/// - not owned ⇒ the year's waterfall funding as-is (rent regime).
pub(super) fn grade_funding_by_year(
    spec: &OwnAndHoldSpec,
    purchase: Option<(i32, u8)>,
    year_of_month: &[i32],
    slices: &[SliceFunding],
) -> Vec<GoalYearFunding> {
    use std::collections::BTreeMap;
    use std::collections::BTreeSet;
    let rent_by_year: BTreeMap<i32, (f64, f64)> = aggregate_yearly_keep_year(slices, year_of_month)
        .into_iter()
        .map(|g| (g.year, (g.funded, g.planned)))
        .collect();
    let lived_years: BTreeSet<i32> = year_of_month
        .iter()
        .copied()
        .filter(|y| *y >= spec.window_start_year && *y < spec.sale_year)
        .collect();
    lived_years
        .into_iter()
        .map(|y| {
            let owned_year = matches!(purchase, Some((py, _)) if y >= py);
            let (funded, planned) = if owned_year {
                match purchase {
                    Some((_, rung)) if rung >= spec.min_rung => (1.0, 1.0),
                    _ => (0.0, 1.0),
                }
            } else {
                rent_by_year.get(&y).copied().unwrap_or((0.0, 0.0))
            };
            GoalYearFunding {
                year: y,
                funded,
                planned,
            }
        })
        .collect()
}

/// [`grade_funding_by_year`] with the year label dropped — the
/// [`PeriodFunding`] form the goal-unit scorers consume.
pub(super) fn grade_funding(
    spec: &OwnAndHoldSpec,
    purchase: Option<(i32, u8)>,
    year_of_month: &[i32],
    slices: &[SliceFunding],
) -> Vec<PeriodFunding> {
    grade_funding_by_year(spec, purchase, year_of_month, slices)
        .into_iter()
        .map(|g| PeriodFunding {
            funded: g.funded,
            planned: g.planned,
            claimant: None,
        })
        .collect()
}

/// [`own_and_hold_funding_by_year`] with the year label dropped — the
/// [`PeriodFunding`] form the goal-unit scorers consume.
/// [`crate::goal::GoalUnit::FractionOfCostFunded`] then scores
/// `(years owned) / (possible years)`. Never bought ⇒ all `funded = 0` ⇒ `0`;
/// the denominator is capped at the lived horizon (death shortens both numerator
/// and denominator, so holding to death scores `1.0`).
pub(super) fn own_and_hold_funding(
    spec: &OwnAndHoldSpec,
    purchase: Option<(i32, u8)>,
    year_of_month: &[i32],
) -> Vec<PeriodFunding> {
    own_and_hold_funding_by_year(spec, purchase, year_of_month)
        .into_iter()
        .map(|g| PeriodFunding {
            funded: g.funded,
            planned: g.planned,
            claimant: None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::goal::GoalUnit;

    fn demand(claimants: Vec<(Option<u32>, Vec<f64>)>) -> GoalDemand {
        GoalDemand {
            claimants,
            rent_phase: None,
        }
    }
    fn single(planned: Vec<f64>) -> GoalDemand {
        demand(vec![(None, planned)])
    }

    fn rent(phase: &str, planned: Vec<f64>) -> GoalDemand {
        GoalDemand {
            claimants: vec![(None, planned)],
            rent_phase: Some(RentPhaseId(phase.into())),
        }
    }

    #[test]
    fn shared_rental_credit_costs_one_home_and_respects_interleaved_priorities() {
        // Rent r1 $50, travel $30, rent r2 $90 cumulative, then junior $100.
        // $100 funds a $70 premium home plus travel; $150 funds the $90 home
        // plus travel and $30 junior. No extra $50 charge for the second grade.
        let goals = vec![
            rent("family", vec![50.0; 2]),
            single(vec![30.0; 2]),
            rent("family", vec![90.0; 2]),
            single(vec![100.0; 2]),
        ];
        let out = waterfall(&[100.0, 150.0], &goals);
        let funded: Vec<Vec<_>> = out
            .iter()
            .map(|g| g.iter().map(|s| s.funded).collect())
            .collect();
        assert_eq!(
            funded,
            vec![
                vec![50.0, 50.0],
                vec![30.0, 30.0],
                vec![70.0, 90.0],
                vec![0.0, 30.0]
            ]
        );
        for (m, pool) in [100.0, 150.0].iter().enumerate() {
            assert_eq!(
                out[2][m].funded + out[1][m].funded + out[3][m].funded,
                *pool
            );
        }
    }

    #[test]
    fn higher_priority_higher_grade_funds_prerequisites_and_credits_lower_grade() {
        let goals = vec![
            rent("family", vec![90.0; 3]),
            single(vec![30.0; 3]),
            rent("family", vec![50.0; 3]),
        ];
        let out = waterfall(&[40.0, 70.0, 120.0], &goals);
        assert_eq!(
            out[0].iter().map(|s| s.funded).collect::<Vec<_>>(),
            vec![40.0, 70.0, 90.0]
        );
        assert_eq!(
            out[1].iter().map(|s| s.funded).collect::<Vec<_>>(),
            vec![0.0, 0.0, 30.0]
        );
        assert_eq!(
            out[2].iter().map(|s| s.funded).collect::<Vec<_>>(),
            vec![40.0, 50.0, 50.0]
        );
    }

    #[test]
    fn equal_rental_targets_share_credit_but_never_credit_other_phases() {
        let goals = vec![
            rent("family", vec![90.0; 3]),
            rent("family", vec![90.0; 3]),
            rent("empty_nest", vec![90.0; 3]),
        ];
        let out = waterfall(&[0.0, 45.0, 180.0], &goals);
        // Zero marginal cost does not make the second grade free: both need
        // the same underlying home and receive the same partial credit.
        for g in &out[..2] {
            assert_eq!(
                g.iter().map(|s| s.funded).collect::<Vec<_>>(),
                vec![0.0, 45.0, 90.0]
            );
        }
        assert_eq!(
            out[2].iter().map(|s| s.funded).collect::<Vec<_>>(),
            vec![0.0, 0.0, 90.0]
        );
    }

    /// Conservation: the total funded across ALL emitted periods equals the sum
    /// over months of `min(pool, total planned)` — no dollar is created or lost,
    /// and no goal is funded above its plan.
    #[test]
    fn waterfall_conserves_the_pool() {
        let pool = vec![100.0, 50.0, 200.0];
        let goals = vec![
            single(vec![80.0, 40.0, 60.0]),
            single(vec![60.0, 40.0, 30.0]),
        ];
        let out = waterfall(&pool, &goals);

        // Expected total funded = Σ_m min(pool[m], Σ_g planned[g][m]).
        let expected: f64 = (0..pool.len())
            .map(|m| {
                let planned_total: f64 = goals.iter().map(|g| g.claimants[0].1[m]).sum();
                pool[m].min(planned_total)
            })
            .sum();
        let funded_total: f64 = out.iter().flatten().map(|p| p.funded).sum();
        assert!(
            (funded_total - expected).abs() < 1e-9,
            "funded {funded_total} != expected {expected}"
        );
        // No goal funded above its plan, in any emitted period.
        for periods in &out {
            for p in periods {
                assert!(p.funded <= p.planned + 1e-9, "{} > {}", p.funded, p.planned);
            }
        }
    }

    /// A high-priority goal is fully funded before a low-priority one sees a
    /// cent: with `pool < total demand`, rank 1 gets its full plan and rank 2 is
    /// starved by the residual.
    #[test]
    fn high_priority_goal_is_never_starved_by_a_lower_one() {
        // pool 70; goal A (rank 1) wants 50, goal B (rank 2) wants 50.
        let pool = vec![70.0];
        let goals = vec![single(vec![50.0]), single(vec![50.0])];
        let out = waterfall(&pool, &goals);
        assert_eq!(out[0][0].funded, 50.0, "rank-1 fully funded");
        assert_eq!(out[0][0].planned, 50.0);
        assert!(
            (out[1][0].funded - 20.0).abs() < 1e-9,
            "rank-2 gets only the residual 20, got {}",
            out[1][0].funded
        );
    }

    /// Within a goal, funding is split across claimants pro-rata by planned
    /// share — neither claimant is privileged.
    #[test]
    fn within_goal_funding_splits_pro_rata_across_claimants() {
        // One goal, two claimants both due this month (30 and 10), pool 20.
        let pool = vec![20.0];
        let goals = vec![demand(vec![(Some(0), vec![30.0]), (Some(1), vec![10.0])])];
        let out = waterfall(&pool, &goals);
        // total demand 40, funded 20 → each gets half its plan.
        let p0 = out[0].iter().find(|p| p.claimant == Some(0)).unwrap();
        let p1 = out[0].iter().find(|p| p.claimant == Some(1)).unwrap();
        assert!((p0.funded - 15.0).abs() < 1e-9, "claimant 0: {}", p0.funded);
        assert!((p1.funded - 5.0).abs() < 1e-9, "claimant 1: {}", p1.funded);
    }

    /// A half-funded college (one of two claimants cleared) scores 0.5, NOT 1.0
    /// — the reconstructed (year-aggregated) `PeriodFunding` feeds the
    /// increment-1 scorer faithfully.
    #[test]
    fn fifty_percent_funded_college_does_not_score_one() {
        // Kid 0 due in months 0,1; kid 1 due in months 2,3. Pool covers kid 0
        // fully then runs dry. All four months in one calendar year.
        let pool = vec![100.0, 100.0, 0.0, 0.0];
        let goals = vec![demand(vec![
            (Some(0), vec![100.0, 100.0, 0.0, 0.0]),
            (Some(1), vec![0.0, 0.0, 100.0, 100.0]),
        ])];
        let slices = waterfall(&pool, &goals);
        let periods = aggregate_yearly(&slices[0], &[2026, 2026, 2026, 2026]);
        let unit = GoalUnit::FractionOfClaimantsCleared {
            clear_threshold: 0.95,
            claimants: 2,
        };
        let score = unit.score_path(&periods);
        assert!(
            (score - 0.5).abs() < 1e-12,
            "kid 0 cleared, kid 1 starved → 0.5, got {score}"
        );
    }

    /// `aggregate_yearly` sums each goal's monthly slices into one period per
    /// `(claimant, calendar year)`, in chronological year order (what the
    /// consecutive-run `PNoSustainedBreach` scorer needs).
    #[test]
    fn aggregate_yearly_buckets_months_into_calendar_years() {
        // 24 months across 2026 (0..11) and 2027 (12..23), $10 planned each, of
        // which only $6 funded — one (None) period per year.
        let slices: Vec<SliceFunding> = (0..24)
            .map(|m| SliceFunding {
                month: m,
                claimant: None,
                funded: 6.0,
                planned: 10.0,
            })
            .collect();
        let year_of_month: Vec<i32> = (0..24i32).map(|m| 2026 + m / 12).collect();
        let periods = aggregate_yearly(&slices, &year_of_month);
        assert_eq!(periods.len(), 2, "two calendar-year periods");
        for p in &periods {
            assert!(
                (p.funded - 72.0).abs() < 1e-9,
                "12×6 funded, got {}",
                p.funded
            );
            assert!((p.planned - 120.0).abs() < 1e-9, "12×10 planned");
            assert_eq!(p.claimant, None);
        }
        // A FractionOfCostFunded goal sees 144/240 = 0.6 dollar-weighted.
        let score = GoalUnit::FractionOfCostFunded.score_path(&periods);
        assert!((score - 0.6).abs() < 1e-9, "got {score}");
    }

    /// `own_and_hold` (tk 215qsp): the state-derived funding scores
    /// `(years owned) / (possible years in [window_start, sale_year))`. A path
    /// that owns from the realized purchase year onward, scored via the existing
    /// `FractionOfCostFunded` unit.
    fn own_and_hold_score(window_start: i32, sale_year: i32, purchase_year: Option<i32>) -> f64 {
        own_and_hold_score_rung(window_start, sale_year, purchase_year.map(|y| (y, 1)), 1)
    }

    /// Rung-aware form (ADR 0118): score with an explicit `(purchase_year,
    /// purchased_rung)` against a goal demanding `min_rung`.
    fn own_and_hold_score_rung(
        window_start: i32,
        sale_year: i32,
        purchase: Option<(i32, u8)>,
        min_rung: u8,
    ) -> f64 {
        // One year of months per calendar year in [window_start, sale_year).
        let spec = OwnAndHoldSpec {
            window_start_year: window_start,
            sale_year,
            min_rung,
        };
        let n_years = (sale_year - window_start).max(0) as usize;
        let year_of_month: Vec<i32> = (0..n_years * 12)
            .map(|m| window_start + (m / 12) as i32)
            .collect();
        let periods = own_and_hold_funding(&spec, purchase, &year_of_month);
        assert_eq!(periods.len(), n_years, "one period per possible year");
        GoalUnit::FractionOfCostFunded.score_path(&periods)
    }

    /// ADR 0119 grade merge: a rent-funded year, an owned-at-grade year, and an
    /// owned-below-grade year all read correctly through one goal.
    #[test]
    fn grade_merge_rent_or_owned_years() {
        let spec = OwnAndHoldSpec {
            window_start_year: 2029,
            sale_year: 2033,
            min_rung: 2,
        };
        // 4 years of months, 2029..2032. The rent premium funds fully in 2029,
        // half in 2030; the purchase (rung 2) lands in 2031 — after which the
        // rent slices are suppressed (planned 0), like the sim does.
        let year_of_month: Vec<i32> = (0..48).map(|m| 2029 + m / 12).collect();
        let slices: Vec<SliceFunding> = (0..48)
            .map(|m| {
                let (funded, planned) = match m / 12 {
                    0 => (100.0, 100.0),
                    1 => (50.0, 100.0),
                    _ => (0.0, 0.0), // suppressed post-purchase
                };
                SliceFunding {
                    month: m,
                    claimant: None,
                    funded,
                    planned,
                }
            })
            .collect();
        let years = grade_funding_by_year(&spec, Some((2031, 2)), &year_of_month, &slices);
        assert_eq!(
            years,
            vec![
                GoalYearFunding {
                    year: 2029,
                    funded: 1200.0,
                    planned: 1200.0
                },
                GoalYearFunding {
                    year: 2030,
                    funded: 600.0,
                    planned: 1200.0
                },
                GoalYearFunding {
                    year: 2031,
                    funded: 1.0,
                    planned: 1.0
                },
                GoalYearFunding {
                    year: 2032,
                    funded: 1.0,
                    planned: 1.0
                },
            ]
        );

        // Same path, but the purchase was rung 1 — BELOW this grade: the owned
        // years are ACTIVE zeros (the grade is not lived), never inactive.
        let years = grade_funding_by_year(&spec, Some((2031, 1)), &year_of_month, &slices);
        assert_eq!(
            years[2],
            GoalYearFunding {
                year: 2031,
                funded: 0.0,
                planned: 1.0
            }
        );
        assert_eq!(
            years[3],
            GoalYearFunding {
                year: 2032,
                funded: 0.0,
                planned: 1.0
            }
        );

        // Never buys: pure rent regime — the waterfall years pass through
        // (including the inactive suppressed-shape tail, here planned 0).
        let years = grade_funding_by_year(&spec, None, &year_of_month, &slices);
        assert_eq!(years[0].funded, 1200.0);
        assert_eq!(years[1].funded, 600.0);
        assert_eq!(years[2].planned, 0.0, "no purchase, no demand: inactive");
    }

    /// The grade\'s breach unit reads the merged series: buying AT grade turns
    /// would-be-suppressed years into funded ones; buying BELOW grade turns
    /// them into breaches.
    #[test]
    fn grade_merge_feeds_the_breach_unit() {
        let spec = OwnAndHoldSpec {
            window_start_year: 2029,
            sale_year: 2033,
            min_rung: 2,
        };
        let year_of_month: Vec<i32> = (0..48).map(|m| 2029 + m / 12).collect();
        let slices: Vec<SliceFunding> = (0..48)
            .map(|m| SliceFunding {
                month: m,
                claimant: None,
                funded: if m < 24 { 100.0 } else { 0.0 },
                planned: if m < 24 { 100.0 } else { 0.0 },
            })
            .collect();
        let unit = GoalUnit::PNoSustainedBreach {
            short_threshold: 0.8,
            sustained_periods: 1,
        };
        // Rung-2 purchase in 2031 ⇒ all four window years funded ⇒ no breach.
        let periods = grade_funding(&spec, Some((2031, 2)), &year_of_month, &slices);
        assert!((unit.score_path(&periods) - 1.0).abs() < 1e-9);
        // Rung-1 purchase ⇒ 2031+2032 are active zeros ⇒ sustained breach.
        let periods = grade_funding(&spec, Some((2031, 1)), &year_of_month, &slices);
        assert!(unit.score_path(&periods).abs() < 1e-9);
    }

    /// ADR 0118 monotone credit: buying rung k fulfils every ownership goal
    /// with `min_rung <= k` and none above it.
    #[test]
    fn own_and_hold_monotone_credit_across_rungs() {
        // Rung-2 purchase at window start: credits min_rung 1 and 2 fully…
        for min_rung in [1u8, 2] {
            let s = own_and_hold_score_rung(2029, 2051, Some((2029, 2)), min_rung);
            assert!(
                (s - 1.0).abs() < 1e-9,
                "rung-2 buy must credit min_rung {min_rung}, got {s}"
            );
        }
        // …and rung-3's goal not at all.
        let s = own_and_hold_score_rung(2029, 2051, Some((2029, 2)), 3);
        assert!(
            s.abs() < 1e-9,
            "rung-2 buy must NOT credit min_rung 3, got {s}"
        );
    }

    #[test]
    fn own_and_hold_is_zero_when_the_household_never_buys() {
        // No purchase ⇒ every year unfunded ⇒ 0.
        let s = own_and_hold_score(2029, 2051, None);
        assert!(s.abs() < 1e-9, "never-buy must score 0, got {s}");
    }

    #[test]
    fn own_and_hold_is_one_buying_at_the_window_start_and_holding() {
        // Buy 2029 (window start), own every possible year 2029..2051 ⇒ 1.0.
        let s = own_and_hold_score(2029, 2051, Some(2029));
        assert!(
            (s - 1.0).abs() < 1e-9,
            "buy-at-start-and-hold must score 1.0, got {s}"
        );
    }

    #[test]
    fn own_and_hold_is_partial_for_a_late_buy() {
        // Buy 2040: own 2040..2051 (11 yr) of 2029..2051 (22 yr) ⇒ 0.5.
        let s = own_and_hold_score(2029, 2051, Some(2040));
        assert!(
            (s - 0.5).abs() < 1e-9,
            "late buy (11/22) must score 0.5, got {s}"
        );
    }

    /// Active-only emission: a lumpy goal contributes a period only in months it
    /// is actually due, and those periods are in chronological order.
    #[test]
    fn emits_one_period_per_active_month_in_order() {
        let pool = vec![10.0, 10.0, 10.0];
        // due only in months 0 and 2.
        let goals = vec![single(vec![10.0, 0.0, 10.0])];
        let out = waterfall(&pool, &goals);
        assert_eq!(out[0].len(), 2, "two active months emitted");
        assert!(out[0].iter().all(|p| p.planned == 10.0));
    }
}
