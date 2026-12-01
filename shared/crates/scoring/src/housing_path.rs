//! Monthly housing outcomes from funded native receipts. No purchase-year
//! inference: a sale, lower-grade move or funding shortfall changes that month's
//! outcome immediately. The pure reducer is also usable by the fast evaluator.
use crate::{goal_funding::GoalYearFunding, goal_funding::OwnAndHoldSpec};
use sim::{
    housing_accounting::{HousingObservation, Occupancy},
    view::SimView,
};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct HousingMonth {
    pub observation: HousingObservation,
    pub essential_paid_usd: f64,
}

/// Read an all-month trace or retain the legacy evaluator when no observations
/// exist. A partial trace cannot fall back to an earlier purchase signal.
pub(crate) fn observed(view: &SimView<'_>, cap: usize) -> Option<Vec<HousingMonth>> {
    let start = view.horizon().start_at.date();
    let withdrawals = view.collect_withdrawals_by_month();
    let mut months = BTreeMap::new();
    for env in view
        .log()
        .iter()
        .filter(|e| e.variant == sim::housing_accounting::VARIANT)
    {
        let receipt = sim::housing_accounting::decode(env).expect("invalid housing receipt");
        assert!(receipt.valid(), "invalid housing receipt values");
        let Some(observation) = receipt.observation else {
            continue;
        };
        let d = env.occurred_at.date();
        let m = (d.year() - start.year()) * 12 + d.month() as i32 - start.month() as i32;
        assert!(m >= 0, "housing observation before evaluation");
        let m = m as usize;
        if m >= cap {
            continue;
        }
        let w = withdrawals
            .get(m)
            .and_then(Option::as_ref)
            .expect("unfunded housing observation");
        assert!(
            months
                .insert(
                    m,
                    HousingMonth {
                        observation,
                        essential_paid_usd: w.essential.to_f64_lossy(),
                    }
                )
                .is_none(),
            "duplicate monthly housing observation"
        );
    }
    if months.is_empty() {
        return None;
    }
    assert_eq!(months.len(), cap, "incomplete monthly housing observations");
    Some(
        (0..cap)
            .map(|m| {
                months
                    .remove(&m)
                    .expect("missing monthly housing observation")
            })
            .collect(),
    )
}

/// Housing service is a lived monthly outcome. Every lived month in the goal's
/// window is a denominator, including months after a sale or a downgrade. The
/// same 99% essential-funding tolerance as the conditional controller applies.
/// Year aggregation preserves partial-year changes instead of crediting a full
/// year merely because a purchase occurred in that year.
pub fn funding_by_year(
    spec: &OwnAndHoldSpec,
    phase: &str,
    owned_only: bool,
    months: &[HousingMonth],
    years: &[i32],
) -> Vec<GoalYearFunding> {
    assert_eq!(months.len(), years.len());
    let mut totals = BTreeMap::<i32, (f64, f64)>::new();
    for (m, &year) in months.iter().zip(years) {
        assert!(m.observation.valid());
        assert!(m.essential_paid_usd.is_finite() && m.essential_paid_usd >= 0.);
        if year < spec.window_start_year || year >= spec.sale_year {
            continue;
        }
        let entry = totals.entry(year).or_default();
        entry.1 += 1.;
        let reaches = matches!(&m.observation.occupancy, Some(Occupancy { phase: p, rung, owned })
            if p == phase && *rung >= spec.min_rung && (!owned_only || *owned));
        if reaches && m.essential_paid_usd + 0.01 >= m.observation.essential_demand_usd * 0.99 {
            entry.0 += 1.;
        }
    }
    totals
        .into_iter()
        .map(|(year, (funded, planned))| GoalYearFunding {
            year,
            funded: funded / planned,
            planned: 1.,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn month(phase: &str, rung: u8, owned: bool, paid: f64) -> HousingMonth {
        HousingMonth {
            observation: HousingObservation {
                essential_demand_usd: 100.,
                flexible_demand_usd: None,
                occupancy: Some(Occupancy {
                    phase: phase.into(),
                    rung,
                    owned,
                }),
            },
            essential_paid_usd: paid,
        }
    }
    #[test]
    fn sale_and_downgrade_end_credit_in_the_month_they_happen() {
        let spec = OwnAndHoldSpec {
            window_start_year: 2026,
            sale_year: 2028,
            min_rung: 2,
        };
        let mut months = vec![month("family", 2, true, 100.); 6];
        months.extend(vec![month("family", 2, false, 100.); 6]);
        months.extend(vec![month("family", 1, true, 100.); 12]);
        let years: Vec<_> = (0..24).map(|m| 2026 + m / 12).collect();
        let owned = funding_by_year(&spec, "family", true, &months, &years);
        let grade = funding_by_year(&spec, "family", false, &months, &years);
        assert_eq!(owned[0].funded, 0.5);
        assert_eq!(grade[0].funded, 1.);
        assert_eq!(owned[1].funded, 0.);
        assert_eq!(grade[1].funded, 0.);
    }
    #[test]
    fn another_phase_or_unfunded_home_cannot_credit_goal() {
        let spec = OwnAndHoldSpec {
            window_start_year: 2026,
            sale_year: 2027,
            min_rung: 1,
        };
        let months = vec![
            month("empty_nest", 2, true, 100.),
            month("family", 2, true, 20.),
            month("family", 1, true, 99.),
        ];
        let scored = funding_by_year(&spec, "family", true, &months, &[2026; 3]);
        assert_eq!(scored[0].funded, 1. / 3.);
    }
}

/// Preserve the native occupied home for product-quality scoring. The lookup
/// is from the bound continuation's catalogue, not from the grade's ordinal
/// rank or from house price. Unknown catalogues/characteristics stay absent.
pub fn utility_periods(
    view: &SimView<'_>,
    catalogue: Option<&[crate::goal_utility::housing::Choice]>,
) -> Option<Vec<crate::goal_utility::housing::Period>> {
    let catalogue = catalogue?;
    let months = observed(view, crate::lived_months(view) as usize)?;
    Some(quality_periods(&months, catalogue))
}

fn quality_periods(
    months: &[HousingMonth],
    catalogue: &[crate::goal_utility::housing::Choice],
) -> Vec<crate::goal_utility::housing::Period> {
    months
        .iter()
        .enumerate()
        .map(|(month, m)| {
            let occupancy = m.observation.occupancy.as_ref();
            let home = occupancy
                .and_then(|o| {
                    catalogue
                        .iter()
                        .find(|c| c.phase == o.phase && c.rung == o.rung && c.owned == o.owned)
                })
                .map(|c| c.home.clone());
            crate::goal_utility::housing::Period {
                month: month as u32,
                phase: occupancy.map(|o| o.phase.clone()),
                home,
                funded: m.essential_paid_usd + 0.01 >= m.observation.essential_demand_usd * 0.99,
            }
        })
        .collect()
}

#[cfg(test)]
mod utility_tests {
    use super::*;
    use crate::goal_utility::housing::{self, Choice, Home, Phase};
    #[test]
    fn native_occupancy_maps_sale_and_downgrade_to_quality_without_ownership_bonus() {
        let home = |bedrooms, niceness_percentile| Home {
            bedrooms,
            niceness_percentile,
        };
        let catalogue = vec![
            Choice {
                phase: "family".into(),
                rung: 1,
                owned: true,
                home: home(4, 80),
            },
            Choice {
                phase: "family".into(),
                rung: 0,
                owned: false,
                home: home(3, 80),
            },
        ];
        let make = |rung, owned, paid| HousingMonth {
            observation: HousingObservation {
                essential_demand_usd: 100.,
                flexible_demand_usd: Some(10.),
                occupancy: Some(Occupancy {
                    phase: "family".into(),
                    rung,
                    owned,
                }),
            },
            essential_paid_usd: paid,
        };
        let observed = vec![
            make(1, true, 100.),
            make(0, false, 100.),
            make(0, false, 0.),
        ];
        let periods = quality_periods(&observed, &catalogue);
        let phases = [Phase {
            phase: "family".into(),
            goal: "family_housing_quality".into(),
            start_month: 0,
            end_month: 3,
            target: home(4, 80),
            replaces: vec!["family_grade_r1".into()],
        }];
        let measured = housing::measure(&phases, Some(&periods), 3)
            .unwrap()
            .unwrap();
        assert_eq!(measured["family_housing_quality"].attainment, 1.75 / 3.);
        assert_eq!(periods[1].home, Some(home(3, 80)));
        assert!(!periods[2].funded);
        // An ownership mismatch has no inferred catalogue value.
        let absent = quality_periods(&[make(1, false, 100.)], &catalogue);
        assert!(absent[0].home.is_none());
    }
}
