//! Monthly housing outcomes from funded native receipts. No purchase-year
//! inference: a sale, lower-grade move or funding shortfall changes that month's
//! outcome immediately. The pure reducer is also usable by the fast evaluator.
use sim::{housing_accounting::HousingObservation, view::SimView};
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

/// Preserve the native occupied home, month by month. The lookup
/// is from the bound continuation's catalogue, not from the grade's ordinal
/// rank or from house price. Unknown catalogues/characteristics stay absent.
pub fn utility_periods(
    view: &SimView<'_>,
    catalogue: Option<&[crate::housing_quality::Choice]>,
) -> Option<Vec<crate::housing_quality::Period>> {
    let catalogue = catalogue?;
    let months = observed(view, crate::lived_months(view) as usize)?;
    Some(quality_periods(&months, catalogue))
}

fn quality_periods(
    months: &[HousingMonth],
    catalogue: &[crate::housing_quality::Choice],
) -> Vec<crate::housing_quality::Period> {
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
            crate::housing_quality::Period {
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
    use crate::housing_quality::{Choice, Home};
    use sim::housing_accounting::Occupancy;
    #[test]
    fn native_occupancy_maps_sale_and_downgrade_to_the_home_lived_in() {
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
        assert_eq!(periods[0].home, Some(home(4, 80)));
        assert!(periods[0].funded);
        assert_eq!(periods[1].home, Some(home(3, 80)));
        assert!(!periods[2].funded);
        // An ownership mismatch has no inferred catalogue value.
        let absent = quality_periods(&[make(1, false, 100.)], &catalogue);
        assert!(absent[0].home.is_none());
    }
}
