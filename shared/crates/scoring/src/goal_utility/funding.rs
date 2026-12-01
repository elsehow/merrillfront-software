//! Realized goal dollars attributed by the native priority waterfall, divided
//! by authored lived-horizon demand. Never use the legacy mixed-unit vector.
use super::sum;
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const MAPPING: &str = "delivered-planned-funding-v1";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Series {
    pub goal: String,
    pub unit: Unit,
    pub overlapping_credit: bool,
    pub years: Vec<Year>,
}
#[derive(Debug, PartialEq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Unit {
    RealUsd,
    HousingOutcome,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Year {
    pub year: i32,
    pub funded: f64,
    pub planned: f64,
}
#[derive(Debug, Serialize)]
pub struct Attainment {
    pub funded_usd: f64,
    pub planned_usd: f64,
    pub attainment: f64,
    pub years: Vec<Year>,
}

pub fn measure(
    series: Option<&[Series]>,
    spending: &[String],
    native_outcomes: &BTreeSet<String>,
    source_ids: &BTreeSet<String>,
) -> Result<Option<BTreeMap<String, Attainment>>> {
    let Some(series) = series else {
        return Ok(None);
    };
    let mut by_goal = BTreeMap::new();
    for s in series {
        ensure!(
            by_goal.insert(s.goal.clone(), s).is_none(),
            "duplicate funding goal"
        );
    }
    ensure!(
        by_goal.keys().cloned().collect::<BTreeSet<_>>() == *source_ids,
        "funding goal roster differs"
    );
    for id in native_outcomes {
        ensure!(
            by_goal[id].unit == Unit::HousingOutcome,
            "unmapped spending goal {id}"
        );
    }
    let mut result = BTreeMap::new();
    for id in spending {
        let s = by_goal[id];
        ensure!(
            s.unit == Unit::RealUsd && !s.overlapping_credit,
            "spending goal is not independent dollar funding: {id}"
        );
        let mut years = BTreeSet::new();
        for y in &s.years {
            ensure!(years.insert(y.year), "duplicate goal funding year");
            ensure!(
                y.funded.is_finite()
                    && y.planned.is_finite()
                    && y.funded >= 0.0
                    && y.planned >= 0.0,
                "invalid goal funding"
            );
            ensure!(
                y.planned > 0.0 || y.funded == 0.0,
                "funding without planned obligation"
            );
        }
        let funded = sum(s.years.iter().map(|y| y.funded));
        let planned = sum(s.years.iter().map(|y| y.planned));
        ensure!(
            funded.is_finite() && planned.is_finite(),
            "goal funding overflow"
        );
        let mut years = s.years.clone();
        years.sort_by_key(|y| y.year);
        result.insert(
            id.clone(),
            Attainment {
                funded_usd: funded,
                planned_usd: planned,
                attainment: if planned == 0.0 {
                    1.0
                } else {
                    (funded / planned).min(1.0)
                },
                years,
            },
        );
    }
    Ok(Some(result))
}

/// Same aspirations in both alternatives. A lower proposed budget must not
/// make unchanged spending look like higher achievement.
pub fn validate_paired(
    a: &BTreeMap<String, Attainment>,
    b: &BTreeMap<String, Attainment>,
) -> Result<()> {
    ensure!(a.keys().eq(b.keys()), "paired funding goals differ");
    for (id, a) in a {
        let b = &b[id];
        ensure!(
            a.years.len() == b.years.len()
                && a.years.iter().zip(&b.years).all(|(x, y)| x.year == y.year
                    && (x.planned - y.planned).abs() <= 1e-10 * x.planned.max(y.planned)),
            "paired authored funding obligations differ for {id}"
        );
    }
    Ok(())
}
