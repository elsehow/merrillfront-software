//! Versioned housing-quality measurement. Native grade vectors remain raw
//! evidence; one phase quality goal replaces them in the utility profile.
use super::sum;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const MAPPING: &str = "bedrooms-times-niceness-monthly-v1";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Home {
    pub bedrooms: u32,
    pub niceness_percentile: u32,
}
impl Home {
    pub fn quality(&self) -> Result<f64> {
        ensure!(
            self.bedrooms > 0 && self.niceness_percentile <= 100,
            "invalid housing characteristics"
        );
        Ok(f64::from(self.bedrooms) * f64::from(self.niceness_percentile))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Phase {
    pub phase: String,
    pub goal: String,
    /// Month offsets from the bound simulation start; end is exclusive.
    pub start_month: u32,
    pub end_month: u32,
    /// Fixed authored aspiration, never the selected home or arm's budget.
    pub target: Home,
    /// Complete phase grade set to replace, never the ownership goal.
    pub replaces: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Period {
    pub month: u32,
    pub phase: Option<String>,
    /// Null means characteristics unavailable, never an invented zero home.
    pub home: Option<Home>,
    /// Existing native 99% essential-funding requirement; not a new penalty.
    pub funded: bool,
}

/// Lookup of native occupied phase/rung/tenure against the bound policy's
/// catalogue. Conflicting catalogues across policy branches are unavailable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Choice {
    pub phase: String,
    pub rung: u8,
    pub owned: bool,
    pub home: Home,
}

#[derive(Clone, Debug, Serialize)]
pub struct Attainment {
    pub attainment: f64,
    pub lived_months: usize,
    pub months: Vec<MonthAttainment>,
}
#[derive(Clone, Debug, Serialize)]
pub struct MonthAttainment {
    pub month: u32,
    pub actual_quality: f64,
    pub target_quality: f64,
    pub funded: bool,
    pub attainment: f64,
}

pub fn validate(phases: &[Phase]) -> Result<()> {
    let mut names = BTreeSet::new();
    let mut goals = BTreeSet::new();
    let mut replaced = BTreeSet::new();
    let mut windows = Vec::new();
    for p in phases {
        ensure!(
            !p.phase.trim().is_empty() && names.insert(&p.phase),
            "duplicate or empty housing phase"
        );
        ensure!(
            p.goal == format!("{}_housing_quality", p.phase) && goals.insert(&p.goal),
            "invalid housing quality goal ID"
        );
        ensure!(
            p.start_month < p.end_month && p.target.quality()? > 0.,
            "invalid housing target/window"
        );
        ensure!(
            !p.replaces.is_empty(),
            "housing phase has no grade replacement"
        );
        let prefix = format!("{}_grade_r", p.phase);
        for id in &p.replaces {
            ensure!(
                id.strip_prefix(&prefix)
                    .and_then(|s| s.parse::<u32>().ok())
                    .is_some_and(|r| r > 0)
                    && replaced.insert(id),
                "invalid or duplicate replaced housing grade"
            );
        }
        windows.push((p.start_month, p.end_month));
    }
    windows.sort_unstable();
    ensure!(
        windows.windows(2).all(|w| w[0].1 <= w[1].0),
        "overlapping housing phases"
    );
    Ok(())
}

/// Require the exact native timeline, including explicit phase-free months.
/// A null trace or unknown relevant characteristics returns unavailable.
pub fn measure(
    phases: &[Phase],
    periods: Option<&[Period]>,
    lifespan: u32,
) -> Result<Option<BTreeMap<String, Attainment>>> {
    validate(phases)?;
    if phases.iter().all(|p| p.start_month >= lifespan) {
        return Ok(Some(
            phases
                .iter()
                .map(|p| {
                    (
                        p.goal.clone(),
                        Attainment {
                            attainment: 1.,
                            lived_months: 0,
                            months: vec![],
                        },
                    )
                })
                .collect(),
        ));
    }
    let Some(periods) = periods else {
        return Ok(None);
    };
    ensure!(
        periods.len() == lifespan as usize,
        "housing timeline is incomplete"
    );
    let mut by_month = BTreeMap::new();
    for p in periods {
        ensure!(
            p.month < lifespan && by_month.insert(p.month, p).is_none(),
            "duplicate or out-of-range housing month"
        );
        if let Some(home) = &p.home {
            home.quality()?;
        }
        ensure!(
            p.phase.is_some() || p.home.is_none(),
            "housing characteristics without a phase"
        );
    }
    let mut result = BTreeMap::new();
    for phase in phases {
        let mut months = Vec::new();
        let target_quality = phase.target.quality()?;
        for month in phase.start_month..phase.end_month.min(lifespan) {
            let p = by_month.get(&month).context("missing housing month")?;
            ensure!(
                p.phase.as_deref() == Some(&phase.phase),
                "housing phase differs from fixed profile window"
            );
            let Some(home) = &p.home else {
                return Ok(None);
            };
            let actual_quality = home.quality()?;
            let attainment = if p.funded {
                (actual_quality / target_quality).min(1.)
            } else {
                0.
            };
            months.push(MonthAttainment {
                month,
                actual_quality,
                target_quality,
                funded: p.funded,
                attainment,
            });
        }
        let n = months.len();
        let attainment = if n == 0 {
            1.
        } else {
            sum(months.iter().map(|m| m.attainment)) / n as f64
        };
        result.insert(
            phase.goal.clone(),
            Attainment {
                attainment,
                lived_months: n,
                months,
            },
        );
    }
    Ok(Some(result))
}
