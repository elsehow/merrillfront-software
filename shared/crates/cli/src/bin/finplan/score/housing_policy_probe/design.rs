//! Explicit development support, not a conditional MC sampler. No study seeds.
use anyhow::{Context, Result, ensure};
use scoring::goal_utility::{self as utility, Profile, housing};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use strategy::conditional_plan::native::NativeSpec;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Design {
    pub schema_version: u32,
    pub phase: String,
    pub housing: BTreeMap<String, Aspiration>,
    pub priority_weight_ratio: f64,
    pub essential_tolerance: f64,
    /// Equally weighted authored scenarios. These are NOT fitted frequencies.
    pub prefix_equity_shocks: Vec<f64>,
    pub suffix_equity_shocks: Vec<f64>,
    pub max_replays: usize,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Aspiration {
    pub priority: u32,
    pub target: housing::Home,
}
impl Design {
    pub fn validate(&self) -> Result<()> {
        ensure!(self.schema_version == 1, "unsupported housing probe design");
        ensure!(!self.phase.is_empty(), "housing phase required");
        for shocks in [&self.prefix_equity_shocks, &self.suffix_equity_shocks] {
            ensure!(
                !shocks.is_empty() && shocks.len() <= 8,
                "use 1–8 authored shocks"
            );
            ensure!(
                shocks.iter().all(|v| v.is_finite() && *v > -1. && *v <= 2.),
                "invalid equity shock"
            );
            ensure!(
                !shocks
                    .iter()
                    .enumerate()
                    .any(|(i, x)| shocks[..i].contains(x)),
                "duplicate shock"
            );
        }
        ensure!(
            self.max_replays > 0 && self.max_replays <= 512,
            "probe replay budget must be 1–512"
        );
        ensure!(
            self.essential_tolerance >= 0.
                && self.essential_tolerance
                    < 1. / (self.prefix_equity_shocks.len() * self.suffix_equity_shocks.len())
                        as f64,
            "this development design requires zero failing scenarios; no per-node risk budget reset"
        );
        Ok(())
    }

    pub fn profile(
        &self,
        spec: &NativeSpec,
        goals: &[scoring::GoalPlan],
        bindings: BTreeMap<String, String>,
    ) -> Result<Profile> {
        self.validate()?;
        let catalogue = spec
            .housing
            .as_ref()
            .context("housing catalogue required")?;
        ensure!(
            self.housing.len() == catalogue.phases.len(),
            "explicit fixed aspirations required for every phase"
        );
        let mut p = Profile {
            schema_version: 3, kind: utility::FRAMEWORK.into(), id: "household-housing-probe-draft".into(),
            respondent: "household; experimental preferences".into(), review_status: utility::ReviewStatus::Draft,
            review_source: "Locally declared experimental profile; not household approval".into(),
            rra: f64::from(spec.assumptions.gamma), rra_source: "RRA from the bound native spending policy; does not infer cross-goal weights".into(),
            bindings, essentials: utility::EssentialPreference { mapping: utility::ESSENTIAL_MAPPING.into(), interpretation: "Lifetime essentials eligibility, separate from utility".into(), weight: None },
            admissibility: Some(utility::admissibility::Policy { event: utility::admissibility::EVENT.into(), max_failure_probability:self.essential_tolerance,
                sampling_alpha:0.05, source:"Working tolerance 1/100,000; this authored stress support cannot certify MC risk or model error".into() }),
            goals:vec![], housing:vec![], spending:vec![],
        };
        for phase in &catalogue.phases {
            let aspiration = self
                .housing
                .get(&phase.id)
                .context("missing fixed housing aspiration")?;
            let replaces: Vec<_> = goals
                .iter()
                .filter(|g| {
                    g.goal
                        .id
                        .as_str()
                        .starts_with(&format!("{}_grade_r", phase.id))
                })
                .map(|g| g.goal.id.as_str().to_owned())
                .collect();
            ensure!(!replaces.is_empty(), "phase lacks native housing grades");
            let id = format!("{}_housing_quality", phase.id);
            p.goals.push(utility::GoalPreference {
                id: id.clone(),
                priority: aspiration.priority,
                score_definition: housing::MAPPING.into(),
                interpretation:
                    "Fixed authored aspiration; opportunities never reset this denominator".into(),
                weight: None,
            });
            p.housing.push(housing::Phase {
                phase: phase.id.clone(),
                goal: id,
                start_month: phase.start as u32,
                end_month: phase.end as u32,
                target: aspiration.target.clone(),
                replaces,
            });
        }
        for g in goals {
            let id = g.goal.id.as_str();
            if p.housing.iter().any(|h| h.replaces.iter().any(|r| r == id)) {
                continue;
            }
            let spending =
                g.own_and_hold.is_none() && g.grade_own.is_none() && g.rent_grade.is_none();
            if spending {
                p.spending.push(id.into());
            }
            p.goals.push(utility::GoalPreference {
                id: id.into(),
                priority: g.goal.priority,
                score_definition: if spending {
                    utility::funding::MAPPING
                } else {
                    "native_goal_score_v1"
                }
                .into(),
                interpretation: if spending {
                    "Native priority-waterfall funded dollars / original planned dollars"
                } else {
                    "Retain the independent native ownership attainment"
                }
                .into(),
                weight: None,
            });
        }
        p.apply_priority_gradient(self.priority_weight_ratio)?;
        p.compile()?;
        Ok(p)
    }
}

/// Change only a declared equity shock, retaining native inflation, FX, housing,
/// dividends and bill decomposition from the separately bound control world.
pub(super) fn shock(driver: &mut sim::FrozenDriver, month: usize, shock: f64) -> Result<()> {
    use rust_decimal::prelude::ToPrimitive;
    let mut changed = 0;
    for env in driver
        .emissions
        .get_mut(month)
        .context("shock outside horizon")?
    {
        if let Ok(market::events::MarketEvent::ReturnsObserved { symbol, return_ }) =
            market::codec::decode(env)
            && symbol.as_str() == "SYNTH_STOCKS"
        {
            let value = (1. + return_.value().to_f64().context("invalid control return")?)
                * (1. + shock)
                - 1.;
            *env = market::codec::encode(
                &market::events::MarketEvent::ReturnsObserved {
                    symbol,
                    return_: domain::rate::ReturnRate::new(
                        rust_decimal::Decimal::from_f64_retain(value)
                            .context("invalid shock return")?,
                    ),
                },
                env.id,
                env.occurred_at,
                env.recorded_at,
                env.actor.clone(),
            );
            changed += 1;
        }
    }
    ensure!(changed == 1, "expected exactly one aggregate equity return");
    Ok(())
}

pub(super) fn shared_prefix(
    a: &sim::FrozenDriver,
    b: &sim::FrozenDriver,
    decision: usize,
) -> Result<()> {
    // The decision is after this month's sampler emissions. Include month t.
    ensure!(
        a.turn_timestamps.len() > decision
            && b.turn_timestamps.len() > decision
            && a.turn_timestamps[..=decision] == b.turn_timestamps[..=decision]
            && a.emissions[..=decision] == b.emissions[..=decision],
        "candidate/outer future contradicts the observed event prefix"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn future_change_is_allowed_but_observed_change_is_rejected() {
        use domain::time::{Date, Timestamp};
        let turns: Vec<_> = (1..=3)
            .map(|m| Timestamp::from_date(Date::from_ymd(2026, m, 1).unwrap()))
            .collect();
        let mut a = sim::FrozenDriver {
            seed: 0,
            turn_timestamps: turns.clone(),
            emissions: vec![vec![], vec![], vec![]],
        };
        let mut b = a.clone();
        b.turn_timestamps[2] = Timestamp::from_date(Date::from_ymd(2026, 4, 1).unwrap());
        shared_prefix(&a, &b, 1).unwrap();
        a.turn_timestamps[1] = turns[0];
        assert!(shared_prefix(&a, &b, 1).is_err());
        assert!(shared_prefix(&a, &b, 3).is_err());
    }
    #[test]
    fn design_rejects_duplicate_nonfinite_and_risk_reset() {
        let mut d:Design=serde_json::from_value(serde_json::json!({"schema_version":1,"phase":"family","housing":{},"priority_weight_ratio":0.5,"essential_tolerance":0.00001,"prefix_equity_shocks":[-0.2,0.5],"suffix_equity_shocks":[-0.25,0.25],"max_replays":32})).unwrap();
        d.validate().unwrap();
        d.suffix_equity_shocks[1] = -0.25;
        assert!(d.validate().is_err());
        d.suffix_equity_shocks[1] = f64::NAN;
        assert!(d.validate().is_err());
        d.suffix_equity_shocks[1] = 0.25;
        d.essential_tolerance = 0.3;
        assert!(d.validate().is_err());
    }
}
