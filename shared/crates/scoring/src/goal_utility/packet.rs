//! Native reduction of the existing paired-plan-outcomes packet. No futures
//! are generated. The caller retains/hashes the original packet bytes.

use super::{ESSENTIALS, FRAMEWORK, PathUtility, Profile, ReviewStatus, sum, valid_hash};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// Predeclared comparison count sharing the error budget, not fitted later.
    pub family_pairs: usize,
    /// Assumed absolute error of each path utility. None means unqualified.
    pub utility_error_bound: Option<f64>,
}

fn number(v: &Value, key: &str) -> Result<f64> {
    let x = v[key].as_f64().with_context(|| format!("missing {key}"))?;
    ensure!(x.is_finite() && x >= 0.0, "invalid {key}");
    Ok(x)
}

fn rows(arm: &Value) -> Result<BTreeMap<u64, &Value>> {
    let mut result = BTreeMap::new();
    for row in arm["outcomes"].as_array().context("missing outcomes")? {
        let id = row["world_id"].as_u64().context("invalid world ID")?;
        ensure!(result.insert(id, row).is_none(), "duplicate world ID");
    }
    Ok(result)
}

fn scores(row: &Value, ids: &BTreeSet<String>) -> Result<Option<BTreeMap<String, f64>>> {
    if row["goal_scores"].is_null() {
        return Ok(None);
    }
    let v = row["goal_scores"]
        .as_object()
        .context("goal_scores must be an object")?;
    ensure!(
        v.keys().cloned().collect::<BTreeSet<_>>() == *ids,
        "different goal vectors"
    );
    let result: BTreeMap<_, _> = ids
        .iter()
        .map(|id| Ok((id.clone(), number(&row["goal_scores"], id)?)))
        .collect::<Result<_>>()?;
    ensure!(
        result.values().all(|x| *x <= 1.0),
        "goal attainment exceeds one"
    );
    Ok(Some(result))
}

/// A non-null series must cover every lived month exactly once. We never turn
/// an absent/partial series into fully funded essentials or infer need from
/// total spending, estate, or the amount of shortfall alone.
fn essential_coverage(row: &Value) -> Result<Option<(f64, bool)>> {
    let lifespan = row["lifespan_months"]
        .as_u64()
        .context("invalid lifespan")?;
    let periods = &row["details"]["essential_periods"];
    if periods.is_null() {
        return Ok(None);
    }
    let periods = periods
        .as_array()
        .context("essential periods must be an array")?;
    ensure!(
        periods.len() as u64 == lifespan,
        "essential periods do not cover the lived lifetime"
    );
    let mut by_month = BTreeMap::new();
    for p in periods {
        let m = p["month"].as_u64().context("invalid essential month")?;
        let need = number(p, "need_usd")?;
        let shortfall = number(p, "shortfall_usd")?;
        ensure!(
            m < lifespan && by_month.insert(m, (need, shortfall)).is_none(),
            "duplicate or out-of-range essential month"
        );
        ensure!(shortfall <= need, "essential shortfall exceeds need");
    }
    let need = sum(by_month.values().map(|x| x.0));
    let shortfall = sum(by_month.values().map(|x| x.1));
    ensure!(
        need.is_finite() && shortfall.is_finite(),
        "essential totals overflow"
    );
    if !row["essential_shortfall_usd"].is_null() {
        let exported = number(row, "essential_shortfall_usd")?;
        ensure!(
            (exported - shortfall).abs() <= 0.01_f64.max(1e-10 * exported.max(shortfall)),
            "essential series does not reconcile with exported total"
        );
    }
    Ok(Some((
        if need == 0.0 {
            1.0
        } else {
            1.0 - shortfall / need
        },
        by_month.values().any(|(_, shortfall)| *shortfall > 0.0),
    )))
}

/// Conditional development comparison under an explicit profile. Header hashes
/// are declared identities, not authenticated claims. The caller hashes the
/// exact input file; a Python content seal is retained as a declaration only.
/// Errors mean invalid inputs; absent preferences/capabilities return a report
/// with no scores. No branch falls back to a resource/estate objective.
pub fn compare(
    packet: &Value,
    reference: &str,
    candidate: &str,
    profile: Option<&Profile>,
    options: Options,
) -> Result<Value> {
    ensure!(
        options.family_pairs > 0,
        "comparison family must be positive"
    );
    if let Some(error) = options.utility_error_bound {
        ensure!(
            error.is_finite() && (0.0..=1.0).contains(&error),
            "invalid utility error bound"
        );
    }
    ensure!(
        packet["schema_version"] == 1 && packet["kind"] == "paired_plan_outcomes",
        "unsupported paired packet"
    );
    ensure!(
        packet["accounting"]["numeraire"] == "real_usd",
        "essential coverage requires real USD accounting"
    );
    ensure!(
        packet["accounting"]["scope"]
            .as_str()
            .is_some_and(|x| !x.is_empty()),
        "explicit accounting scope required"
    );
    let sample = packet["sample_status"]
        .as_str()
        .context("missing sample status")?;
    ensure!(
        ["synthetic", "previously_examined", "fresh_fixed_design"].contains(&sample),
        "unknown sample status"
    );
    ensure!(reference != candidate, "distinct comparison arms required");
    let goals = packet["goals"]
        .as_array()
        .context("missing goal definitions")?;
    let mut meanings = BTreeMap::new();
    for g in goals {
        let id = g["id"]
            .as_str()
            .filter(|x| !x.is_empty() && *x != ESSENTIALS)
            .context("invalid goal ID")?;
        let definition = g["score_definition"]
            .as_str()
            .filter(|x| !x.is_empty())
            .context("missing goal meaning")?;
        ensure!(
            meanings.insert(id.to_string(), definition).is_none(),
            "duplicate economic goal"
        );
    }
    ensure!(!meanings.is_empty(), "no economic goals");
    let source_ids: BTreeSet<_> = meanings.keys().cloned().collect();
    if let Some(p) = profile {
        p.validate()?;
        for phase in &p.housing {
            let prefix = format!("{}_grade_r", phase.phase);
            let expected: BTreeSet<_> = source_ids
                .iter()
                .filter(|id| id.starts_with(&prefix))
                .cloned()
                .collect();
            ensure!(
                expected == phase.replaces.iter().cloned().collect() && !expected.is_empty(),
                "incomplete housing grade replacement"
            );
            for id in &phase.replaces {
                meanings.remove(id);
            }
            ensure!(
                meanings
                    .insert(phase.goal.clone(), super::housing::MAPPING)
                    .is_none(),
                "housing goal collides with native goal"
            );
        }
        for id in &p.spending {
            ensure!(
                source_ids.contains(id) && meanings.contains_key(id),
                "spending mapping differs from native goals"
            );
            meanings.insert(id.clone(), super::funding::MAPPING);
        }
        if !p.housing.is_empty() || p.schema_version == 3 {
            ensure!(
                !meanings.keys().any(|id| id
                    .rsplit_once("_grade_r")
                    .is_some_and(|(_, n)| n.parse::<u32>().is_ok())),
                "unmapped housing grades remain"
            );
        }
    }
    let ids: BTreeSet<_> = meanings.keys().cloned().collect();
    let mut arms = BTreeMap::new();
    for arm in packet["arms"].as_array().context("missing arms")? {
        let id = arm["id"]
            .as_str()
            .filter(|x| !x.is_empty())
            .context("invalid arm ID")?;
        ensure!(arms.insert(id, arm).is_none(), "duplicate arm ID");
    }
    let a = arms.get(reference).context("missing reference")?;
    let b = arms.get(candidate).context("missing candidate")?;
    for key in ["engine", "household", "worlds", "scoring", "accounting"] {
        let hash = a["provenance"][key]
            .as_str()
            .context("missing paired identity")?;
        ensure!(
            valid_hash(hash) && a["provenance"][key] == b["provenance"][key],
            "different or invalid paired identity: {key}"
        );
    }
    for arm in [a, b] {
        for key in ["decision", "source"] {
            ensure!(
                arm["provenance"][key].as_str().is_some_and(valid_hash),
                "missing arm {key} identity"
            );
        }
    }
    let missing_preferences = if let Some(p) = profile {
        let missing = p.validate()?;
        ensure!(
            p.goals
                .iter()
                .map(|g| g.id.clone())
                .collect::<BTreeSet<_>>()
                == ids,
            "profile economic goals differ from packet"
        );
        for g in &p.goals {
            ensure!(
                g.score_definition == meanings[&g.id],
                "profile meaning differs for {}",
                g.id
            );
            let source = goals.iter().find(|v| v["id"] == g.id);
            if let Some(priority) = source.and_then(|v| v["authored_context"]["priority"].as_u64())
            {
                ensure!(
                    priority == u64::from(g.priority),
                    "profile priority differs for {}",
                    g.id
                );
            }
        }
        for (key, hash) in &p.bindings {
            ensure!(
                a["provenance"][key] == *hash,
                "profile {key} identity differs"
            );
        }
        missing
    } else {
        vec!["explicit_preference_profile".into()]
    };
    let a = rows(a)?;
    let b = rows(b)?;
    ensure!(
        a.len() >= 2 && a.keys().eq(b.keys()),
        "at least two exactly paired worlds required"
    );
    let mut missing_capabilities: BTreeMap<&str, usize> = BTreeMap::new();
    let mut inputs = Vec::new();
    let mut essential_failures = [0usize; 2];
    let mut essential_observed = [0usize; 2];
    let native_outcomes: BTreeSet<_> = profile.map_or_else(BTreeSet::new, |p| {
        p.goals
            .iter()
            .filter(|g| !p.spending.contains(&g.id) && !p.housing.iter().any(|h| h.goal == g.id))
            .map(|g| g.id.clone())
            .collect()
    });
    for (id, ar) in &a {
        let br = b[id];
        let life = ar["lifespan_months"].as_u64().context("invalid lifespan")?;
        ensure!(
            br["lifespan_months"].as_u64() == Some(life),
            "paired lifetimes differ"
        );
        let mut pair = Vec::new();
        let mut housing_details = Vec::new();
        let mut funding_details = Vec::new();
        for (arm_index, row) in [*ar, br].into_iter().enumerate() {
            let mut g = scores(row, &source_ids)?;
            let observation = essential_coverage(row)?;
            if let Some((_, breached)) = observation {
                essential_observed[arm_index] += 1;
                essential_failures[arm_index] += usize::from(breached);
            }
            let e = observation.map(|(coverage, _)| coverage);
            if g.is_none() {
                *missing_capabilities.entry("goal_scores").or_default() += 1;
            }
            if e.is_none() {
                *missing_capabilities
                    .entry("essential_periods_with_need")
                    .or_default() += 1;
            }
            let h = if let Some(p) = profile.filter(|p| !p.housing.is_empty()) {
                let periods: Option<Vec<super::housing::Period>> =
                    serde_json::from_value(row["housing_periods"].clone())?;
                let measured = super::housing::measure(
                    &p.housing,
                    periods.as_deref(),
                    u32::try_from(life).context("housing lifespan overflow")?,
                )?;
                if let Some(measured) = &measured {
                    if let Some(g) = &mut g {
                        for phase in &p.housing {
                            for id in &phase.replaces {
                                g.remove(id);
                            }
                            g.insert(phase.goal.clone(), measured[&phase.goal].attainment);
                        }
                    }
                } else {
                    *missing_capabilities.entry("housing_periods").or_default() += 1;
                    g = None;
                }
                measured
            } else {
                None
            };
            let funded = if let Some(p) = profile.filter(|p| p.schema_version == 3) {
                let series: Option<Vec<super::funding::Series>> =
                    serde_json::from_value(row["goal_funding_by_year"].clone())?;
                let measured = super::funding::measure(
                    series.as_deref(),
                    &p.spending,
                    &native_outcomes,
                    &source_ids,
                )?;
                if let Some(measured) = &measured {
                    if let Some(g) = &mut g {
                        for (id, a) in measured {
                            g.insert(id.clone(), a.attainment);
                        }
                    }
                } else {
                    *missing_capabilities
                        .entry("goal_funding_by_year")
                        .or_default() += 1;
                    g = None;
                }
                measured
            } else {
                None
            };
            funding_details.push(funded);
            housing_details.push(h);
            pair.push((g, e));
        }
        if let (Some(a), Some(b)) = (&funding_details[0], &funding_details[1]) {
            super::funding::validate_paired(a, b)?;
        }
        inputs.push((*id, pair, housing_details, funding_details));
    }
    let mut report = json!({"schema_version":1,"kind":"native_goal_utility_pair_comparison", "framework":FRAMEWORK,
        "reference":reference,"candidate":candidate,"paths":a.len(),"sample_status":sample,
        "analysis_scope":"development_only; fixed-profile iid model assumptions required for intervals; no fresh-confirmation or model-error claim",
        "declared_packet_content_sha256":packet["content_sha256"],
        "source_provenance":{"reference":arms[reference]["provenance"],"candidate":arms[candidate]["provenance"]},
        "raw_outcomes_retained_in_input":true,"profile":profile,"missing_preferences":missing_preferences,
        "missing_capabilities":missing_capabilities,"status":"insufficient_inputs",
        "preferred":null,"comparison":null,"path_utilities":null,
        "execution_authority":false,"recommendation_eligible":false,
        "measurement_limitations":["Native goal meanings are used as bound in the profile, with explicit versioned housing replacement when requested; missing timing/depth is not invented.",
           "Essential attainment is lifetime need coverage; equal shortfall fractions tie regardless of concentration.",
           "Header hashes and profile review status are declarations, not authentication of source or consent."]});
    let gates = if let Some(policy) = profile.and_then(|p| p.admissibility.as_ref()) {
        let mut gates = Vec::new();
        for i in 0..2 {
            gates.push(if essential_observed[i] == a.len() {
                Some(policy.assess(essential_failures[i], a.len(), options.family_pairs)?)
            } else {
                None
            });
        }
        report["essentials_admissibility"] = json!({"policy":policy,
            "reference":gates[0], "candidate":gates[1],
            "missing_evidence_status":"insufficient_inputs",
            "comparison_scope":"absolute lifetime failure risk, not non-worsening relative to baseline"});
        report["utility_comparison_scope"] = json!(
            "diagnostic goal utility; only admissible arms can be selected; all futures retained in each mean"
        );
        report["measurement_limitations"] = json!([
            "Spending attainment uses native waterfall attribution of realized flexible withdrawals to authored demand, not independently observed recipient transactions.",
            "Essential breaches are any positive monthly shortfall in the lived horizon; no severity averaging or silent monetary epsilon.",
            "Gate bounds and utility intervals have separately declared sampling error budgets; no combined coverage or model-error guarantee.",
            "Profile review and source identities are declarations, not authentication or publication authority."
        ]);
        report["conditional_preferred"] = Value::Null;
        report["selection_reason"] = json!("insufficient_inputs");
        Some(gates)
    } else {
        None
    };
    if !missing_preferences.is_empty() || !missing_capabilities.is_empty() {
        return Ok(report);
    }
    let profile = profile.unwrap();
    let scorer = profile.compile()?;
    let mut paths = Vec::new();
    let mut deltas = Vec::new();
    let mut reference_utilities = Vec::new();
    let mut candidate_utilities = Vec::new();
    let mut goal_deltas: BTreeMap<String, Vec<f64>> = scorer
        .normalized_weights()
        .keys()
        .map(|k| (k.clone(), Vec::new()))
        .collect();
    for (world, pair, housing_details, funding_details) in inputs {
        let x = scorer.score(pair[0].0.as_ref().unwrap(), pair[0].1.unwrap())?;
        let y = scorer.score(pair[1].0.as_ref().unwrap(), pair[1].1.unwrap())?;
        let delta = scorer.delta(&x, &y);
        for (goal, values) in &mut goal_deltas {
            values.push(y.attainment[goal] - x.attainment[goal]);
        }
        reference_utilities.push(x.utility);
        candidate_utilities.push(y.utility);
        deltas.push(delta);
        let mut path = path_report(world, x, y, delta);
        if !profile.housing.is_empty() {
            path["housing"] =
                json!({"reference":housing_details[0],"candidate":housing_details[1]});
        }
        if profile.schema_version == 3 {
            path["funding"] =
                json!({"reference":funding_details[0],"candidate":funding_details[1]});
            path["essential_coverage_diagnostic"] =
                json!({"reference":pair[0].1,"candidate":pair[1].1});
        }
        paths.push(path);
    }
    let n = deltas.len() as f64;
    let mean = sum(deltas.iter().copied()) / n;
    let variance = sum(deltas.iter().map(|d| (d - mean).powi(2))) / (n - 1.0);
    let se = (variance / n).sqrt();
    // Same two-sided bounded empirical-Bernstein rule used by the household
    // comparator, now for ONE scalar in [-1,1]. Use its analytic range 2.
    let log = (4.0 * options.family_pairs as f64 / 0.05).ln();
    let radius = (2.0 * variance * log / n).sqrt() + 14.0 * log / (3.0 * (n - 1.0));
    let sampling = [(mean - radius).max(-1.0), (mean + radius).min(1.0)];
    let qualified = options.utility_error_bound.map(|e| {
        [
            (sampling[0] - 2.0 * e).max(-1.0),
            (sampling[1] + 2.0 * e).min(1.0),
        ]
    });
    let direction = qualified.map_or(0, |i| {
        if i[0] > 0.0 {
            1
        } else if i[1] < 0.0 {
            -1
        } else {
            0
        }
    });
    let reviewed = profile.review_status == ReviewStatus::Reviewed;
    report["status"] = json!(if reviewed {
        "evaluated_under_declared_profile"
    } else {
        "pending_preference_review"
    });
    report["preferred"] = if reviewed && direction != 0 {
        json!(if direction > 0 { candidate } else { reference })
    } else {
        Value::Null
    };
    if let Some(gates) = &gates {
        use super::admissibility::Status::*;
        let a = gates[0].as_ref().unwrap().status;
        let b = gates[1].as_ref().unwrap().status;
        let (choice, reason) = match (a, b) {
            (Admissible, Inadmissible) => (Some(reference), "candidate_inadmissible"),
            (Inadmissible, Admissible) => (Some(candidate), "reference_inadmissible"),
            (Admissible, Admissible) if direction > 0 => {
                (Some(candidate), "admissible_utility_improvement")
            }
            (Admissible, Admissible) if direction < 0 => {
                (Some(reference), "admissible_utility_improvement")
            }
            (Admissible, Admissible) => (None, "utility_difference_unresolved"),
            (Inadmissible, Inadmissible) => (None, "no_admissible_plan"),
            _ => (None, "essentials_evidence_unresolved"),
        };
        report["conditional_preferred"] = json!(choice);
        report["selection_reason"] = json!(reason);
        report["preferred"] = if reviewed { json!(choice) } else { Value::Null };
    }
    report["comparison"] = json!({"mean_reference_utility":sum(reference_utilities)/n,
        "mean_candidate_utility":sum(candidate_utilities)/n,"mean_delta_utility":mean,
        "paired_se":se,"descriptive_normal_ci95":[mean-1.96*se,mean+1.96*se],
        "bounded_sampling_interval":sampling,"sampling_method":"two_sided_empirical_bernstein_analytic_range_2",
        "family_pairs":options.family_pairs,"alpha_total":0.05,
        "assumed_path_utility_error_bound":options.utility_error_bound,"numerically_widened_interval":qualified,
        "conditional_direction":direction,"numerical_qualification":if qualified.is_some() { "assumed_bound" } else { "unquantified" },
        "improved_worlds":deltas.iter().filter(|d| **d>0.0).count(),
        "worsened_worlds":deltas.iter().filter(|d| **d<0.0).count(),
        "unchanged_worlds":deltas.iter().filter(|d| **d==0.0).count(),
        "structural_equality_certified":false});
    report["normalized_weights"] = json!(scorer.normalized_weights());
    report["goal_changes"] = json!(goal_deltas.into_iter().map(|(g, ds)| {
        let mean = sum(ds.iter().copied())/n;
        let summary = json!({"mean_attainment_delta":mean,
            "mean_weighted_attainment_delta":scorer.normalized_weights()[&g]*mean,
            "improved_worlds":ds.iter().filter(|d| **d>0.0).count(),"worsened_worlds":ds.iter().filter(|d| **d<0.0).count()});
        (g, summary)
    }).collect::<BTreeMap<_,_>>());
    report["path_utilities"] = json!(paths);
    Ok(report)
}

fn path_report(world: u64, reference: PathUtility, candidate: PathUtility, delta: f64) -> Value {
    json!({"world_id":world,"reference":reference,"candidate":candidate,"delta_utility":delta,
        "aggregate_attainment_delta":candidate.aggregate_attainment-reference.aggregate_attainment})
}
