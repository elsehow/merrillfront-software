//! Apply an explicit goal profile, or the legacy resource objective, to a paired packet.
//! This is a comparator, never a model-eligibility or publication authority.
use anyhow::{Context, Result, ensure};
use scoring::trade_value::{Details, Observation};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

#[derive(clap::Args)]
pub struct Args {
    #[arg(long)]
    input: PathBuf,
    #[arg(long)]
    reference: String,
    #[arg(long)]
    candidate: String,
    #[arg(long)]
    opening_trades: PathBuf,
    #[arg(long)]
    conditional_policies: PathBuf,
    /// Resolve a dated policy's exact sources; this does not certify its model.
    #[arg(long)]
    market_inputs: Option<PathBuf>,
    #[arg(long)]
    family_size: usize,
    /// Explicit goal utility replaces the resource objective for this comparison.
    #[arg(long)]
    goal_profile: Option<PathBuf>,
    /// Assumed error per goal utility; omission leaves numerical error unqualified.
    #[arg(long, requires = "goal_profile")]
    goal_utility_error_bound: Option<f64>,
}

fn number(v: &Value, key: &str) -> Result<f64> {
    let x = v[key].as_f64().with_context(|| format!("missing {key}"))?;
    ensure!(x.is_finite() && x >= 0., "invalid {key}");
    Ok(x)
}

fn observations(arm: &Value, ids: &BTreeSet<String>) -> Result<BTreeMap<u64, Observation>> {
    let mut result = BTreeMap::new();
    for row in arm["outcomes"].as_array().context("missing outcomes")? {
        let world = row["world_id"].as_u64().context("invalid world")?;
        let vector = |key: &str| -> Result<Vec<f64>> {
            let values = row[key]
                .as_object()
                .with_context(|| format!("missing {key}"))?;
            ensure!(
                values.keys().cloned().collect::<BTreeSet<_>>() == *ids,
                "different goal vectors"
            );
            ids.iter().map(|id| number(&row[key], id)).collect()
        };
        let spending = number(row, "spending_pv_usd")?;
        let estate = number(row, "estate_pv_usd")?;
        let observation = Observation {
            goal_funding_by_year: None,
            housing_periods: None,
            opening_budget: None,
            resources_usd: spending + estate,
            spending_pv_usd: Some(spending),
            estate_pv_usd: Some(estate),
            essential_shortfall_usd: number(row, "essential_shortfall_usd")?,
            lifespan_months: row["lifespan_months"]
                .as_u64()
                .and_then(|x| u32::try_from(x).ok())
                .context("invalid lifespan")?,
            goal_scores: vector("goal_scores")?,
            goal_funded_usd: vector("goal_funded_usd")?,
            // Detailed records are reconciled by the native packet producer.
            // This comparator consumes the native resource/goal totals only.
            details: Details::default(),
        };
        ensure!(
            result.insert(world, observation).is_none(),
            "duplicate world"
        );
    }
    Ok(result)
}

fn compare(
    packet: &Value,
    reference: &str,
    candidate: &str,
    gamma: f64,
    family: usize,
) -> Result<Value> {
    ensure!(
        packet["schema_version"] == 1 && packet["kind"] == "paired_plan_outcomes",
        "unsupported paired packet"
    );
    ensure!(
        packet["accounting"]["numeraire"] == "real_usd"
            && packet["accounting"]["resource_definition"]
                == "discounted_consumption_gifts_plus_post_tax_estate_v1"
            && packet["accounting"]["scope"]
                == "conditional_native_discounted_consumption_services_plus_post_tax_estate"
            && packet["accounting"]["discount_rate"].as_f64() == Some(0.),
        "unsupported conditional accounting"
    );
    ensure!(reference != candidate, "distinct decisions required");
    let goals = packet["goals"].as_array().context("missing goals")?;
    let ids = goals
        .iter()
        .map(|g| {
            g["id"]
                .as_str()
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .context("invalid goal ID")
        })
        .collect::<Result<BTreeSet<_>>>()?;
    ensure!(
        !ids.is_empty() && ids.len() == goals.len(),
        "duplicate or missing goals"
    );
    let arms = packet["arms"].as_array().context("missing arms")?;
    ensure!(arms.len() == 2, "one paired comparison required");
    let find = |id: &str| {
        arms.iter()
            .find(|a| a["id"] == id)
            .context("missing comparison arm")
    };
    let a = find(reference)?;
    let b = find(candidate)?;
    for key in ["engine", "household", "worlds", "scoring", "accounting"] {
        let hash = a["provenance"][key]
            .as_str()
            .context("missing paired identity")?;
        ensure!(
            hash.len() == 64
                && hash.bytes().all(|c| c.is_ascii_hexdigit())
                && a["provenance"][key] == b["provenance"][key],
            "different paired identity: {key}"
        );
    }
    let a = observations(a, &ids)?;
    let b = observations(b, &ids)?;
    ensure!(a.keys().eq(b.keys()), "different paired worlds");
    let av: Vec<_> = a.values().cloned().collect();
    let bv: Vec<_> = b.values().cloned().collect();
    let comparison = scoring::trade_value::compare(&av, &bv, gamma, family)?;
    Ok(
        json!({"schema_version":1,"kind":"native_resource_pair_comparison",
        "reference":reference,"candidate":candidate,"gamma":gamma,
        "packet_content_sha256":packet["content_sha256"],"comparison":comparison,
        "execution_authority":false,"recommendation_eligible":false}),
    )
}

fn compare_goal(
    packet: &Value,
    reference: &str,
    candidate: &str,
    profile: &scoring::goal_utility::Profile,
    rra: f64,
    options: scoring::goal_utility::packet::Options,
) -> Result<Value> {
    ensure!(
        profile.rra == rra,
        "goal profile RRA differs from the bound continuation"
    );
    scoring::goal_utility::packet::compare(packet, reference, candidate, Some(profile), options)
}

pub fn run(args: Args) -> Result<()> {
    let bytes = std::fs::read(&args.input)?;
    let packet: Value = serde_json::from_slice(&bytes)?;
    ensure!(
        args.reference == "baseline",
        "the feasible baseline is required"
    );
    let request: crate::score::opening_trades::Request =
        serde_json::from_slice(&std::fs::read(&args.opening_trades)?)?;
    ensure!(
        request.candidates.iter().all(|c| c.cash_topup_usd == 0.),
        "hypothetical cash cannot enter executable trade comparison"
    );
    let market_inputs = args
        .market_inputs
        .as_deref()
        .map(crate::market_inputs::load)
        .transpose()?;
    let market = market_inputs
        .as_ref()
        .map(crate::market_inputs::Resolved::market_spec);
    let (matched_policy, gamma) = crate::score::conditional_policies::matched_continuation(
        &args.conditional_policies,
        &request,
        &args.reference,
        &args.candidate,
        market.as_ref(),
    )?;
    let matched_securities = crate::trade_recommend::same_security_book(&request, &args.candidate)?;
    let engine = crate::score_provenance::hash_file(&std::env::current_exe()?)?;
    ensure!(
        packet["arms"]
            .as_array()
            .context("missing arms")?
            .iter()
            .all(|a| a["provenance"]["engine"] == engine),
        "paired outcomes use a different engine"
    );
    let mut result = if let Some(path) = &args.goal_profile {
        let bytes = std::fs::read(path)?;
        let profile: scoring::goal_utility::Profile = serde_json::from_slice(&bytes)?;
        let mut result = compare_goal(
            &packet,
            &args.reference,
            &args.candidate,
            &profile,
            gamma,
            scoring::goal_utility::packet::Options {
                family_pairs: args.family_size,
                utility_error_bound: args.goal_utility_error_bound,
            },
        )?;
        use sha2::{Digest, Sha256};
        result["goal_profile_file_sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
        result
    } else {
        compare(
            &packet,
            &args.reference,
            &args.candidate,
            gamma,
            args.family_size,
        )?
    };
    result["input_file_sha256"] = json!(crate::score_provenance::hash_file(&args.input)?);
    result["request_file_sha256"] =
        json!(crate::score_provenance::hash_file(&args.opening_trades)?);
    result["policies_file_sha256"] = json!(crate::score_provenance::hash_file(
        &args.conditional_policies
    )?);
    result["claim_eligibility"] = json!({"same_opening_securities":matched_securities,
        "same_continuation":matched_policy,"matched_exposure_claim":matched_securities && matched_policy,
        "changed_exposure_calibration_required":!matched_securities || !matched_policy});
    if let Some(inputs) = market_inputs {
        result["market_inputs"] = inputs.receipt();
    }
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn packet() -> Value {
        let mut arms = vec![];
        for (id, cash) in [("baseline", 100_000.), ("candidate", 101_000.)] {
            arms.push(json!({"id":id,"provenance":{
                "engine":"a".repeat(64),"household":"b".repeat(64),"worlds":"c".repeat(64),
                "scoring":"d".repeat(64),"accounting":"e".repeat(64)},
                "outcomes":(991..995).map(|w| json!({"world_id":w,"lifespan_months":120,
                    "spending_pv_usd":cash,"estate_pv_usd":100_000.,"essential_shortfall_usd":0.,
                    "goal_scores":{"goal":1.},"goal_funded_usd":{"goal":1000.}})).collect::<Vec<_>>() }));
        }
        json!({"schema_version":1,"kind":"paired_plan_outcomes","goals":[{"id":"goal"}],"arms":arms,
            "accounting":{"numeraire":"real_usd","resource_definition":"discounted_consumption_gifts_plus_post_tax_estate_v1",
                "scope":"conditional_native_discounted_consumption_services_plus_post_tax_estate","discount_rate":0.}})
    }
    fn goal_case() -> (Value, scoring::goal_utility::Profile) {
        let mut p = packet();
        p["sample_status"] = json!("synthetic");
        p["goals"][0]["score_definition"] = json!("synthetic native coverage");
        p["goals"][0]["authored_context"] = json!({"priority":1});
        for arm in p["arms"].as_array_mut().unwrap() {
            arm["provenance"]["decision"] = json!("f".repeat(64));
            arm["provenance"]["source"] = json!("f".repeat(64));
            for row in arm["outcomes"].as_array_mut().unwrap() {
                row["details"] = json!({"essential_periods":(0..120).map(|month|
                    json!({"month":month,"need_usd":100.0,"shortfall_usd":0.0})).collect::<Vec<_>>()});
            }
        }
        let profile = serde_json::from_value(json!({
            "schema_version":1,"kind":"goal-attainment-crra-v1","id":"synthetic-trade-case","respondent":"synthetic",
            "review_status":"draft","review_source":"","rra":0.79,"rra_source":"synthetic continuation",
            "bindings":{"household":"b".repeat(64),"scoring":"d".repeat(64),"accounting":"e".repeat(64)},
            "essentials":{"mapping":"lifetime_need_coverage_v1","interpretation":"synthetic essential coverage","weight":1.0},
            "goals":[{"id":"goal","priority":1,"score_definition":"synthetic native coverage","interpretation":"synthetic incremental benefit","weight":1.0}]
        })).unwrap();
        (p, profile)
    }

    #[test]
    fn goal_profile_replaces_resource_value_without_an_estate_or_spending_bonus() {
        let (p, profile) = goal_case();
        let legacy = compare(&p, "baseline", "candidate", 0.79, 1).unwrap();
        assert_eq!(legacy["comparison"]["supported_improvement"], true);
        let options = scoring::goal_utility::packet::Options {
            family_pairs: 1,
            utility_error_bound: Some(0.0),
        };
        let goal = compare_goal(&p, "baseline", "candidate", &profile, 0.79, options).unwrap();
        assert_eq!(goal["kind"], "native_goal_utility_pair_comparison");
        assert_eq!(goal["comparison"]["mean_delta_utility"], 0.0);
        assert!(goal["comparison"].get("delta_ce_usd").is_none());
        assert_eq!(goal["recommendation_eligible"], false);
        let mut worse = p;
        worse["arms"][1]["outcomes"][0]["goal_scores"]["goal"] = json!(0.5);
        let goal = compare_goal(&worse, "baseline", "candidate", &profile, 0.79, options).unwrap();
        assert!(goal["comparison"]["mean_delta_utility"].as_f64().unwrap() < 0.0);
    }

    #[test]
    fn goal_profile_missing_inputs_never_fall_back_and_rra_must_match() {
        let (mut p, mut profile) = goal_case();
        let options = scoring::goal_utility::packet::Options {
            family_pairs: 1,
            utility_error_bound: None,
        };
        assert!(compare_goal(&p, "baseline", "candidate", &profile, 1.2, options).is_err());
        profile.goals[0].weight = None;
        p["arms"][0]["outcomes"][0]["details"]["essential_periods"] = Value::Null;
        let result = compare_goal(&p, "baseline", "candidate", &profile, 0.79, options).unwrap();
        assert_eq!(result["kind"], "native_goal_utility_pair_comparison");
        assert_eq!(result["status"], "insufficient_inputs");
        assert!(result["comparison"].is_null());
        assert!(result["preferred"].is_null());
    }

    #[test]
    fn goal_gate_and_funding_mapping_survive_native_trade_route() {
        use scoring::goal_utility::{admissibility, funding};
        let (mut packet, mut profile) = goal_case();
        profile.schema_version = 3;
        profile.essentials.weight = None;
        profile.admissibility = Some(admissibility::Policy {
            event: admissibility::EVENT.into(),
            max_failure_probability: 1e-5,
            sampling_alpha: 0.05,
            source: "synthetic native integration".into(),
        });
        profile.spending = vec!["goal".into()];
        profile.goals[0].score_definition = funding::MAPPING.into();
        for (i, arm) in packet["arms"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .enumerate()
        {
            for row in arm["outcomes"].as_array_mut().unwrap() {
                row["goal_funding_by_year"] = json!([{"goal":"goal","unit":"real_usd","overlapping_credit":false,
                    "years":[{"year":2026,"funded":if i==0 {50.} else {100.},"planned":100.}]}]);
            }
        }
        let options = scoring::goal_utility::packet::Options {
            family_pairs: 1,
            utility_error_bound: Some(0.0),
        };
        let result =
            compare_goal(&packet, "baseline", "candidate", &profile, 0.79, options).unwrap();
        assert!(result["comparison"]["mean_delta_utility"].as_f64().unwrap() > 0.0);
        assert_eq!(result["selection_reason"], "essentials_evidence_unresolved");
        assert_eq!(
            result["path_utilities"][0]["reference"]["attainment"]["goal"],
            0.5
        );
        assert!(result["normalized_weights"].get("__essentials__").is_none());
        assert!(result["conditional_preferred"].is_null());
    }

    #[test]
    fn reuses_native_resource_value_and_guardrails() {
        let mut p = packet();
        let out = compare(&p, "baseline", "candidate", 0.79, 2).unwrap();
        assert_eq!(out["comparison"]["supported_improvement"], true);
        assert!((out["comparison"]["delta_ce_usd"].as_f64().unwrap() - 1000.).abs() < 1e-6);
        assert_eq!(out["execution_authority"], false);
        p["arms"][1]["outcomes"][0]["goal_funded_usd"]["goal"] = json!(900.);
        assert_eq!(
            compare(&p, "baseline", "candidate", 0.79, 2).unwrap()["comparison"]["supported_improvement"],
            false
        );
    }
    #[test]
    fn rejects_unpaired_or_missing_native_outcomes() {
        let mut p = packet();
        p["arms"][1]["outcomes"][0]["world_id"] = json!(1000);
        assert!(compare(&p, "baseline", "candidate", 0.79, 1).is_err());
        let mut p = packet();
        p["arms"][1]["provenance"]["household"] = json!("f".repeat(64));
        assert!(compare(&p, "baseline", "candidate", 0.79, 1).is_err());
        let mut p = packet();
        p["arms"][1]["outcomes"][0]["goal_funded_usd"] = Value::Null;
        assert!(compare(&p, "baseline", "candidate", 0.79, 1).is_err());
    }

    #[test]
    fn hypothetical_cash_is_rejected_before_policy_loading() {
        let directory = tempfile::tempdir().unwrap();
        let input = directory.path().join("packet.json");
        let trades = directory.path().join("trades.json");
        std::fs::write(&input, serde_json::to_vec(&packet()).unwrap()).unwrap();
        std::fs::write(&trades, serde_json::to_vec(&json!({
            "schema_version":2,"account":"broker","as_of":"2026-01-01",
            "source_revision":"a".repeat(64),"cash_usd":0.,"cad_per_usd":1.5,"lots":[],
            "candidates":[{"id":"candidate","sales":[],"buys":[],"fees_usd":0.,"cash_topup_usd":100.}]
        })).unwrap()).unwrap();
        let error = run(Args {
            input,
            reference: "baseline".into(),
            candidate: "candidate".into(),
            opening_trades: trades,
            conditional_policies: directory.path().join("not-read.json"),
            market_inputs: None,
            family_size: 1,
            goal_profile: None,
            goal_utility_error_bound: None,
        })
        .unwrap_err();
        assert!(error.to_string().contains("hypothetical cash"));
    }
}
