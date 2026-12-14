//! Compare a candidate basket with the baseline on a paired packet of path
//! outcomes: per-path differences of essential shortfall, flexible spending
//! paid against its budget, and wealth at the end, and their spread.
//! This is a comparator, never a model-eligibility or publication authority.
use anyhow::{Context, Result, ensure};
use scoring::trade_value::{Details, Observation};
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::PathBuf};

/// The packet's outcome definition: the per-path record `finplan score`
/// reports with `--emit_path_outcomes`.
pub(crate) const OUTCOMES: &str = "native_path_outcomes_v1";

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
}

fn number(v: &Value, key: &str) -> Result<f64> {
    let x = v[key].as_f64().with_context(|| format!("missing {key}"))?;
    ensure!(x.is_finite(), "invalid {key}");
    Ok(x)
}

fn observations(arm: &Value) -> Result<BTreeMap<u64, Observation>> {
    let mut result = BTreeMap::new();
    for row in arm["outcomes"].as_array().context("missing outcomes")? {
        let world = row["world_id"].as_u64().context("invalid world")?;
        let observation = Observation {
            lifespan_months: row["lifespan_months"]
                .as_u64()
                .and_then(|x| u32::try_from(x).ok())
                .context("invalid lifespan")?,
            essential_shortfall_usd: number(row, "essential_shortfall_usd")?,
            flexible_planned_usd: number(row, "flexible_planned_usd")?,
            flexible_paid_usd: number(row, "flexible_paid_usd")?,
            terminal_wealth_usd: number(row, "terminal_wealth_usd")?,
            opening_budget: None,
            // Detailed records are reconciled by the native packet producer.
            // This comparator consumes the per-path totals only.
            details: Details::default(),
            housing_periods: None,
        };
        ensure!(
            result.insert(world, observation).is_none(),
            "duplicate world"
        );
    }
    Ok(result)
}

fn compare(packet: &Value, reference: &str, candidate: &str) -> Result<Value> {
    ensure!(
        packet["schema_version"] == 2 && packet["kind"] == "paired_plan_outcomes",
        "unsupported paired packet"
    );
    ensure!(
        packet["accounting"]["numeraire"] == "real_usd"
            && packet["accounting"]["outcomes"] == OUTCOMES
            && packet["accounting"]["scope"] == crate::score::resource_policy::CONDITIONAL_SCOPE,
        "unsupported conditional accounting"
    );
    ensure!(reference != candidate, "distinct decisions required");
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
    let a = observations(a)?;
    let b = observations(b)?;
    ensure!(a.keys().eq(b.keys()), "different paired worlds");
    let av: Vec<_> = a.values().cloned().collect();
    let bv: Vec<_> = b.values().cloned().collect();
    let comparison = scoring::trade_value::compare(&av, &bv)?;
    Ok(
        json!({"schema_version":2,"kind":"native_path_pair_comparison",
        "reference":reference,"candidate":candidate,
        "packet_content_sha256":packet["content_sha256"],
        "world_ids":a.keys().collect::<Vec<_>>(),"comparison":comparison,
        "execution_authority":false,"recommendation_eligible":false}),
    )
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
    let matched_policy = crate::score::conditional_policies::matched_continuation(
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
    let mut result = compare(&packet, &args.reference, &args.candidate)?;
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
        for (id, wealth) in [("baseline", 100_000.), ("candidate", 101_000.)] {
            arms.push(json!({"id":id,"provenance":{
                "engine":"a".repeat(64),"household":"b".repeat(64),"worlds":"c".repeat(64),
                "scoring":"d".repeat(64),"accounting":"e".repeat(64)},
                "outcomes":(991..995).map(|w| json!({"world_id":w,"lifespan_months":120,
                    "essential_shortfall_usd":0.,"flexible_planned_usd":1000.,"flexible_paid_usd":1000.,
                    "terminal_wealth_usd":wealth})).collect::<Vec<_>>() }));
        }
        json!({"schema_version":2,"kind":"paired_plan_outcomes","arms":arms,
            "accounting":{"numeraire":"real_usd","outcomes":OUTCOMES,
                "scope":crate::score::resource_policy::CONDITIONAL_SCOPE}})
    }
    #[test]
    fn compares_paths_by_essentials_flexible_spending_and_end_wealth() {
        let mut p = packet();
        let out = compare(&p, "baseline", "candidate").unwrap();
        assert_eq!(out["comparison"]["supported_improvement"], true);
        assert_eq!(out["comparison"]["verdict"], "supported_improvement");
        assert_eq!(out["comparison"]["terminal_wealth_usd"]["median"], 1000.);
        assert_eq!(out["world_ids"], json!([991, 992, 993, 994]));
        assert_eq!(out["execution_authority"], false);
        p["arms"][1]["outcomes"][0]["essential_shortfall_usd"] = json!(100.);
        let out = compare(&p, "baseline", "candidate").unwrap();
        assert_eq!(out["comparison"]["verdict"], "unclear");
        assert_eq!(
            out["comparison"]["differences"][0]["essential_shortfall_usd"],
            100.
        );
    }
    #[test]
    fn rejects_unpaired_or_missing_native_outcomes() {
        let mut p = packet();
        p["arms"][1]["outcomes"][0]["world_id"] = json!(1000);
        assert!(compare(&p, "baseline", "candidate").is_err());
        let mut p = packet();
        p["arms"][1]["provenance"]["household"] = json!("f".repeat(64));
        assert!(compare(&p, "baseline", "candidate").is_err());
        let mut p = packet();
        p["arms"][1]["outcomes"][0]["terminal_wealth_usd"] = Value::Null;
        assert!(compare(&p, "baseline", "candidate").is_err());
        let mut p = packet();
        p["schema_version"] = json!(1);
        assert!(compare(&p, "baseline", "candidate").is_err());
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
        })
        .unwrap_err();
        assert!(error.to_string().contains("hypothetical cash"));
    }
}
