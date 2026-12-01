//! Admission of an observed quote refresh, not a new forecast construction.
//! The original household/policy reference remains immutable. This first native
//! route admits same-date marks only; advancing dates requires observed CPI and
//! a carried accounting/policy state, never an inferred ratio of portfolio values.
use super::{Completed, ScoreArgs, sha256_hex};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use strategy::conditional_plan::reference::{AccountedReference, Refresh};

pub(super) struct Restored {
    pub completed: Completed,
    pub coordinates: Refresh,
    pub declaration: Value,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Artifact {
    schema_version: u32,
    kind: String,
    receipt: Value,
    observations_json: String,
}

/// The only ignored financial values are each sourced lot's current mark.
/// Cash, basis, lot identity, FX, date, original plan bytes, tax facts, forecast
/// sources, policy, model and accounting must all remain identical.
fn unmarked(inputs: &Value) -> Result<Value> {
    ensure!(
        inputs["schema_version"] == 2,
        "reference lacks the quote-refresh input contract"
    );
    let mut result = inputs.clone();
    let household = result["adopted_household"]
        .as_object_mut()
        .context("reference household missing")?;
    ensure!(
        household
            .get("declared_inputs_sha256")
            .and_then(Value::as_str)
            .is_some_and(|s| s.len() == 64),
        "reference lacks declared household input identity"
    );
    ensure!(
        household.remove("inputs_sha256").is_some(),
        "reference lacks marked household identity"
    );
    let opening = result["marked_opening"]
        .as_object_mut()
        .context("quote refresh requires exact sourced opening holdings")?;
    ensure!(
        opening.remove("source_revision").is_some(),
        "reference lacks opening source identity"
    );
    for lot in opening
        .get_mut("lots")
        .and_then(Value::as_array_mut)
        .context("reference opening lots missing")?
    {
        ensure!(
            lot.as_object_mut()
                .context("invalid reference lot")?
                .remove("value_usd")
                .is_some(),
            "reference opening lot has no mark"
        );
    }
    Ok(result)
}

pub(super) fn load(args: &ScoreArgs, current: &Value) -> Result<Option<Restored>> {
    let Some(path) = &args.reference_refresh else {
        return Ok(None);
    };
    let path = path
        .canonicalize()
        .context("locating retained native reference")?;
    let bytes = std::fs::read(&path)?;
    let artifact_sha256 = sha256_hex(&bytes);
    ensure!(
        args.reference_refresh_sha256.as_deref() == Some(artifact_sha256.as_str()),
        "retained reference artifact hash differs from the declared refresh"
    );
    admit(
        serde_json::from_slice(&bytes)?,
        current,
        json!({"path":path,"sha256":artifact_sha256}),
    )
    .map(Some)
}

fn admit(artifact: Artifact, current: &Value, source: Value) -> Result<Restored> {
    let Artifact {
        schema_version,
        kind,
        receipt,
        observations_json,
    } = artifact;
    ensure!(
        schema_version == 1 && kind == "conditional_accounted_reference",
        "unsupported retained native reference artifact"
    );
    super::snapshot::validate_receipt(&receipt)?;
    let original = &receipt["inputs"];
    ensure!(
        receipt["input_sha256"] == sha256_hex(&serde_json::to_vec(original)?)
            && receipt["observation_sha256"] == sha256_hex(observations_json.as_bytes())
            && receipt["reference_worlds_generated"] == 1
            && receipt["scoring_futures_used"] == false,
        "retained native reference differs from its completed binding"
    );
    let reference: AccountedReference = serde_json::from_str(&observations_json)?;
    ensure!(
        receipt["input_sha256"].as_str() == Some(reference.binding())
            && receipt["months"] == reference.financial_wealth().len(),
        "retained native observations differ from their receipt"
    );
    ensure!(
        unmarked(original)? == unmarked(current)?,
        "quote refresh changed the date, holdings/basis, household, policy or model; native continuation admission is required"
    );
    let at: domain::time::Timestamp =
        serde_json::from_value(current["adopted_household"]["horizon_start"].clone())?;
    let month = cashflow::YearMonth::from_date(at.date());
    let coordinates = Refresh {
        original_month: month,
        current_month: month,
        current_usd_per_original_usd: 1.,
    };
    let declaration = json!({"schema_version":1,"kind":"same_date_quote_reference_refresh",
        "source":source,"original_input_sha256":receipt["input_sha256"],
        "observation_sha256":receipt["observation_sha256"],"coordinates":coordinates,
        "current_input_sha256":sha256_hex(&serde_json::to_vec(current)?),"current_inputs":current,
        "reference_worlds_constructed_this_evaluation":0,"scoring_futures_used":false});
    Ok(Restored {
        completed: (reference, receipt),
        coordinates,
        declaration,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inputs() -> Value {
        json!({"schema_version":2,"engine":"engine","policy":{"gamma":0.79},
            "adopted_household":{"inputs_sha256":"a".repeat(64),"declared_inputs_sha256":"b".repeat(64),
                "evaluation_date":"2026-10-05","horizon_start":"2026-10-01T00:00:00Z"},
            "marked_opening":{"as_of":"2026-10-05","cash_usd":2000.,"cad_per_usd":1.25,"source_revision":"c".repeat(64),
                "lots":[{"symbol":"VTI","quantity":10.,"acquired":"2020-01-02","basis_usd":700.,"basis_cad":875.,"value_usd":1000.}]}})
    }
    fn artifact(inputs: &Value) -> Artifact {
        let binding = sha256_hex(&serde_json::to_vec(inputs).unwrap());
        let observations_json = serde_json::to_string(&json!({"binding":binding,"months":[{"source":0,"data":{
            "wealth_starting":1000.,"financial_wealth_starting":1000.,
            "elasticity_of_flexible_goals_wrt_wealth":1.,"elasticity_of_legacy_goals_wrt_wealth":1.}}]})).unwrap();
        Artifact {
            schema_version: 1,
            kind: "conditional_accounted_reference".into(),
            receipt: json!({"input_sha256":binding,"inputs":inputs,"months":1,"reference_worlds_generated":1,
                "scoring_futures_used":false,"observation_sha256":sha256_hex(observations_json.as_bytes())}),
            observations_json,
        }
    }
    #[test]
    fn changing_only_marks_retains_the_original_forecast_and_declares_no_construction() {
        let original = inputs();
        let mut current = original.clone();
        current["adopted_household"]["inputs_sha256"] = json!("d".repeat(64));
        current["marked_opening"]["source_revision"] = json!("e".repeat(64));
        current["marked_opening"]["lots"][0]["value_usd"] = json!(400.);
        let mut saved = artifact(&original);
        let snapshot = super::super::snapshot::fixture();
        saved.receipt["opening_snapshot"] = snapshot.clone();
        let restored = admit(saved, &current, json!({})).unwrap();
        assert_eq!(restored.completed.0.financial_wealth(), vec![1000.]);
        assert_eq!(restored.completed.1["inputs"], original);
        assert_eq!(restored.completed.1["opening_snapshot"], snapshot);
        assert_eq!(restored.declaration["current_inputs"], current);
        assert_eq!(
            restored.declaration["reference_worlds_constructed_this_evaluation"],
            0
        );
    }
    #[test]
    fn changed_contracts_and_corrupt_observations_cannot_be_quote_refreshes() {
        let original = inputs();
        for (pointer, value) in [
            ("/engine", json!("new engine")),
            ("/policy/gamma", json!(0.8)),
            (
                "/adopted_household/declared_inputs_sha256",
                json!("f".repeat(64)),
            ),
            ("/adopted_household/evaluation_date", json!("2026-11-05")),
            ("/marked_opening/as_of", json!("2026-10-06")),
            ("/marked_opening/cash_usd", json!(2001.)),
            ("/marked_opening/cad_per_usd", json!(1.3)),
            ("/marked_opening/lots/0/basis_usd", json!(701.)),
            ("/marked_opening/lots/0/quantity", json!(11.)),
            ("/marked_opening/lots/0/basis_cad", json!(876.)),
            ("/marked_opening/lots/0/symbol", json!("VT")),
            ("/marked_opening/lots/0/acquired", json!("2020-01-03")),
        ] {
            let mut current = original.clone();
            *current.pointer_mut(pointer).unwrap() = value;
            assert!(
                admit(artifact(&original), &current, json!({})).is_err(),
                "{pointer}"
            );
        }
        let mut bad = artifact(&original);
        bad.observations_json.push(' ');
        assert!(admit(bad, &original, json!({})).is_err());
        let mut bad = artifact(&original);
        bad.receipt["inputs"]["engine"] = json!("changed");
        assert!(admit(bad, &original, json!({})).is_err());
        let mut bad = artifact(&original);
        bad.receipt["opening_snapshot"] = super::super::snapshot::fixture();
        bad.receipt["opening_snapshot"]["events_json"] = json!("[]");
        assert!(admit(bad, &original, json!({})).is_err());
        // Earlier receipts remain admissible through this same-date-only route.
        assert!(admit(artifact(&original), &original, json!({})).is_ok());
    }
}
