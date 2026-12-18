//! Local deterministic tax compiler/evaluator. No network, orders or filesystem writes.
//!
//! `{"operation": "year", ...}` is a dry run of a year by the proved tax
//! engine (`tax::engine::trial`): every tax figure a planner reports or acts
//! on. `expatriation_year` allocates an explicit brokerage-book exclusion
//! assumption, then assesses the resulting year by that same engine.
//! Canadian operations accept explicit estate, self-employment, foreign
//! interest or death-year evidence in nominal CAD cents.
//! `native_year` accepts dated nominal observations and values separate
//! USD and CAD tax bills at a declared settlement quote.
//! `us_elected_year` accepts itemization and foreign-earned income
//! election evidence in nominal US cents.
//! `us_regular_credit_limit` checks the regular-tax limit on vetted groups.
//! `canadian_opening_basis` pools imported positions' estimated CAD cost by
//! identical property and returns each position's cost under the low,
//! reference and high estimates.
//! `canadian_pools` names the pool of each symbol by the same rule.
//! `evaluate_bridge` evaluates the shared arithmetic bridge and can return
//! right slopes for optimizer inputs. Other operations compile the bridge's
//! piecewise-linear graph for optimizer use.
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use serde_json::{Value, from_value, json, to_value};
use std::{
    collections::BTreeMap,
    io::{self, Read},
};
use tax::ca::annual_evidence as canada;
use tax::engine::trial;

#[path = "finplan_tax/native_year.rs"]
mod native_year;
#[path = "finplan_tax/opening_basis.rs"]
mod opening_basis;

fn main() -> anyhow::Result<()> {
    let mut text = String::new();
    io::stdin().take(2_000_001).read_to_string(&mut text)?;
    anyhow::ensure!(text.len() <= 2_000_000, "tax request exceeds size limit");
    let output = evaluate(serde_json::from_str(&text)?)?;
    println!("{}", serde_json::to_string(&output)?);
    Ok(())
}

fn assessment(scope: &str, result: impl serde::Serialize) -> anyhow::Result<Value> {
    Ok(json!({
        "schema_version": 1,
        "engine": "merrillfront-tax",
        "scope": scope,
        "result": to_value(result)?,
    }))
}

fn evaluate(mut value: Value) -> anyhow::Result<Value> {
    let object = value
        .as_object_mut()
        .ok_or_else(|| anyhow::anyhow!("request must be an object"))?;
    let operation = object.remove("operation");
    let name = operation
        .as_ref()
        .and_then(Value::as_str)
        .unwrap_or_default();
    match name {
        "year" => {
            if let Some(evidence) = object.remove("evidence") {
                assessment(
                    "household_year_with_evidence",
                    trial::trial_with_evidence(&from_value(value)?, &from_value(evidence)?)?,
                )
            } else {
                assessment("proved_engine_year", trial::trial(&from_value(value)?)?)
            }
        }
        "expatriation_year" => {
            let (result, allocation) = trial::expatriation_trial(&from_value(value)?)?;
            let mut output = assessment("proved_engine_year", result)?;
            output["expatriation"] = to_value(allocation)?;
            Ok(output)
        }
        "evaluate_bridge" => assessment(name, evaluate_bridge(from_value(value)?)?),
        "native_year" => assessment(name, native_year::evaluate(value)?),
        "canadian_opening_basis" => assessment(name, opening_basis::evaluate(from_value(value)?)?),
        "canadian_pools" => assessment(name, opening_basis::pools(from_value(value)?)?),
        "canada_estate_year" => assessment(name, canada::assess_estate(&from_value(value)?)?),
        "canada_self_employed_year" => {
            assessment(name, canada::assess_self_employed(&from_value(value)?)?)
        }
        "canada_foreign_interest_year" => {
            assessment(name, canada::assess_foreign_interest(&from_value(value)?)?)
        }
        "canada_death_year" => assessment(name, canada::assess_death_year(&from_value(value)?)?),
        "us_regular_credit_limit" => assessment(
            name,
            tax::us::classified_credit::assess(&from_value(value)?)?,
        ),
        "us_elected_year" => assessment(
            "us_elected_year_before_foreign_credits",
            tax::us::annual_elections::assess(&from_value(value)?)?,
        ),
        _ => {
            // The optimizer's compiler owns its operation tag and input schema.
            if let Some(tag) = operation {
                object.insert("operation".into(), tag);
            }
            let inputs = object.remove("inputs");
            compile(value, inputs)
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BridgeEvaluation {
    graph: tax::bridge::Request,
    inputs: BTreeMap<String, Decimal>,
    #[serde(default)]
    right_slopes: BTreeMap<String, String>,
}

#[derive(Serialize)]
struct BridgeResult {
    values: BTreeMap<String, Decimal>,
    right_slopes: BTreeMap<String, Decimal>,
}

fn evaluate_bridge(request: BridgeEvaluation) -> anyhow::Result<BridgeResult> {
    anyhow::ensure!(
        request.right_slopes.len() <= 16,
        "too many requested slopes"
    );
    let program = tax::bridge::compile(request.graph)
        .map_err(anyhow::Error::msg)?
        .program;
    let values = program
        .evaluate(&request.inputs)
        .map_err(anyhow::Error::msg)?;
    let right_slopes = request
        .right_slopes
        .into_iter()
        .map(|(variable, output)| {
            let slope = program
                .right_slope(&request.inputs, &variable, &output)
                .map_err(anyhow::Error::msg)?;
            Ok((variable, slope))
        })
        .collect::<anyhow::Result<_>>()?;
    Ok(BridgeResult {
        values,
        right_slopes,
    })
}

fn compile(value: Value, inputs: Option<Value>) -> anyhow::Result<Value> {
    let response = tax::bridge::compile(from_value(value)?).map_err(anyhow::Error::msg)?;
    let mut output = to_value(&response)?;
    if let Some(inputs) = inputs {
        let inputs = from_value(inputs)?;
        let result = response
            .program
            .evaluate(&inputs)
            .map_err(anyhow::Error::msg)?;
        output["result"] = to_value(result)?;
    }
    Ok(output)
}
