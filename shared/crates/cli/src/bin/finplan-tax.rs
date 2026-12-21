//! Local deterministic tax compiler/evaluator. No network, orders or filesystem writes.
//!
//! `canadian_opening_basis` pools imported positions' estimated CAD cost by
//! identical property and returns each position's cost under the low,
//! reference and high estimates.
//! `canadian_pools` names the pool of each symbol by the same rule.
//! `canadian_loss_bank` carries the Canadian net capital loss balance through
//! the given years, in whole cents, by the proved functions.
//! `year` gives the proved engine's assessment of a year's returns in both
//! countries: the request is a trial (`tax::engine::trial::Trial`).
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use serde_json::{Value, from_value, json, to_value};
use std::{
    io::{self, Read},
    str::FromStr,
};

#[path = "finplan_tax/opening_basis.rs"]
mod opening_basis;
#[path = "finplan_tax/opening_cost.rs"]
mod opening_cost;
#[path = "finplan_tax/year.rs"]
mod year;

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
        "canadian_loss_bank" => assessment(name, loss_bank(from_value(value)?)?),
        "canadian_opening_basis" => assessment(name, opening_basis::evaluate(from_value(value)?)?),
        "canadian_pools" => assessment(name, opening_basis::pools(from_value(value)?)?),
        "year" => assessment(name, year::evaluate(from_value(value)?)?),
        _ => anyhow::bail!("unsupported operation"),
    }
}

/// The opening balance and the net capital gain (loss negative) of each later
/// year, oldest first: decimal strings in Canadian dollars, whole cents.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LossBank {
    opening: String,
    years: Vec<String>,
}

#[derive(Serialize)]
struct LossBankResult {
    balance: Decimal,
}

fn loss_bank(request: LossBank) -> anyhow::Result<LossBankResult> {
    let amount = |text: &str| {
        Decimal::from_str(text).map_err(|e| anyhow::anyhow!("invalid amount {text:?}: {e}"))
    };
    let years = request
        .years
        .iter()
        .map(|year| amount(year))
        .collect::<anyhow::Result<Vec<_>>>()?;
    let balance = tax::ca::loss_bank::carried_out(amount(&request.opening)?, &years)
        .map_err(anyhow::Error::msg)?;
    Ok(LossBankResult { balance })
}
