//! Local deterministic tax compiler/evaluator. No network, orders or filesystem writes.
//!
//! `canadian_opening_basis` pools imported positions' estimated CAD cost by
//! identical property and returns each position's cost under the low,
//! reference and high estimates.
//! `canadian_pools` names the pool of each symbol by the same rule.
//! `canadian_loss_bank` carries the Canadian net capital loss balance through
//! the dated years after the assessed year and before the plan year, in whole
//! cents, by the proved functions; it refuses a balance with no assessed year.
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

/// The opening balance, the plan year, the year the balance was assessed
/// through (if any) and each earlier year's net capital gain (loss negative):
/// decimal strings in Canadian dollars, whole cents. The program decides which
/// years are replayed: those after the assessed year and before the plan year.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LossBank {
    opening: String,
    year: i32,
    #[serde(default)]
    assessed_through: Option<i32>,
    #[serde(default)]
    dated: Vec<DatedNet>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DatedNet {
    year: i32,
    net: String,
}

#[derive(Serialize)]
struct LossBankResult {
    balance: Decimal,
}

fn loss_bank(request: LossBank) -> anyhow::Result<LossBankResult> {
    let amount = |text: &str| {
        Decimal::from_str(text).map_err(|e| anyhow::anyhow!("invalid amount {text:?}: {e}"))
    };
    let opening = amount(&request.opening)?;
    anyhow::ensure!(
        request.assessed_through.is_some() || opening <= Decimal::ZERO,
        "Canadian loss-bank assessment year is missing"
    );
    let through = request.assessed_through.unwrap_or(0);
    let mut dated = request
        .dated
        .iter()
        .filter(|d| through < d.year && d.year < request.year)
        .map(|d| Ok((d.year, amount(&d.net)?)))
        .collect::<anyhow::Result<Vec<_>>>()?;
    dated.sort_by_key(|(year, _)| *year);
    anyhow::ensure!(
        dated.windows(2).all(|w| w[0].0 != w[1].0),
        "a year's net capital gain is given twice"
    );
    if dated.is_empty() {
        return Ok(LossBankResult { balance: opening });
    }
    let years = dated.into_iter().map(|(_, net)| net).collect::<Vec<_>>();
    let balance = tax::ca::loss_bank::carried_out(opening, &years).map_err(anyhow::Error::msg)?;
    Ok(LossBankResult { balance })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bank(request: Value) -> anyhow::Result<String> {
        Ok(loss_bank(from_value(request)?)?.balance.to_string())
    }

    fn d(year: i32, net: &str) -> Value {
        json!({"year": year, "net": net})
    }

    #[test]
    fn an_assessed_year_is_not_debited_again() {
        let dated = json!([d(2024, "6000"), d(2025, "10000")]);
        let request = json!({"opening": "100000", "year": 2026, "assessed_through": 2024,
                             "dated": dated});
        assert_eq!(bank(request).unwrap(), "95000.00");
    }

    #[test]
    fn later_years_replay_in_order_whatever_the_order_given() {
        // An earlier gain does not erase a later loss carryforward.
        let ordered = json!({"opening": "1000", "year": 2026, "assessed_through": 2023,
                             "dated": [d(2024, "100000"), d(2025, "-20000")]});
        let shuffled = json!({"opening": "1000", "year": 2026, "assessed_through": 2023,
                              "dated": [d(2025, "-20000"), d(2024, "100000")]});
        assert_eq!(bank(ordered).unwrap(), "10000.00");
        assert_eq!(bank(shuffled).unwrap(), "10000.00");
    }

    #[test]
    fn the_plan_year_and_later_are_not_replayed() {
        let request = json!({"opening": "1000", "year": 2026, "assessed_through": 2024,
                             "dated": [d(2026, "100000"), d(2027, "100000")]});
        assert_eq!(bank(request).unwrap(), "1000");
    }

    #[test]
    fn nothing_to_replay_returns_the_opening_balance_as_given() {
        let request = json!({"opening": "100.005", "year": 2026, "assessed_through": 2025});
        assert_eq!(bank(request).unwrap(), "100.005");
    }

    #[test]
    fn a_balance_without_its_assessment_year_is_refused() {
        let request = json!({"opening": "100000", "year": 2026,
                             "dated": [d(2025, "10000")]});
        let error = bank(request).unwrap_err().to_string();
        assert_eq!(error, "Canadian loss-bank assessment year is missing");
        // With no balance, every earlier year is replayed.
        let request = json!({"opening": "0", "year": 2026, "dated": [d(2025, "-1000")]});
        assert_eq!(bank(request).unwrap(), "500.00");
    }

    #[test]
    fn a_year_given_twice_is_refused() {
        let request = json!({"opening": "0", "year": 2026, "assessed_through": 2022,
                             "dated": [d(2024, "1"), d(2024, "2")]});
        assert!(bank(request).is_err());
    }
}
