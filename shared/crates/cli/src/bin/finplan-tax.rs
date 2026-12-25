//! The proved engine's assessment of a year's returns in both countries. The
//! request is a trial (`tax::engine::trial::Trial`).
use serde_json::{Value, from_value, json, to_value};
use std::io::{self, Read};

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

fn evaluate(mut value: Value) -> anyhow::Result<Value> {
    let object = value
        .as_object_mut()
        .ok_or_else(|| anyhow::anyhow!("request must be an object"))?;
    let operation = object.remove("operation");
    anyhow::ensure!(
        operation.as_ref().and_then(Value::as_str) == Some("year"),
        "unsupported operation"
    );
    Ok(json!({
        "schema_version": 1,
        "engine": "merrillfront-tax",
        "scope": "year",
        "result": to_value(year::evaluate(from_value(value)?)?)?,
    }))
}
