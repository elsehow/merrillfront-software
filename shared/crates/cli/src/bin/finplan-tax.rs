//! Local deterministic tax compiler/evaluator. No network, orders or filesystem writes.
use std::io::{self, Read};
fn main() -> anyhow::Result<()> {
    let mut text = String::new();
    io::stdin().take(2_000_001).read_to_string(&mut text)?;
    anyhow::ensure!(text.len() <= 2_000_000, "tax request exceeds size limit");
    let mut value: serde_json::Value = serde_json::from_str(&text)?;
    let inputs = value
        .as_object_mut()
        .ok_or_else(|| anyhow::anyhow!("request must be an object"))?
        .remove("inputs");
    let response =
        tax::bridge::compile(serde_json::from_value(value)?).map_err(anyhow::Error::msg)?;
    let mut output = serde_json::to_value(&response)?;
    if let Some(inputs) = inputs {
        let inputs = serde_json::from_value(inputs)?;
        let result = response
            .program
            .evaluate(&inputs)
            .map_err(anyhow::Error::msg)?;
        output["result"] = serde_json::to_value(result)?;
    }
    println!("{}", serde_json::to_string(&output)?);
    Ok(())
}
