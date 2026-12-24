//! The asset class the program gives each named security.

use domain::{asset_class::AssetClass, symbol::Symbol};
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Securities {
    symbols: Vec<String>,
}

pub fn classify(request: Securities) -> Result<Value, String> {
    if request.symbols.is_empty() {
        return Err("name at least one symbol".into());
    }
    let classes: BTreeMap<_, _> = (request.symbols.into_iter())
        .map(|symbol| {
            let class = AssetClass::classify_symbol(&Symbol::new(&symbol));
            (symbol, class)
        })
        .collect();
    serde_json::to_value(classes).map_err(|e| e.to_string())
}
