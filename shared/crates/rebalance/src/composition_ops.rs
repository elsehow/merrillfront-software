//! The composition operations of the rebalancer: the company-drift views that
//! feed its company-limit input, each a thin call into `tax_optimize`.

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use tax_optimize::composition::{ProjectionRequest, project};
use tax_optimize::composition_optimizer::{
    OptimizerRequest, ReviewRequest, prepare, review as review_trades,
};
use tax_optimize::rebalance_warnings::{WarningRequest, assess};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Securities {
    symbols: Vec<String>,
}

fn reply<T: Serialize, E: ToString>(result: Result<T, E>) -> Result<Value, String> {
    let value = result.map_err(|e| e.to_string())?;
    serde_json::to_value(value).map_err(|e| e.to_string())
}

pub fn project_op(request: &ProjectionRequest) -> Result<Value, String> {
    reply(project(request))
}

pub fn optimizer(request: &OptimizerRequest) -> Result<Value, String> {
    reply(prepare(request))
}

pub fn review(request: &ReviewRequest) -> Result<Value, String> {
    reply(review_trades(request))
}

pub fn warnings(request: WarningRequest) -> Result<Value, String> {
    reply(assess(request))
}

pub fn classify(request: Securities) -> Result<Value, String> {
    if request.symbols.is_empty() {
        return Err("name at least one symbol".into());
    }
    let classes: BTreeMap<_, _> = request
        .symbols
        .into_iter()
        .map(|s| {
            let class =
                domain::asset_class::AssetClass::classify_symbol(&domain::symbol::Symbol::new(&s));
            (s, class)
        })
        .collect();
    reply(Ok::<_, String>(classes))
}
