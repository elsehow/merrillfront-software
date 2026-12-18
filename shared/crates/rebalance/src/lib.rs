mod costs;
mod order_terms;
mod review;
mod review_orders;
mod review_schedule;
pub mod rule;
pub mod verify;
use serde::Deserialize;
use serde_json::Value;

#[derive(Deserialize)]
#[serde(
    tag = "operation",
    content = "request",
    rename_all = "snake_case",
    deny_unknown_fields
)]
enum Request {
    Review(Box<review::Review>),
    ExportOrderTerms(Box<order_terms::ExportOrderTerms>),
    EstimateFees(Box<costs::Request>),
    Finalize(Box<verify::Request>),
    Propose(Box<rule::Request>),
}

pub fn run(bytes: &[u8]) -> Result<Value, String> {
    match serde_json::from_slice(bytes).map_err(|e| e.to_string())? {
        Request::Review(r) => r.run(),
        Request::ExportOrderTerms(r) => r.run(),
        Request::EstimateFees(r) => {
            serde_json::to_value(costs::estimate(*r)?).map_err(|e| e.to_string())
        }
        Request::Finalize(r) => {
            serde_json::to_value(verify::finalize(*r)?).map_err(|e| e.to_string())
        }
        Request::Propose(r) => serde_json::to_value(rule::propose(*r)?).map_err(|e| e.to_string()),
    }
}
