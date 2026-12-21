mod cash_rows;
mod costs;
mod gate;
pub mod opening_cost;
mod order_terms;
pub mod policy;
pub mod proposal;
mod review;
mod review_orders;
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
    Propose(Box<proposal::Request>),
    /// Validate a rebalancing rule section: reply with it and its digest.
    RebalancingRule(Box<policy::RebalancingRule>),
}

pub fn run(bytes: &[u8]) -> Result<Value, String> {
    match serde_json::from_slice(bytes).map_err(|e| e.to_string())? {
        Request::Review(r) => r.run(),
        Request::Propose(r) => {
            serde_json::to_value(proposal::propose(*r)?).map_err(|e| e.to_string())
        }
        Request::RebalancingRule(r) => {
            serde_json::to_value(policy::check(*r)?).map_err(|e| e.to_string())
        }
    }
}
