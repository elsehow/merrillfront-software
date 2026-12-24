mod cash_rows;
mod composition_ops;
mod costs;
mod gate;
pub mod policy;
pub mod proposal;
mod review;
mod review_orders;
pub mod rule;
#[cfg(test)]
mod tests;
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
    /// The company-drift projection of marked holdings against a target fund.
    CompositionProject(Box<tax_optimize::composition::ProjectionRequest>),
    /// The company constraints the lot optimizer is given.
    CompositionOptimizer(Box<tax_optimize::composition_optimizer::OptimizerRequest>),
    /// Emitted trades reprojected against the frozen company targets.
    CompositionReview(Box<tax_optimize::composition_optimizer::ReviewRequest>),
    /// Structured findings; they never waive an admission or execution gate.
    RebalanceWarnings(Box<tax_optimize::rebalance_warnings::WarningRequest>),
    /// Canonical asset classes of securities, including proposed purchases.
    ClassifySecurities(composition_ops::Securities),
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
        Request::CompositionProject(r) => composition_ops::project_op(&r),
        Request::CompositionOptimizer(r) => composition_ops::optimizer(&r),
        Request::CompositionReview(r) => composition_ops::review(&r),
        Request::RebalanceWarnings(r) => composition_ops::warnings(*r),
        Request::ClassifySecurities(r) => composition_ops::classify(r),
    }
}
