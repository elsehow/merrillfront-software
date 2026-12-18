mod company;
mod costs;
mod fit;
pub mod menu;
mod model;
mod review;
mod review_orders;
mod review_schedule;
pub mod rule;
mod search;
mod tax_graph;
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
    Search(Box<search::Search>),
    Fit(Box<fit::Fit>),
    ExportOrderTerms(Box<fit::ExportOrderTerms>),
    EstimateFees(Box<costs::Request>),
    FundContinuous(Box<verify::continuous::fund::Request>),
    ProposeContinuous(Box<verify::continuous::proposal::Request>),
    MarkContinuous(Box<verify::continuous::MarkRequest>),
    ValidateContinuous(Box<verify::continuous::Request>),
    Finalize(Box<verify::Request>),
    Verify(Box<verify::Request>),
    SaleMenu(Box<menu::SaleMenu>),
    OverweightLots(Box<menu::OverweightLots>),
    SaleTrims(Box<menu::SaleTrims>),
    Propose(Box<rule::Request>),
}

pub fn run(bytes: &[u8]) -> Result<Value, String> {
    match serde_json::from_slice(bytes).map_err(|e| e.to_string())? {
        Request::Review(r) => r.run(),
        Request::Search(s) => s.run(),
        Request::Fit(f) => f.run(),
        Request::ExportOrderTerms(r) => r.run(),
        Request::EstimateFees(r) => {
            serde_json::to_value(costs::estimate(*r)?).map_err(|e| e.to_string())
        }
        Request::FundContinuous(r) => {
            serde_json::to_value(verify::continuous::fund::fund(*r)?).map_err(|e| e.to_string())
        }
        Request::ProposeContinuous(r) => {
            serde_json::to_value(verify::continuous::proposal::propose(*r)?)
                .map_err(|e| e.to_string())
        }
        Request::MarkContinuous(r) => {
            serde_json::to_value(verify::continuous::mark(*r)?).map_err(|e| e.to_string())
        }
        Request::ValidateContinuous(r) => {
            serde_json::to_value(verify::continuous::validate(*r)).map_err(|e| e.to_string())
        }
        Request::Finalize(r) => {
            serde_json::to_value(verify::finalize(*r)?).map_err(|e| e.to_string())
        }
        Request::Verify(r) => serde_json::to_value(verify::verify(*r)?).map_err(|e| e.to_string()),
        Request::SaleMenu(r) => {
            serde_json::to_value(menu::sale_menu(*r)?).map_err(|e| e.to_string())
        }
        Request::OverweightLots(r) => {
            serde_json::to_value(menu::overweight_lots(*r)).map_err(|e| e.to_string())
        }
        Request::SaleTrims(r) => {
            serde_json::to_value(menu::sale_trims(*r)?).map_err(|e| e.to_string())
        }
        Request::Propose(r) => serde_json::to_value(rule::propose(*r)?).map_err(|e| e.to_string()),
    }
}
