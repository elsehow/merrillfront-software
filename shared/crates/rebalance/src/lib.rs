mod company;
mod fit;
mod model;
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
    Search(Box<search::Search>),
    Fit(Box<fit::Fit>),
    Finalize(Box<verify::Request>),
    Verify(Box<verify::Request>),
}

pub fn run(bytes: &[u8]) -> Result<Value, String> {
    match serde_json::from_slice(bytes).map_err(|e| e.to_string())? {
        Request::Search(s) => s.run(),
        Request::Fit(f) => f.run(),
        Request::Finalize(r) => {
            serde_json::to_value(verify::finalize(*r)?).map_err(|e| e.to_string())
        }
        Request::Verify(r) => serde_json::to_value(verify::verify(*r)?).map_err(|e| e.to_string()),
    }
}
