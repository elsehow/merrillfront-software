//! Deserialization of the `finplan score` trial-JSON wire format for tests and
//! benches that replay a golden trial file (e.g.
//! `crates/cli/tests/score_goldens/*.trial.json`) outside the `finplan` bin —
//! the bin's own `TrialJson` lives in a binary target and cannot be imported.

/// One `finplan score` trial, as carried in the golden `*.trial.json` files.
/// Mirrors the bin's wire shape; consumers typically read only `params`
/// (deserializing it into a concrete `*Params` type).
#[derive(serde::Deserialize)]
pub struct TrialJson {
    pub strategy: String,
    pub params: serde_json::Value,
    pub seeds: Vec<u64>,
    pub tail_alpha: f64,
}
