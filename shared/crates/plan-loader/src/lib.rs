//! `plan-loader` — parse a household YAML plan-spec into an
//! `EventLog::in_memory()` + identifiers.
//!
//! Phase 4 + Phase 5 share this loader; the Phase 5 CLI uses it as
//! the primary input mechanism. Format is the v0.10.1 alpha
//! `config/household.yaml` structure minus the v0.10.1-specific
//! `policy:` block (which is captured-and-discarded).

use std::fs;
use std::path::Path;
use thiserror::Error;

mod broker_evidence;
pub mod children;
pub mod compile;
pub mod housing_assumptions;
mod opening_basis;
pub mod retired_fields;
pub mod retirement;
pub mod schema;

pub use children::{ChildDependentTemplate, ChildrenError};
pub use compile::{
    AccountAllocation, BuyRungDisplay, ChildPlanData, CompileError, CompiledPlan,
    account_allocation, buy_rung_display_catalogue,
};
pub use housing_assumptions::HousingAssumptions;

#[derive(Debug, Error)]
pub enum LoaderError {
    #[error("retirement facts: {0}")]
    Retirement(#[from] retirement::RetirementFactsError),
    #[error("io: {0}")]
    Io(#[from] std::io::Error),
    #[error("yaml parse: {0}")]
    Yaml(#[from] serde_yaml::Error),
    #[error("compile: {0}")]
    Compile(#[from] CompileError),
    #[error("children: {0}")]
    Children(#[from] ChildrenError),
}

pub fn load_plan(path: impl AsRef<Path>) -> Result<CompiledPlan, LoaderError> {
    let path = path.as_ref();
    load_plan_from(path, path.parent())
}

/// Like [`load_plan`] but resolves relative file references (`lots_file:` and the
/// parametric children `template:`) against `base_dir` instead of the YAML file's
/// own parent directory.
///
/// A plan instance written into a scratch directory still references the SOURCE
/// plan's `lots/` CSVs and child templates by their original *relative* paths.
/// The scorer loads such an instance with `base_dir` set to the source plan's
/// directory, so the refs resolve — and stay portable across machines (no
/// absolute paths baked in). `base_dir = path.parent()` reproduces
/// [`load_plan`] exactly.
pub fn load_plan_from(
    path: impl AsRef<Path>,
    base_dir: Option<&Path>,
) -> Result<CompiledPlan, LoaderError> {
    let path = path.as_ref();
    // `load_plan_schema_from` parses AND materializes any parametric `children:`
    // block (draft ADR 0100), so the authored plan the validator/compiler see
    // already carries the synthesized child members / expense lines / goal bindings.
    let plan = load_plan_schema_from(path, base_dir)?;
    compile::validate_flex_coverage(&plan)?;
    Ok(compile::compile_with_base(plan, base_dir)?)
}

/// Parse plan YAML into the raw `schema::Plan` (no `EventLog` compilation),
/// resolving the parametric children `template:` against `base_dir` (see
/// [`load_plan_from`]).
pub fn load_plan_schema_from(
    path: impl AsRef<Path>,
    base_dir: Option<&Path>,
) -> Result<schema::Plan, LoaderError> {
    let path = path.as_ref();
    let contents = fs::read_to_string(path)?;
    let mut plan: schema::Plan = serde_yaml::from_str(&contents)?;
    retired_fields::warn(path, &contents);
    retirement::validate(&plan)?;
    // Materialize the parametric `children:` block (draft ADR 0100) here, the
    // single chokepoint every load path funnels through (`load_plan`). A
    // plan with no `children:` block is untouched (no template I/O).
    children::materialize_children(&mut plan, base_dir)?;
    opening_basis::materialize(&mut plan, base_dir)?;
    Ok(plan)
}
