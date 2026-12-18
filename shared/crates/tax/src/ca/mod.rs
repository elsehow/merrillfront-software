//! Canada federal + BC provincial tax computation: ITA bracket dispatch,
//! Basic Personal Amount non-refundable credit, dividend tax credit,
//! capital-gain 50% inclusion, T1 line items.
//!
//! Additional sub-modules (`bc`, `acb`, `cap_gains`) land in subsequent
//! sub-epic C tasks (merrillfront-9zk.22 onward).

pub mod acb;
pub mod annual_evidence;
pub mod bc;
pub mod cap_gains;
pub mod charitable;
pub mod cpp_ei;
pub mod currency;
pub mod dividends;
pub mod federal;
pub mod identical_property;
pub mod loss_carryforward;
pub mod payroll;
pub mod superficial_loss;

pub use loss_carryforward::CaLossCarryforward;

use std::sync::LazyLock;
use thiserror::Error;

#[derive(Debug, Error, PartialEq, Eq)]
pub enum CaTaxError {
    #[error("CA bracket data missing for tax year {0}")]
    NoBracketData(i32),
    #[error("malformed CA bracket YAML: {0}")]
    Malformed(String),
}

/// Parsed `data/tax/ca/brackets_2026.yaml`, embedded at compile time via
/// `include_str!` and parsed exactly once on first access.
///
/// Keeps `crates/tax` pure (no runtime filesystem reads) and deployable
/// outside its build tree (merrillfront-9zk.72). Shared by `federal`
/// (ordinary brackets + lowest marginal rate), `cap_gains` (inclusion rate),
/// and `dividends` (gross-up + DTC rates), which all source the same file.
///
/// Panics on first access if the vendored YAML is malformed — fix
/// `data/tax/ca/brackets_2026.yaml` (see its PROVENANCE).
pub(crate) fn brackets_doc_2026() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/ca/brackets_2026.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/ca/brackets_2026.yaml is malformed")
    });
    &DOC
}
