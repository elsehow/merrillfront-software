//! Canada federal + BC provincial tax computation: ITA bracket dispatch,
//! Basic Personal Amount non-refundable credit, dividend tax credit,
//! T1 line items, and the carried net capital loss balance (`loss_bank`).

pub mod bc;
pub mod federal;
pub mod identical_property;
pub mod loss_bank;
pub mod payroll;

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
/// outside its build tree. Shared by `federal`
/// (ordinary brackets + lowest marginal rate)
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

/// Parsed `data/tax/ca/brackets_2025.yaml`, the federal table for tax year
/// 2025, embedded and parsed once like [`brackets_doc_2026`].
pub(crate) fn brackets_doc_2025() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/ca/brackets_2025.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/ca/brackets_2025.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/ca/brackets_2027.yaml`, the federal table for tax year
/// 2027, embedded and parsed once like [`brackets_doc_2026`].
pub(crate) fn brackets_doc_2027() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/ca/brackets_2027.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/ca/brackets_2027.yaml is malformed")
    });
    &DOC
}

/// The federal table vendored for `year`, if any.
pub(crate) fn brackets_doc(year: i32) -> Result<&'static serde_yaml::Value, CaTaxError> {
    match year {
        2025 => Ok(brackets_doc_2025()),
        2026 => Ok(brackets_doc_2026()),
        2027 => Ok(brackets_doc_2027()),
        _ => Err(CaTaxError::NoBracketData(year)),
    }
}
