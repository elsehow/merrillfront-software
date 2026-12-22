//! US federal tax computation: IRC bracket dispatch, FICA, LTCG,
//! qualified vs ordinary, Form 1040 line items.

// AMT intentionally not modeled — see `us_tax_owed` in tax-optimize/src/settle.rs
// for the FTC-absorption rationale. The former `amt` module
// computed only a tentative figure that was never wired into settlement; per the
// tax ground-up-or-nothing rule, dead-but-wired-looking code was removed.
pub mod cap_gains;
pub mod federal;

use std::sync::LazyLock;

/// Parsed `data/tax/us/brackets_2026.yaml`, embedded at compile time via
/// `include_str!` and parsed exactly once on first access.
///
/// Keeps `crates/tax` pure (no runtime filesystem reads) and deployable
/// outside its build tree — the table travels in the binary rather than
/// being re-read and re-parsed from a `CARGO_MANIFEST_DIR`-relative path on
/// every bracket lookup. Shared by `federal` (ordinary
/// brackets + standard deduction) and `cap_gains` (LTCG breakpoints), which
/// both source the same file.
///
/// Panics on first access if the vendored YAML is malformed — fix
/// `data/tax/us/brackets_2026.yaml` (see its PROVENANCE).
pub(crate) fn brackets_doc_2026() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/us/brackets_2026.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/us/brackets_2026.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/us/brackets_2025.yaml`: the joint table for tax year
/// 2025, embedded and parsed once like [`brackets_doc_2026`].
pub(crate) fn brackets_doc_2025() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/us/brackets_2025.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/us/brackets_2025.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/us/brackets_single_2025.yaml`: the Single table for tax
/// year 2025, embedded and parsed once like [`brackets_doc_2026`].
pub(crate) fn brackets_doc_single_2025() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/us/brackets_single_2025.yaml");
        serde_yaml::from_str(RAW)
            .expect("vendored data/tax/us/brackets_single_2025.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/us/brackets_single_2026.yaml` (ADR 0097): the Single-filer
/// 2026 ordinary brackets + standard deduction, read for the survivor phase
/// after the first death (MFJ -> QSS==MFJ -> Single). Embedded + parsed once,
/// same discipline as [`brackets_doc_2026`].
///
/// Panics on first access if the vendored YAML is malformed — fix
/// `data/tax/us/brackets_single_2026.yaml`.
pub(crate) fn brackets_doc_single_2026() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/us/brackets_single_2026.yaml");
        serde_yaml::from_str(RAW)
            .expect("vendored data/tax/us/brackets_single_2026.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/us/brackets_2027.yaml`: the joint table for tax year
/// 2027, embedded and parsed once like [`brackets_doc_2026`].
pub(crate) fn brackets_doc_2027() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/us/brackets_2027.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/us/brackets_2027.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/us/brackets_single_2027.yaml`: the Single table for tax
/// year 2027, embedded and parsed once like [`brackets_doc_2026`].
pub(crate) fn brackets_doc_single_2027() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/us/brackets_single_2027.yaml");
        serde_yaml::from_str(RAW)
            .expect("vendored data/tax/us/brackets_single_2027.yaml is malformed")
    });
    &DOC
}
