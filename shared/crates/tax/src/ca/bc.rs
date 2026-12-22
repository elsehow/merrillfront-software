//! The 2025, 2026 and 2027 BC bracket tables (BC Income Tax Act § 4(2)), parsed
//! once from the vendored `data/tax/bc/brackets_{2025,2026,2027}.yaml`.

use crate::brackets::{BracketTable, parse_bracket_sequence};
use domain::currency::CAD;
use std::sync::LazyLock;

use super::CaTaxError;

/// Parsed `data/tax/bc/brackets_2026.yaml`, embedded at compile time via
/// `include_str!` and parsed exactly once. Keeps `crates/tax` pure (no
/// runtime filesystem reads) and deployable outside its build tree.
/// Panics on first access if the YAML is malformed.
pub(crate) fn brackets_doc_2026() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/bc/brackets_2026.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/bc/brackets_2026.yaml is malformed")
    });
    &DOC
}

/// The materialized 2026 BC `BracketTable<CAD>`, built once per process.
///
/// `load_brackets` previously re-walked the cached `serde_yaml::Value` and
/// rebuilt the `Vec<Bracket>` (with `Decimal::from_i64`/`from_f64` per entry)
/// on *every* call — per turn, per member, per jurisdiction. The brackets are
/// static 2026 constants, so materialize them exactly once here and hand back a
/// `&'static` reference.
///
/// Panics on first access if the vendored YAML is malformed — same failure mode
/// as [`brackets_doc_2026`], which already `.expect()`s on the raw doc.
static BRACKETS_2026: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(brackets_doc_2026(), 2026)
        .expect("vendored data/tax/bc/brackets_2026.yaml has malformed `brackets`")
});

/// Parsed `data/tax/bc/brackets_2025.yaml`, embedded and parsed once like
/// [`brackets_doc_2026`].
pub(crate) fn brackets_doc_2025() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/bc/brackets_2025.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/bc/brackets_2025.yaml is malformed")
    });
    &DOC
}

/// Parsed `data/tax/bc/brackets_2027.yaml`, embedded and parsed once like
/// [`brackets_doc_2026`].
pub(crate) fn brackets_doc_2027() -> &'static serde_yaml::Value {
    static DOC: LazyLock<serde_yaml::Value> = LazyLock::new(|| {
        const RAW: &str = include_str!("../../../../data/tax/bc/brackets_2027.yaml");
        serde_yaml::from_str(RAW).expect("vendored data/tax/bc/brackets_2027.yaml is malformed")
    });
    &DOC
}

/// The BC table vendored for `year`, if any.
pub(crate) fn brackets_doc(year: i32) -> Result<&'static serde_yaml::Value, CaTaxError> {
    match year {
        2025 => Ok(brackets_doc_2025()),
        2026 => Ok(brackets_doc_2026()),
        2027 => Ok(brackets_doc_2027()),
        _ => Err(CaTaxError::NoBracketData(year)),
    }
}

static BRACKETS_2025: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(brackets_doc_2025(), 2025)
        .expect("vendored data/tax/bc/brackets_2025.yaml has malformed `brackets`")
});

static BRACKETS_2027: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(brackets_doc_2027(), 2027)
        .expect("vendored data/tax/bc/brackets_2027.yaml has malformed `brackets`")
});

pub(crate) fn load_brackets(tax_year: i32) -> Result<&'static BracketTable<CAD>, CaTaxError> {
    match tax_year {
        2025 => Ok(&BRACKETS_2025),
        2026 => Ok(&BRACKETS_2026),
        2027 => Ok(&BRACKETS_2027),
        _ => Err(CaTaxError::NoBracketData(tax_year)),
    }
}
