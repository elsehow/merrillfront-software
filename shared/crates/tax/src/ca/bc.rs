//! The 2026 BC bracket table (BC Income Tax Act § 4(2)), parsed once from the
//! vendored `data/tax/bc/brackets_2026.yaml`.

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

pub(crate) fn load_brackets(tax_year: i32) -> Result<&'static BracketTable<CAD>, CaTaxError> {
    if tax_year != 2026 {
        return Err(CaTaxError::NoBracketData(tax_year));
    }
    Ok(&BRACKETS_2026)
}
