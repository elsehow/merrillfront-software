//! The 2025, 2026 and 2027 federal bracket tables (ITA § 117(2)), parsed once
//! from the vendored `data/tax/ca/brackets_{2025,2026,2027}.yaml`.

use crate::brackets::{BracketTable, parse_bracket_sequence};
use domain::currency::CAD;
use std::sync::LazyLock;

use super::CaTaxError;

/// The materialized 2026 federal `BracketTable<CAD>`, built once per process.
///
/// `load_brackets` previously re-walked the cached `serde_yaml::Value` and
/// rebuilt the `Vec<Bracket>` (with `Decimal::from_i64`/`from_f64` per entry)
/// on *every* call — per turn, per member, per jurisdiction. The brackets are
/// static 2026 constants, so materialize them exactly once here and hand back a
/// `&'static` reference.
///
/// Panics on first access if the vendored YAML is malformed — same failure mode
/// as [`super::brackets_doc_2026`], which already `.expect()`s on the raw doc.
static BRACKETS_2026: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(super::brackets_doc_2026(), 2026)
        .expect("vendored data/tax/ca/brackets_2026.yaml has malformed `brackets`")
});

static BRACKETS_2025: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(super::brackets_doc_2025(), 2025)
        .expect("vendored data/tax/ca/brackets_2025.yaml has malformed `brackets`")
});

static BRACKETS_2027: LazyLock<BracketTable<CAD>> = LazyLock::new(|| {
    parse_bracket_sequence::<CAD>(super::brackets_doc_2027(), 2027)
        .expect("vendored data/tax/ca/brackets_2027.yaml has malformed `brackets`")
});

pub(crate) fn load_brackets(tax_year: i32) -> Result<&'static BracketTable<CAD>, CaTaxError> {
    match tax_year {
        2025 => Ok(&BRACKETS_2025),
        2026 => Ok(&BRACKETS_2026),
        2027 => Ok(&BRACKETS_2027),
        _ => Err(CaTaxError::NoBracketData(tax_year)),
    }
}
