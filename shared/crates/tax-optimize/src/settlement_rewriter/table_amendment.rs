//! Explicit revisions of an already supported annual table index.
use cashflow::YearMonth;
use domain::time::Date;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use tax::numeraire::TableIndices;

/// The replacement indices authorized for one earlier tax year. The
/// announcement becomes visible at the start of the next simulation month.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableAmendment {
    pub announced: Date,
    pub affected_year: i32,
    pub indices: TableIndices,
}

pub(crate) fn checked_amendments(
    mut amendments: Vec<TableAmendment>,
) -> Result<Vec<TableAmendment>, &'static str> {
    let key = |amendment: &TableAmendment| (amendment.announced, amendment.affected_year);
    amendments.sort_by_key(key);
    if amendments
        .iter()
        .any(|a| a.affected_year < 1 || a.affected_year >= a.announced.year())
        || amendments
            .windows(2)
            .any(|pair| key(&pair[0]) == key(&pair[1]))
    {
        return Err(
            "a table amendment needs an earlier affected year and a unique announcement date for that year",
        );
    }
    Ok(amendments)
}

/// Amendments are in announcement order. The latest one known for a year
/// supersedes its earlier table index.
pub(crate) fn known_indices(
    amendments: &[TableAmendment],
    month: YearMonth,
) -> BTreeMap<i32, TableIndices> {
    amendments
        .iter()
        .take_while(|a| YearMonth::from_date(a.announced) < month)
        .map(|a| (a.affected_year, a.indices))
        .collect()
}
