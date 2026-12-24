//! `YearMonth` — calendar month with first-of-month invariant.

use chrono::{Datelike, NaiveDate};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct YearMonth(NaiveDate);

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum YearMonthError {
    #[error("invalid (year={year}, month={month}) — month must be 1..=12")]
    InvalidMonth { year: i32, month: u32 },
}

impl YearMonth {
    pub fn new(year: i32, month: u32) -> Result<Self, YearMonthError> {
        let d = NaiveDate::from_ymd_opt(year, month, 1)
            .ok_or(YearMonthError::InvalidMonth { year, month })?;
        Ok(Self(d))
    }

    pub fn year(&self) -> i32 {
        self.0.year()
    }
    pub fn month(&self) -> u32 {
        self.0.month()
    }
}

// Manual serde: format as "YYYY-MM" for human-readable PROVENANCE/golden files.
// Round-trip preserves first-of-month invariant via constructor.
impl Serialize for YearMonth {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format!("{:04}-{:02}", self.year(), self.month()))
    }
}

impl<'de> Deserialize<'de> for YearMonth {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let raw = String::deserialize(d)?;
        let (y, m) = raw
            .split_once('-')
            .ok_or_else(|| serde::de::Error::custom("bad YYYY-MM"))?;
        let year: i32 = y.parse().map_err(serde::de::Error::custom)?;
        let month: u32 = m.parse().map_err(serde::de::Error::custom)?;
        Self::new(year, month).map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_month_is_read_and_written_as_year_and_month() {
        let may = YearMonth::new(2026, 5).unwrap();
        assert_eq!(serde_json::to_string(&may).unwrap(), "\"2026-05\"");
        assert_eq!(
            serde_json::from_str::<YearMonth>("\"2026-05\"").unwrap(),
            may
        );
        for refused in ["\"2026-13\"", "\"2026-00\"", "\"2026\"", "202605"] {
            assert!(serde_json::from_str::<YearMonth>(refused).is_err());
        }
    }
}
