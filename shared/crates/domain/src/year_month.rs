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

    /// Construct from a [`crate::time::Date`], truncating to its first-of-month.
    /// Infallible: `Date` already guarantees a valid (year, month).
    pub fn from_date(date: crate::time::Date) -> Self {
        Self::from_ym_infallible(date.year(), date.month())
    }

    /// Internal infallible constructor for a month known to be valid (1..=12).
    fn from_ym_infallible(year: i32, month: u32) -> Self {
        let d = NaiveDate::from_ymd_opt(year, month, 1)
            .expect("internal YearMonth arithmetic produced an invalid month");
        Self(d)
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
    fn valid_year_month_constructs() {
        assert!(YearMonth::new(2026, 5).is_ok());
        assert!(YearMonth::new(1871, 1).is_ok());
    }

    #[test]
    fn invalid_month_rejected() {
        assert!(YearMonth::new(2026, 0).is_err());
        assert!(YearMonth::new(2026, 13).is_err());
    }

    #[test]
    fn serde_roundtrip() {
        let ym = YearMonth::new(2026, 5).unwrap();
        let s = serde_json::to_string(&ym).unwrap();
        assert_eq!(s, "\"2026-05\"");
        let back: YearMonth = serde_json::from_str(&s).unwrap();
        assert_eq!(ym, back);
    }

    #[test]
    fn ordering_is_chronological() {
        assert!(YearMonth::new(2025, 12).unwrap() < YearMonth::new(2026, 1).unwrap());
    }

    fn ym(y: i32, m: u32) -> YearMonth {
        YearMonth::new(y, m).unwrap()
    }

    #[test]
    fn total_order() {
        assert!(ym(2026, 1) < ym(2026, 2));
        assert!(ym(2026, 12) < ym(2027, 1));
        assert!(ym(2025, 12) < ym(2026, 1));
    }

    #[test]
    fn from_date_truncates_to_first_of_month() {
        let d = crate::time::Date::from_ymd(2026, 5, 15).unwrap();
        assert_eq!(YearMonth::from_date(d), ym(2026, 5));
    }
}
