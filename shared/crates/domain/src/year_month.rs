//! `YearMonth` — calendar month with first-of-month invariant. Replaces
//! the position-indexed `START_YEAR` / `START_MONTH` pair used by the
//! legacy historical layer. See ADR 0040.

use chrono::{Datelike, NaiveDate};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct YearMonth(NaiveDate);

#[derive(Debug, thiserror::Error, PartialEq)]
pub enum YearMonthError {
    #[error("invalid (year={year}, month={month}) — month must be 1..=12")]
    InvalidMonth { year: i32, month: u32 },
    #[error("date {0} is not first-of-month")]
    NotFirstOfMonth(NaiveDate),
}

impl YearMonth {
    pub fn new(year: i32, month: u32) -> Result<Self, YearMonthError> {
        let d = NaiveDate::from_ymd_opt(year, month, 1)
            .ok_or(YearMonthError::InvalidMonth { year, month })?;
        Ok(Self(d))
    }

    pub fn from_naive_date(d: NaiveDate) -> Result<Self, YearMonthError> {
        if d.day() != 1 {
            return Err(YearMonthError::NotFirstOfMonth(d));
        }
        Ok(Self(d))
    }

    /// Construct from a [`crate::time::Date`], truncating to its first-of-month.
    /// Infallible: `Date` already guarantees a valid (year, month).
    pub fn from_date(date: crate::time::Date) -> Self {
        Self::from_ym_infallible(date.year(), date.month())
    }

    /// Internal infallible constructor for arithmetic that is statically known
    /// to land on a valid month (1..=12). Panics only on a logic error in this
    /// module (month out of range), never on caller/user data.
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
    pub fn as_naive_date(&self) -> NaiveDate {
        self.0
    }

    /// `"YYYY-MM"` rendering — identical to the serde representation.
    pub fn as_string(&self) -> String {
        format!("{:04}-{:02}", self.year(), self.month())
    }

    /// Year-month following `self`. Wraps Dec → Jan and increments year.
    pub fn next(self) -> Self {
        if self.month() == 12 {
            Self::from_ym_infallible(self.year() + 1, 1)
        } else {
            Self::from_ym_infallible(self.year(), self.month() + 1)
        }
    }

    /// Year-month preceding `self`. Wraps Jan → Dec and decrements year.
    pub fn prev(self) -> Self {
        if self.month() == 1 {
            Self::from_ym_infallible(self.year() - 1, 12)
        } else {
            Self::from_ym_infallible(self.year(), self.month() - 1)
        }
    }

    /// Add `n` calendar months. `n=0` returns `self`.
    pub fn add_months(self, n: usize) -> Self {
        let total = (self.month() - 1) as i64 + n as i64;
        let year = self.year() + (total / 12) as i32;
        let month = (total % 12) as u32 + 1;
        Self::from_ym_infallible(year, month)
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
    fn non_first_of_month_rejected() {
        let d = NaiveDate::from_ymd_opt(2026, 5, 15).unwrap();
        assert!(YearMonth::from_naive_date(d).is_err());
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
    fn next_within_year() {
        assert_eq!(ym(2026, 1).next(), ym(2026, 2));
    }

    #[test]
    fn next_wraps_year() {
        assert_eq!(ym(2026, 12).next(), ym(2027, 1));
    }

    #[test]
    fn prev_wraps_year() {
        assert_eq!(ym(2026, 1).prev(), ym(2025, 12));
    }

    #[test]
    fn add_months_cases() {
        assert_eq!(ym(2026, 1).add_months(0), ym(2026, 1));
        assert_eq!(ym(2026, 1).add_months(12), ym(2027, 1));
        assert_eq!(ym(2026, 1).add_months(13), ym(2027, 2));
        assert_eq!(ym(2026, 5).add_months(8), ym(2027, 1));
    }

    #[test]
    fn total_order() {
        assert!(ym(2026, 1) < ym(2026, 2));
        assert!(ym(2026, 12) < ym(2027, 1));
        assert!(ym(2025, 12) < ym(2026, 1));
    }

    #[test]
    fn as_string_matches_serde_format() {
        assert_eq!(ym(2026, 5).as_string(), "2026-05");
        assert_eq!(ym(1871, 1).as_string(), "1871-01");
    }

    #[test]
    fn from_date_truncates_to_first_of_month() {
        let d = crate::time::Date::from_ymd(2026, 5, 15).unwrap();
        assert_eq!(YearMonth::from_date(d), ym(2026, 5));
    }
}
