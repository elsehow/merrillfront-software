//! The calendar date (no time-of-day). Total-ordered, serde-friendly.

use chrono::{Datelike, NaiveDate};
use serde::{Deserialize, Serialize};

/// Calendar date (validated at construction; cannot represent invalid dates).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Date(NaiveDate);

impl Date {
    /// Construct from year, month, day. Returns `Err` for invalid dates
    /// (e.g. Feb 31, month 13).
    pub fn from_ymd(y: i32, m: u32, d: u32) -> Result<Self, InvalidDate> {
        NaiveDate::from_ymd_opt(y, m, d)
            .map(Self)
            .ok_or(InvalidDate)
    }

    pub fn year(&self) -> i32 {
        self.0.year()
    }

    pub fn month(&self) -> u32 {
        self.0.month()
    }

    pub fn day(&self) -> u32 {
        self.0.day()
    }

    /// Signed whole-day difference `other − self` (positive when `other` is
    /// later). Calendar-day count via `chrono`'s `NaiveDate` subtraction (no
    /// clock, pure function of the two dates).
    pub fn days_until(&self, other: &Date) -> i64 {
        other.0.signed_duration_since(self.0).num_days()
    }
}

#[derive(Debug, thiserror::Error)]
#[error("invalid date")]
pub struct InvalidDate;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn date_total_order() {
        let a = Date::from_ymd(2026, 1, 1).unwrap();
        let b = Date::from_ymd(2026, 6, 15).unwrap();
        assert!(a < b);
        assert!(b > a);
    }

    #[test]
    fn date_rejects_invalid() {
        assert!(Date::from_ymd(2026, 2, 31).is_err());
        assert!(Date::from_ymd(2026, 13, 1).is_err());
        assert!(Date::from_ymd(2026, 0, 1).is_err());
    }

    #[test]
    fn date_accessors() {
        let d = Date::from_ymd(2026, 5, 10).unwrap();
        assert_eq!(d.year(), 2026);
        assert_eq!(d.month(), 5);
        assert_eq!(d.day(), 10);
    }

    #[test]
    fn date_serde_roundtrip() {
        let d = Date::from_ymd(2026, 5, 10).unwrap();
        let json = serde_json::to_string(&d).unwrap();
        let back: Date = serde_json::from_str(&json).unwrap();
        assert_eq!(d, back);
    }
}
