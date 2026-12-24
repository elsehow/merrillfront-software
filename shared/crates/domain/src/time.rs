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
    fn a_date_is_a_day_of_the_calendar_written_as_iso_text() {
        let day = Date::from_ymd(2026, 5, 10).unwrap();
        assert_eq!((day.year(), day.month(), day.day()), (2026, 5, 10));
        assert_eq!(serde_json::to_string(&day).unwrap(), "\"2026-05-10\"");
        assert!(Date::from_ymd(2026, 2, 31).is_err());
        assert!(serde_json::from_str::<Date>("\"2026-02-31\"").is_err());
    }
}
