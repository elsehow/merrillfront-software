//! The US holding period of a security (IRC §1222), on dates
//! (`Merrillfront/Law/US/HoldingPeriod.lean`).
//!
//! The theorems are of dates that are days. A date in the last year `u128`
//! holds is its own anniversary.

use crate::{min, Date};

/// Whether `year` is a leap year of the Gregorian calendar (`leap`).
pub fn is_leap(year: u128) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// The days in `month` of `year`, any month but February, April, June,
/// September and November having 31 (`daysIn`).
pub fn days_in(year: u128, month: u128) -> u128 {
    if month == 2 {
        if is_leap(year) {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// The last day of a one-year holding period: the same month and day a year
/// later, February 28 for a February 29 acquisition (`holdingAnniversary`).
pub fn holding_anniversary(start: &Date) -> Date {
    if start.year == u128::MAX {
        return *start;
    }
    let year = start.year + 1;
    Date {
        year,
        month: start.month,
        day: min(start.day, days_in(year, start.month)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn date(year: u128, month: u128, day: u128) -> Date {
        Date { year, month, day }
    }

    #[test]
    fn a_leap_day_ends_its_year_on_february_28() {
        assert_eq!(holding_anniversary(&date(2024, 2, 29)), date(2025, 2, 28));
        assert_eq!(holding_anniversary(&date(2096, 2, 29)), date(2097, 2, 28));
        assert_eq!(holding_anniversary(&date(2024, 2, 28)), date(2025, 2, 28));
        assert_eq!(holding_anniversary(&date(2023, 2, 28)), date(2024, 2, 28));
        assert_eq!(holding_anniversary(&date(2023, 3, 1)), date(2024, 3, 1));
    }

    #[test]
    fn year_ends_carry() {
        let start = date(2025, 12, 31);
        assert_eq!(holding_anniversary(&start), date(2026, 12, 31));
        assert_eq!(holding_anniversary(&date(2025, 1, 1)), date(2026, 1, 1));
    }

    #[test]
    fn the_last_year_is_its_own_anniversary() {
        let last = date(u128::MAX, 12, 31);
        assert_eq!(holding_anniversary(&last), last);
    }
}
