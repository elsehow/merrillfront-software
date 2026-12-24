//! US capital gains: long-term or short-term, by IRC § 1222(3).

use chrono::{Datelike, NaiveDate};

/// The last day a sale of property acquired on `acquired` is short-term:
/// IRC § 1222(3) asks for more than one year, so a sale on the anniversary
/// still is. The proved `taxes::holding::holding_anniversary`; a date whose
/// anniversary is outside chrono's calendar is its own.
pub fn long_term_anniversary(acquired: NaiveDate) -> NaiveDate {
    let anniversary = || {
        let date = taxes::holding::holding_anniversary(&taxes::Date {
            year: u128::try_from(acquired.year()).ok()?,
            month: acquired.month().into(),
            day: acquired.day().into(),
        });
        NaiveDate::from_ymd_opt(
            i32::try_from(date.year).ok()?,
            u32::try_from(date.month).ok()?,
            u32::try_from(date.day).ok()?,
        )
    };
    anniversary().unwrap_or(acquired)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_anniversary_of_a_leap_day_is_the_end_of_february() {
        for (acquired, last_short_day) in [
            ("2024-05-22", "2025-05-22"),
            ("2024-02-28", "2025-02-28"),
            ("2024-02-29", "2025-02-28"),
        ] {
            let last = long_term_anniversary(acquired.parse().unwrap());
            assert_eq!(last, last_short_day.parse().unwrap());
        }
        for outside in [NaiveDate::MIN, NaiveDate::MAX] {
            assert_eq!(long_term_anniversary(outside), outside);
        }
    }
}
