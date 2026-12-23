//! The US holding period of a security (IRC §1222), on dates
//! (`Merrillfront/Law/US/HoldingPeriod.lean`).
//!
//! No function here can panic or overflow, whatever it is given. A date that
//! is not a day (a month outside 1 to 12, or a day past the month's end) is
//! computed with the same formulas and the result is not specified; the
//! theorems are of dates that are days. A date in the last year `u128` holds
//! is its own anniversary.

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

/// Whether `a` is a day before `b`.
pub fn before(a: &Date, b: &Date) -> bool {
    a.year < b.year
        || (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day < b.day)))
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

/// Whether a sale on `sold` is long-term for a holding that started on
/// `start`: it is after the anniversary (`classifyHoldingPeriod`).
pub fn long_term(start: &Date, sold: &Date) -> bool {
    before(&holding_anniversary(start), sold)
}

/// Whether a sale on the day `sold` is long-term for a holding that started
/// on the day `start`, each counted from 1 January of year 0 (`long_term` of
/// their dates, `date_of_day`).
pub fn long_term_days(start: u64, sold: u64) -> bool {
    // The anniversary is 365 or 366 days after the start, so only a sale 366
    // days after it needs the calendar.
    if sold <= start || sold - start < 366 {
        return false;
    }
    if sold - start > 366 {
        return true;
    }
    long_term(&date_of_day(start), &date_of_day(sold))
}

/// The days from 1 January of year 0 to 1 January of `year` (`yearStart`).
fn year_start(year: u64) -> u128 {
    let year = year as u128;
    365 * year + (year + 3) / 4 - (year + 99) / 100 + (year + 399) / 400
}

/// The date of the day `day` counted from 1 January of year 0 (the inverse of
/// `Date.days`): the year whose days hold it, from an estimate at most a year
/// off, then the month whose days hold what is left of it.
pub fn date_of_day(day: u64) -> Date {
    let guess = (day as u128 * 400 / 146097) as u64;
    let year = if year_start(guess + 1) <= day as u128 {
        guess + 1
    } else if (day as u128) < year_start(guess) {
        guess - 1
    } else {
        guess
    };
    let year_u = year as u128;
    let rest = day as u128 - year_start(year);
    let leap = if is_leap(year_u) { 1 } else { 0 };
    if rest < 31 {
        return Date {
            year: year_u,
            month: 1,
            day: rest + 1,
        };
    }
    if rest < 59 + leap {
        return Date {
            year: year_u,
            month: 2,
            day: rest - 30,
        };
    }
    // From March the months' lengths repeat 31, 30, 31, 30, 31 every 153 days.
    let from_march = rest - 59 - leap;
    let months = (5 * from_march + 2) / 153;
    Date {
        year: year_u,
        month: months + 3,
        day: from_march - (153 * months + 2) / 5 + 1,
    }
}

/// The day before `d`, or `d` if it is the first day of year 0.
fn previous(d: &Date) -> Date {
    if d.day > 1 {
        Date {
            year: d.year,
            month: d.month,
            day: d.day - 1,
        }
    } else if d.month > 1 {
        Date {
            year: d.year,
            month: d.month - 1,
            day: days_in(d.year, d.month - 1),
        }
    } else if d.year > 0 {
        Date {
            year: d.year - 1,
            month: 12,
            day: 31,
        }
    } else {
        *d
    }
}

/// The coordinate from which a sale on or after `death` is long-term (IRC
/// §1223(9)): the day before the same month and day a year earlier. Nothing
/// where that day or the year before is before the first day of year 0
/// (`inheritedHoldingStart`).
pub fn inherited_holding_start(death: &Date) -> Option<Date> {
    if death.year == 0 {
        return None;
    }
    let year = death.year - 1;
    let day = min(death.day, days_in(year, death.month));
    if year == 0 && death.month == 1 && day == 1 {
        return None;
    }
    Some(previous(&Date {
        year,
        month: death.month,
        day,
    }))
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
    fn the_anniversary_is_short_term_and_the_day_after_is_long_term() {
        let start = date(2024, 1, 31);
        assert!(!long_term(&start, &date(2025, 1, 31)));
        assert!(long_term(&start, &date(2025, 2, 1)));
        let leap = date(2024, 2, 29);
        assert!(!long_term(&leap, &date(2025, 2, 28)));
        assert!(long_term(&leap, &date(2025, 3, 1)));
        assert!(!long_term(&start, &date(2024, 12, 31)));
        assert!(!long_term(&start, &date(2023, 1, 1)));
    }

    #[test]
    fn day_counts_name_their_dates() {
        assert_eq!(date_of_day(0), date(0, 1, 1));
        assert_eq!(date_of_day(59), date(0, 2, 29));
        assert_eq!(date_of_day(366), date(1, 1, 1));
        assert_eq!(date_of_day(739_310), date(2024, 2, 29));
        let last = date_of_day(u64::MAX);
        assert!(1 <= last.day && last.day <= days_in(last.year, last.month));
        assert!(!long_term_days(739_310, 739_310 + 365));
        assert!(long_term_days(739_310, 739_310 + 366));
    }

    #[test]
    fn year_ends_carry() {
        let start = date(2025, 12, 31);
        assert_eq!(holding_anniversary(&start), date(2026, 12, 31));
        assert!(!long_term(&start, &date(2026, 12, 31)));
        assert!(long_term(&start, &date(2027, 1, 1)));
        assert_eq!(holding_anniversary(&date(2025, 1, 1)), date(2026, 1, 1));
    }

    #[test]
    fn the_last_year_is_its_own_anniversary() {
        let last = date(u128::MAX, 12, 31);
        assert_eq!(holding_anniversary(&last), last);
        assert!(!long_term(&last, &last));
    }

    #[test]
    fn an_inherited_start_is_the_day_before_a_year_earlier() {
        assert_eq!(
            inherited_holding_start(&date(2023, 3, 1)),
            Some(date(2022, 2, 28))
        );
        assert_eq!(
            inherited_holding_start(&date(2024, 2, 29)),
            Some(date(2023, 2, 27))
        );
        assert_eq!(
            inherited_holding_start(&date(2026, 1, 1)),
            Some(date(2024, 12, 31))
        );
        assert_eq!(
            inherited_holding_start(&date(2025, 2, 28)),
            Some(date(2024, 2, 27))
        );
        assert_eq!(inherited_holding_start(&date(1, 1, 1)), None);
        assert_eq!(inherited_holding_start(&date(0, 6, 1)), None);
        assert_eq!(inherited_holding_start(&date(1, 1, 2)), Some(date(0, 1, 1)));
    }

    #[test]
    fn a_sale_on_or_after_the_death_is_long_term() {
        for death in [date(2023, 3, 1), date(2024, 2, 29), date(2026, 1, 1)] {
            let start = inherited_holding_start(&death).unwrap();
            assert!(long_term(&start, &death));
            assert!(long_term(&start, &date(death.year + 2, 6, 1)));
        }
    }
}
