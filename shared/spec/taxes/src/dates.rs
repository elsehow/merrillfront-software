//! The Gregorian calendar (`Merrillfront/Law/Dates.lean`).

/// Whether `year` is a leap year (`leap`).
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
