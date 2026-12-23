//! Units and rounding the account ledger shares with the proved books.

use domain::time::Date;

pub(crate) use portfolio::units::book_day as day;

/// Hundred-millionths of a share in one share, as `portfolio::units` counts.
pub(crate) const SHARE_UNITS: f64 = 1e8;
/// The US books' index.
pub(crate) const US: usize = 0;
/// The Canadian books' index.
#[cfg(test)]
pub(crate) use books::lots::CANADA;

/// Whole hundred-millionths of a share, rounded to the nearest.
pub(crate) fn to_units(quantity: f64) -> u64 {
    if quantity.is_finite() && quantity > 0. {
        (quantity * SHARE_UNITS).round() as u64
    } else {
        0
    }
}

/// Whole cents, rounded to the nearest; nothing below zero.
pub(crate) fn to_cents(dollars: f64) -> u64 {
    if dollars.is_finite() && dollars > 0. {
        (dollars * 100.).round() as u64
    } else {
        0
    }
}

/// The date of a day number: the inverse of `day` (`book_day`) for every date
/// from 1 January of year 0 on.
pub(crate) fn date_of(day: u64) -> Date {
    use chrono::Datelike;
    let epoch = chrono::NaiveDate::from_ymd_opt(0, 1, 1).expect("valid book epoch");
    let date = epoch
        .checked_add_days(chrono::Days::new(day))
        .expect("a day number of a calendar date");
    Date::from_ymd(date.year(), date.month(), date.day()).expect("a calendar date")
}

#[cfg(test)]
mod tests {
    use super::*;
    use chrono::Datelike;
    use test_support::ymd;

    /// `date_of` inverts `day` on every date from year 0 to 2400 (leap days
    /// and year ends included), and the days run on without a gap.
    #[test]
    fn date_of_inverts_day_on_every_date() {
        let mut d = chrono::NaiveDate::from_ymd_opt(0, 1, 1).unwrap();
        let end = chrono::NaiveDate::from_ymd_opt(2400, 12, 31).unwrap();
        let mut n = 0u64;
        while d <= end {
            let date = ymd(d.year(), d.month(), d.day());
            assert_eq!(day(date), n, "{d}");
            assert_eq!(date_of(n), date, "{d}");
            d = d.succ_opt().unwrap();
            n += 1;
        }
    }
}
