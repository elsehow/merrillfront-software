//! Day numbers and the step-up the account ledger applies at a death.

use crate::portfolio_state::proved::day;
use books::lots::Step;
use domain::time::Date;

/// The US step-up the account ledger applies at a death. A partial
/// inheritance blends basis and keeps the lot's original holding period.
pub(crate) struct Inheritance {
    /// The share stepped up, a whole number over `RATE`.
    share: u64,
    /// The inherited start as `day` counts it.
    start_day: u64,
}

impl Inheritance {
    pub(crate) fn new(share: u64, inherited_at: Date) -> Self {
        use chrono::{Datelike, NaiveDate};
        let inherited_start = tax::us::cap_gains::inherited_holding_start(
            NaiveDate::from_ymd_opt(
                inherited_at.year(),
                inherited_at.month(),
                inherited_at.day(),
            )
            .unwrap(),
        )
        .expect("supported inheritance calendar");
        let inherited_start = Date::from_ymd(
            inherited_start.year(),
            inherited_start.month(),
            inherited_start.day(),
        )
        .unwrap();
        Self {
            share,
            start_day: day(inherited_start),
        }
    }

    /// What the proved lots need of the step-up.
    pub(crate) fn step(&self) -> Step {
        Step {
            share: self.share,
            start_day: self.start_day,
        }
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
