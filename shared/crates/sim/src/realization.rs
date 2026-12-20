//! Holding periods and the step-up the account ledger applies at a death.

use crate::portfolio_state::proved::day;
use books::lots::Step;
use domain::time::Date;
#[cfg(test)]
use {crate::account_ledger::RATE, books::year::step_up};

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

    // The next three are what the frozen oracle of the holdings used.
    #[cfg(test)]
    fn whole(&self) -> bool {
        u128::from(self.share) >= RATE
    }

    /// The basis, in cents, of a lot worth `value` after the step-up.
    #[cfg(test)]
    pub(crate) fn basis(&self, basis: u64, value: u64) -> Option<u64> {
        step_up(basis, value, self.share)
    }

    /// A whole step-up restarts the holding period at the inherited start.
    /// The earlier of two days is the earlier of two dates.
    #[cfg(test)]
    pub(crate) fn start(&self, acquired: &mut u64) {
        if self.whole() {
            *acquired = (*acquired).min(self.start_day);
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

/// Realization and lot compaction both use the tax crate's holding-period
/// rule. The anniversary itself remains short-term; long-term character starts
/// the following day. Keep calendar and leap-year handling in that one rule.
pub(crate) fn is_long_term(acquired_at: Date, sale_date: Date) -> bool {
    // The last short-term day falls in the year after acquisition, so only a
    // sale in that year needs the calendar (`the_year_gap_settles_most_holding_periods`).
    match sale_date.year() - acquired_at.year() {
        gap if gap >= 2 => return true,
        gap if gap <= 0 => return false,
        _ => {}
    }
    let native_date = |date: Date| {
        chrono::NaiveDate::from_ymd_opt(date.year(), date.month(), date.day())
            .expect("domain Date is a validated calendar date")
    };
    tax::us::cap_gains::classify_holding_period(native_date(acquired_at), native_date(sale_date))
        == tax::us::cap_gains::GainCharacter::LongTerm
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

    /// The year-gap shortcut in `is_long_term` must agree with the shared
    /// classifier on every pair of days, leap days included.
    #[test]
    fn the_year_gap_settles_most_holding_periods() {
        let days: Vec<chrono::NaiveDate> = chrono::NaiveDate::from_ymd_opt(2027, 1, 1)
            .unwrap()
            .iter_days()
            .take(366 * 4)
            .collect();
        let date = |d: &chrono::NaiveDate| {
            use chrono::Datelike;
            ymd(d.year(), d.month(), d.day())
        };
        for acquired in days.iter().step_by(3).chain(days.iter().filter(|d| {
            use chrono::Datelike;
            d.month() <= 3
        })) {
            for sold in &days {
                assert_eq!(
                    is_long_term(date(acquired), date(sold)),
                    tax::us::cap_gains::classify_holding_period(*acquired, *sold)
                        == tax::us::cap_gains::GainCharacter::LongTerm,
                    "{acquired} to {sold}"
                );
            }
        }
    }
}
