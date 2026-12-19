//! Holding periods and the step-up the account ledger applies at a death.

use crate::account_ledger::{RATE, step_up};
use domain::time::Date;

/// The US step-up the account ledger applies at a death. A partial
/// inheritance blends basis and keeps the lot's original holding period.
pub(crate) struct Inheritance {
    /// The share stepped up, a whole number over `RATE`.
    share: u64,
    inherited_start: Date,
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
            inherited_start,
        }
    }

    fn whole(&self) -> bool {
        u128::from(self.share) >= RATE
    }

    /// The order of a lot after the step-up: its cost a unit moves toward the
    /// `price` by the share (a lot order, not an amount).
    pub(crate) fn priority(&self, priority: f64, price: f64) -> f64 {
        if self.whole() {
            price
        } else {
            priority + (self.share as f64 / RATE as f64) * (price - priority)
        }
    }

    /// The basis, in cents, of a lot worth `value` after the step-up.
    pub(crate) fn basis(&self, basis: u64, value: u64) -> Option<u64> {
        step_up(basis, value, self.share)
    }

    /// A whole step-up restarts the holding period at the inherited start.
    pub(crate) fn date(&self, acquired: &mut Date) {
        if self.whole() {
            *acquired = (*acquired).min(self.inherited_start);
        }
    }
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
    use test_support::ymd;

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
