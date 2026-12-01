//! Calendar-window screening shared by native simulation and broker planning.
//!
//! A hit identifies a possible replacement transaction, not a deductible-loss
//! determination. Callers still need property identity, matched quantities,
//! household/retirement-account relationships, and (for Canada) ownership at
//! the end of the window. Missing transaction history cannot establish a pass.

use chrono::{Days, NaiveDate};

#[derive(Clone, Copy)]
pub struct Window {
    radius_days: u16,
}

impl Window {
    /// IRC 1091 / ITA 54: inclusive thirty calendar days on either side.
    pub const STATUTORY: Self = Self { radius_days: 30 };

    /// Explicit screening policy; e.g. a broker may use an extra buffer day.
    /// A policy radius does not change the statutory rule.
    pub fn screening(radius_days: u16) -> Result<Self, &'static str> {
        if radius_days > 366 {
            return Err("replacement screening radius exceeds one year");
        }
        Ok(Self { radius_days })
    }

    pub fn contains_delta(self, calendar_days: i64) -> bool {
        calendar_days.unsigned_abs() <= u64::from(self.radius_days)
    }

    /// Inclusive calendar bounds. Closing ownership is an end-of-day fact at
    /// the upper bound, not a current balance observed before that day ends.
    pub fn bounds(self, disposed: NaiveDate) -> Result<(NaiveDate, NaiveDate), &'static str> {
        let days = Days::new(u64::from(self.radius_days));
        Ok((
            disposed
                .checked_sub_days(days)
                .ok_or("replacement window precedes calendar range")?,
            disposed
                .checked_add_days(days)
                .ok_or("replacement window exceeds calendar range")?,
        ))
    }

    /// Last known related transaction's expiry, if any transaction is in the
    /// requested window. `past_only` screens purchases against prior sales;
    /// future-dated sales must not block a purchase today.
    pub fn clears_after(
        self,
        as_of: NaiveDate,
        related_dates: &[NaiveDate],
        past_only: bool,
    ) -> Result<Option<NaiveDate>, &'static str> {
        related_dates
            .iter()
            .copied()
            .filter(|date| {
                (!past_only || *date <= as_of)
                    && self.contains_delta(date.signed_duration_since(as_of).num_days())
            })
            .max()
            .map(|date| {
                date.checked_add_days(Days::new(u64::from(self.radius_days) + 1))
                    .ok_or("replacement screening expiry exceeds calendar range")
            })
            .transpose()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statutory_window_is_inclusive_and_symmetric() {
        for delta in [-30, -1, 0, 1, 30] {
            assert!(Window::STATUTORY.contains_delta(delta));
        }
        for delta in [i64::MIN, -31, 31, i64::MAX] {
            assert!(!Window::STATUTORY.contains_delta(delta));
        }
    }

    #[test]
    fn bounds_cross_leap_day_and_reject_calendar_overflow() {
        assert_eq!(
            Window::STATUTORY
                .bounds(NaiveDate::from_ymd_opt(2028, 2, 29).unwrap())
                .unwrap(),
            (
                NaiveDate::from_ymd_opt(2028, 1, 30).unwrap(),
                NaiveDate::from_ymd_opt(2028, 3, 30).unwrap()
            )
        );
        assert!(Window::STATUTORY.bounds(NaiveDate::MIN).is_err());
        assert!(Window::STATUTORY.bounds(NaiveDate::MAX).is_err());
    }

    #[test]
    fn expiry_crosses_leap_day_and_ignores_future_sales() {
        let as_of = NaiveDate::from_ymd_opt(2028, 2, 29).unwrap();
        let prior = NaiveDate::from_ymd_opt(2028, 1, 30).unwrap();
        let future = NaiveDate::from_ymd_opt(2028, 3, 30).unwrap();
        assert_eq!(
            Window::STATUTORY.clears_after(as_of, &[prior, future], true),
            Ok(NaiveDate::from_ymd_opt(2028, 3, 1))
        );
        assert_eq!(
            Window::STATUTORY.clears_after(as_of, &[prior, future], false),
            Ok(NaiveDate::from_ymd_opt(2028, 4, 30))
        );
        assert_eq!(Window::STATUTORY.clears_after(as_of, &[], false), Ok(None));
        assert!(Window::screening(31).unwrap().contains_delta(31));
        assert!(Window::screening(367).is_err());
        assert!(
            Window::STATUTORY
                .clears_after(NaiveDate::MAX, &[NaiveDate::MAX], false)
                .is_err()
        );
    }

    #[test]
    fn bridge_exports_batch_and_marks_it_as_screening_only() {
        use chrono::Datelike;
        use rust_decimal::Decimal;
        use std::collections::BTreeMap;
        let response = crate::bridge::compile(crate::bridge::Request::ReplacementWindow {
            as_of: NaiveDate::from_ymd_opt(2028, 2, 29).unwrap(),
            related_dates: BTreeMap::from([
                (
                    "OLD".into(),
                    vec![NaiveDate::from_ymd_opt(2028, 1, 29).unwrap()],
                ),
                (
                    "EDGE".into(),
                    vec![NaiveDate::from_ymd_opt(2028, 1, 30).unwrap()],
                ),
                ("UNKNOWN".into(), vec![]),
            ]),
            radius_days: 30,
            past_only: false,
        })
        .unwrap();
        let values = response.program.evaluate(&BTreeMap::new()).unwrap();
        assert_eq!(
            values,
            BTreeMap::from([
                ("screening_only".into(), Decimal::ONE),
                ("clear_ordinal:OLD".into(), Decimal::ZERO),
                ("clear_ordinal:UNKNOWN".into(), Decimal::ZERO),
                (
                    "clear_ordinal:EDGE".into(),
                    Decimal::from(
                        NaiveDate::from_ymd_opt(2028, 3, 1)
                            .unwrap()
                            .num_days_from_ce()
                    )
                ),
            ])
        );
    }
}
