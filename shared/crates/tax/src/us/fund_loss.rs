//! IRC 852(b)(4)(A), ordinary unhedged RIC shares and cash capital-gain
//! distributions only. Exempt-interest dividends, undistributed gains,
//! diminished-risk days and periodic-liquidation exceptions require additional
//! evidence; this type does not assert that those cases are supported.
//!
//! Source: https://www.law.cornell.edu/uscode/text/26/852 (b)(4), incorporating
//! https://www.law.cornell.edu/uscode/text/26/246 (c)(3)-(4). The six-month test
//! uses actual purchase, excluding wash-sale holding-period tacking.
use chrono::{Datelike, Months, NaiveDate};
use domain::time::Date;

/// Amounts per surviving share, in the same USD units as its US basis. Partial
/// disposals keep these amounts unchanged; unit/numeraire changes must scale
/// them alongside basis. Coverage starts explicitly, never at an inferred
/// purchase date. A new modeled acquisition has complete coverage from birth.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CashCapitalHistory {
    pub observed_from: Date,
    pub observed_through: Date,
    pub ric_observed: bool,
    pub capital_per_unit: f64,
    /// Actual historical ex-date supplied by source evidence.
    pub first_ex_date: Option<Date>,
    /// Monthly simulation period whose payout followed acquisition in native
    /// event order. This is not evidence of a particular daily ex-date.
    #[serde(default)]
    pub first_modeled_period: Option<Date>,
}

impl CashCapitalHistory {
    /// Start evidence coverage for the IRC §852(b)(4)(A) character rule.
    pub fn new(observed_from: Date) -> Self {
        Self {
            observed_from,
            observed_through: observed_from,
            ric_observed: false,
            capital_per_unit: 0.,
            first_ex_date: None,
            first_modeled_period: None,
        }
    }

    /// Check evidence invariants supporting IRC §852(b)(4)(A); not tax eligibility.
    pub fn valid(&self) -> bool {
        self.observed_through >= self.observed_from
            && self.capital_per_unit.is_finite()
            && self.capital_per_unit >= 0.
            && (self.capital_per_unit == 0.
                || self.first_ex_date.is_some()
                || self.first_modeled_period.is_some())
            && [self.first_ex_date, self.first_modeled_period]
                .into_iter()
                .flatten()
                .all(|at| {
                    self.ric_observed && at >= self.observed_from && at <= self.observed_through
                })
    }

    /// Record a declared RIC's historical payout for IRC §852(b)(4)(A), using its actual ex-date.
    /// Zero marks observed coverage, without fabricating a capital dividend.
    pub fn record(&mut self, ex_date: Date, capital_per_unit: f64) -> Result<(), &'static str> {
        self.record_at(ex_date, capital_per_unit, false)
    }

    /// Record a modeled payout for IRC §852(b)(4)(A) only on shares present before distribution
    /// and reinvestment. The caller establishes entitlement by event order;
    /// acquisition and payout may share this monthly period label. Do not use
    /// this method to resolve unknown entitlement in historical source data.
    pub fn record_modeled_period(
        &mut self,
        period: Date,
        capital_per_unit: f64,
    ) -> Result<(), &'static str> {
        self.record_at(period, capital_per_unit, true)
    }

    fn record_at(
        &mut self,
        at: Date,
        capital_per_unit: f64,
        modeled: bool,
    ) -> Result<(), &'static str> {
        if !self.valid()
            || at < self.observed_through
            || !capital_per_unit.is_finite()
            || capital_per_unit < 0.
            || !(self.capital_per_unit + capital_per_unit).is_finite()
        {
            return Err("invalid RIC capital-distribution history");
        }
        self.ric_observed = true;
        self.observed_through = at;
        if capital_per_unit > 0. {
            let first = if modeled {
                &mut self.first_modeled_period
            } else {
                &mut self.first_ex_date
            };
            *first = Some(first.map_or(at, |old| old.min(at)));
            self.capital_per_unit += capital_per_unit;
        }
        Ok(())
    }

    /// IRC §852(b)(4)(A): amount of an otherwise short-term loss that posts as long-term.
    /// All arguments use the same USD numeraire. A caller with an already-LT
    /// disposition need not invoke this additional character rule.
    pub fn short_loss_as_long(
        &self,
        purchased_at: Option<Date>,
        sold_at: Date,
        shares: f64,
        us_gain: f64,
    ) -> Result<f64, &'static str> {
        if !self.valid() || !shares.is_finite() || shares <= 0. || !us_gain.is_finite() {
            return Err("invalid RIC loss coordinates");
        }
        if !self.ric_observed || us_gain >= 0. {
            return Ok(0.);
        }
        let bought = purchased_at.ok_or("RIC loss requires actual purchase date")?;
        if sold_at < bought || sold_at < self.observed_through {
            return Err("RIC sale precedes purchase or observed history");
        }
        // Historical entitlement requires an actual ex-date after purchase.
        // Modeled monthly entitlement follows acquisition by event order, so
        // equal period labels are supported without inventing daily evidence.
        if self
            .first_ex_date
            .is_some_and(|ex| ex <= bought || ex > sold_at)
            || self
                .first_modeled_period
                .is_some_and(|period| period < bought || period > sold_at)
        {
            return Err("RIC payout entitlement requires dated evidence");
        }
        let start = NaiveDate::from_ymd_opt(bought.year(), bought.month(), bought.day()).unwrap();
        let six = start
            .checked_add_months(Months::new(6))
            .ok_or("RIC holding period overflow")?;
        let end = Date::from_ymd(six.year(), six.month(), six.day()).unwrap();
        if sold_at > end {
            return Ok(0.);
        }
        if self.observed_from > bought {
            return Err("RIC loss requires pre-simulation distribution history");
        }
        let received = self.capital_per_unit * shares;
        if !received.is_finite() {
            return Err("RIC distribution amount overflow");
        }
        Ok((-us_gain).min(received))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn d(y: i32, m: u32, day: u32) -> Date {
        Date::from_ymd(y, m, day).unwrap()
    }

    #[test]
    fn partial_sale_caps_loss_and_six_calendar_months_include_anniversary() {
        let bought = d(2026, 8, 31);
        let mut h = CashCapitalHistory::new(bought);
        h.record(d(2026, 12, 1), 2.).unwrap();
        assert_eq!(
            h.short_loss_as_long(Some(bought), d(2027, 2, 28), 25., -100.)
                .unwrap(),
            50.
        );
        assert_eq!(
            h.short_loss_as_long(Some(bought), d(2027, 2, 28), 25., -10.)
                .unwrap(),
            10.
        );
        assert_eq!(
            h.short_loss_as_long(Some(bought), d(2027, 3, 1), 25., -100.)
                .unwrap(),
            0.
        );
        assert_eq!(
            h.short_loss_as_long(Some(bought), d(2026, 12, 2), 25., 100.)
                .unwrap(),
            0.
        );
    }

    #[test]
    fn incomplete_history_is_not_zero_and_tacked_date_is_not_a_purchase() {
        let mut h = CashCapitalHistory::new(d(2026, 10, 1));
        h.record(d(2026, 11, 1), 0.).unwrap();
        assert!(
            h.short_loss_as_long(Some(d(2026, 8, 1)), d(2026, 12, 1), 1., -1.)
                .is_err()
        );
        assert!(h.short_loss_as_long(None, d(2026, 12, 1), 1., -1.).is_err());
        assert_eq!(
            h.short_loss_as_long(Some(d(2026, 1, 1)), d(2026, 12, 1), 1., -1.)
                .unwrap(),
            0.
        );
    }

    #[test]
    fn rejects_invalid_history_and_same_day_entitlement() {
        let bought = d(2026, 1, 1);
        let mut h = CashCapitalHistory::new(bought);
        for bad in [-1., f64::NAN, f64::INFINITY] {
            assert!(h.record(bought, bad).is_err());
        }
        h.record(bought, 1.).unwrap();
        assert!(
            h.short_loss_as_long(Some(bought), d(2026, 2, 1), 1., -1.)
                .is_err()
        );
    }

    #[test]
    fn modeled_entitlement_uses_event_order_without_relaxing_source_dates() {
        let bought = d(2026, 1, 1);
        let mut h = CashCapitalHistory::new(bought);
        h.record_modeled_period(bought, 2.).unwrap();
        assert_eq!(h.first_ex_date, None);
        assert_eq!(h.first_modeled_period, Some(bought));
        assert_eq!(
            h.short_loss_as_long(Some(bought), d(2026, 2, 1), 10., -30.)
                .unwrap(),
            20.
        );
        // Actual historical cash and future modeled cash use the same cap.
        h.record(d(2026, 2, 1), 0.5).unwrap();
        assert_eq!(
            h.short_loss_as_long(Some(bought), d(2026, 3, 1), 10., -30.)
                .unwrap(),
            25.
        );
        assert!(
            h.short_loss_as_long(Some(d(2026, 1, 2)), d(2026, 3, 1), 10., -30.)
                .is_err()
        );
        let mut bad = CashCapitalHistory::new(bought);
        bad.record(bought, 1.).unwrap();
        bad.record_modeled_period(bought, 1.).unwrap();
        assert!(
            bad.short_loss_as_long(Some(bought), d(2026, 2, 1), 10., -30.)
                .is_err()
        );
    }

    #[test]
    fn older_histories_preserve_actual_dates_and_cannot_fabricate_modeled_coverage() {
        let bought = d(2026, 1, 1);
        let mut h = CashCapitalHistory::new(bought);
        h.record(d(2026, 2, 1), 2.).unwrap();
        let mut old = serde_json::to_value(&h).unwrap();
        old.as_object_mut().unwrap().remove("first_modeled_period");
        assert_eq!(
            serde_json::from_value::<CashCapitalHistory>(old).unwrap(),
            h
        );
        h.first_modeled_period = Some(d(2026, 3, 1));
        assert!(!h.valid());
        let mut missing_prefix = CashCapitalHistory::new(d(2026, 2, 1));
        missing_prefix
            .record_modeled_period(d(2026, 2, 1), 2.)
            .unwrap();
        assert_eq!(
            missing_prefix.short_loss_as_long(Some(bought), d(2026, 3, 1), 10., -30.),
            Err("RIC loss requires pre-simulation distribution history")
        );
    }
}
