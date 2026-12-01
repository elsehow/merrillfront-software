//! Historical rolling Treasury-ladder proxy, prior to block resampling.
//! Fixed coupons survive rate changes. Monthly observations retain price risk,
//! cash coupons, expenses and reinvestment separately. This approximates a fund
//! maturity range; it is not a reconstruction of its holdings, tax character,
//! creation/redemption activity, credit risk, or trading costs.
use crate::bond::{BondAccrual, BondError, DiscountCurve};
use chrono::{Datelike, NaiveDate};
use domain::YearMonth;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DailyParYields {
    pub date: NaiveDate,
    /// Annual fractions, not percent points. Tenors are in months.
    pub par_yields: BTreeMap<u32, f64>,
}
#[derive(Clone, Debug)]
pub struct MonthlyCurve {
    pub month: YearMonth,
    pub observed_on: NaiveDate,
    pub curve: DiscountCurve,
}
#[derive(Debug, thiserror::Error)]
pub enum LadderError {
    #[error(transparent)]
    Curve(#[from] BondError),
    #[error("curve history must be ordered, contiguous and include two completed months")]
    Calendar,
    #[error("month-end curve is stale: {0}")]
    Stale(NaiveDate),
    #[error("curve history changes its quoted tenor set")]
    Tenors,
    #[error("invalid ladder maturity range or expense rate")]
    Specification,
    #[error("nonpositive or nonfinite ladder value")]
    Value,
}
fn month(date: NaiveDate) -> YearMonth {
    YearMonth::new(date.year(), date.month()).unwrap()
}

/// Last complete curve observed within seven calendar days of each month end.
/// Seeing the next month establishes completion; the last input month is never
/// used. Missing monthly endpoints and changing tenor sets are rejected. No
/// monthly-average series or forward-filled endpoint is manufactured here.
pub fn month_end_curves(rows: &[DailyParYields]) -> Result<Vec<MonthlyCurve>, LadderError> {
    let first = rows.first().ok_or(LadderError::Calendar)?;
    let keys: Vec<_> = first.par_yields.keys().collect();
    let mut result = Vec::new();
    let mut prior = None::<MonthlyCurve>;
    for row in rows {
        if row.par_yields.keys().collect::<Vec<_>>() != keys {
            return Err(LadderError::Tenors);
        }
        let current = MonthlyCurve {
            month: month(row.date),
            observed_on: row.date,
            curve: DiscountCurve::from_par_yields(&row.par_yields)?,
        };
        if let Some(p) = prior {
            if p.observed_on >= row.date || p.month.next() < current.month {
                return Err(LadderError::Calendar);
            }
            if current.month != p.month {
                let next = p.month.next();
                let end = NaiveDate::from_ymd_opt(next.year(), next.month(), 1).unwrap()
                    - chrono::Duration::days(1);
                if (end - p.observed_on).num_days() > 7 {
                    return Err(LadderError::Stale(p.observed_on));
                }
                result.push(p);
            }
        }
        prior = Some(current);
    }
    if result.len() < 2 {
        return Err(LadderError::Calendar);
    }
    Ok(result)
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LadderSpec {
    /// Sell when a holding reaches this remaining maturity, then buy at max.
    pub min_months: u32,
    pub max_months: u32,
    /// Constant annual expense approximation; zero means gross of expenses.
    pub annual_fee: f64,
}
#[derive(Clone, Debug, Serialize)]
pub struct LadderMonth {
    pub month: YearMonth,
    pub nominal_total_return: f64,
    pub ex_distribution_return: f64,
    /// Cash distribution after fund expenses, per opening portfolio dollar.
    /// This is not a declaration of its taxable character.
    pub distribution_yield: f64,
    pub gross_coupon_yield: f64,
    pub expense_yield: f64,
    /// Seeded coupons still influence the return. A production calibration must
    /// discard these rows or explicitly validate its initialization assumption.
    pub initialization_period: bool,
    /// Optional economic acquisition-book diagnostic. Neither accrued income
    /// nor realized gains are automatically shareholder distributions or taxes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub accrual: Option<LadderAccrual>,
}

#[derive(Clone, Debug, Serialize)]
pub struct LadderAccrual {
    pub interest_yield: f64,
    pub realized_gain_yield: f64,
    /// Closing economic carrying value / closing market value of the index.
    pub carrying_value_fraction: f64,
}
impl LadderMonth {
    /// Cash distribution divided by cum-distribution closing value. This is
    /// the convention consumed by the native investment-income accounting.
    pub fn distribution_fraction(&self) -> f64 {
        self.distribution_yield / (1. + self.nominal_total_return)
    }
}
struct Holding {
    months: u32,
    coupon: f64,
    face: f64,
    accrual: Option<Vec<AccrualLot>>,
}
struct AccrualLot {
    face: f64,
    book: BondAccrual,
}
impl Holding {
    fn new(
        months: u32,
        coupon: f64,
        face: f64,
        price: f64,
        accrual: bool,
    ) -> Result<Self, BondError> {
        Ok(Self {
            months,
            coupon,
            face,
            accrual: if accrual {
                Some(vec![AccrualLot {
                    face,
                    book: BondAccrual::new(months, coupon, price)?,
                }])
            } else {
                None
            },
        })
    }
    fn carrying_value(&self) -> f64 {
        self.accrual.as_ref().map_or(0., |lots| {
            lots.iter()
                .map(|lot| lot.face * lot.book.carrying_value())
                .sum()
        })
    }
}
fn value(book: &[Holding], curve: &DiscountCurve) -> Result<f64, LadderError> {
    let mut total = 0.;
    for holding in book {
        total += holding.face * curve.dirty_price(holding.months, holding.coupon)?;
    }
    if !total.is_finite() || total <= 0. {
        return Err(LadderError::Value);
    }
    Ok(total)
}

/// Seed equal market-value positions at every monthly maturity in (min,max].
/// Hold coupons fixed, age one month, pay scheduled coupons, mark to the new
/// historical curve, and replace positions that reach min. Expenses consume
/// coupon cash first, then assets; remaining cash is distributed and reinvested
/// proportionally. No sampled future or cross-block yield difference is used.
pub fn historical_ladder(
    history: &[MonthlyCurve],
    spec: LadderSpec,
) -> Result<Vec<LadderMonth>, LadderError> {
    run_ladder(history, spec, None, false)
}

/// Counterfactual seasoned-issue ladder, using only past observed curves.
/// A bond's coupon comes from the curve at its original issuance month and
/// original term, rather than its remaining maturity when entering the ladder.
/// Terms shorter than max enter at their original term. Insufficient lookback
/// is rejected, not backfilled. This is a fixed cohort assumption, NOT actual
/// historical fund constituents or a shareholder distribution/tax model.
pub fn historical_vintage_ladder(
    history: &[MonthlyCurve],
    spec: LadderSpec,
    original_term_months: u32,
) -> Result<Vec<LadderMonth>, LadderError> {
    run_ladder(history, spec, Some(original_term_months), false)
}

/// Track an economic acquisition book alongside the same total-return index.
/// Coupon reinvestments acquire new lots at current prices; they cannot inherit
/// an old bond's acquisition yield or carrying basis. Proportional asset sales
/// and maturity rolls report economic realized gains separately. This assumes
/// proportional cash reinvestment, not actual ETF flows, tax elections, capital
/// loss banks, in-kind redemptions or a shareholder distribution policy.
pub fn historical_accrual_ladder(
    history: &[MonthlyCurve],
    spec: LadderSpec,
    original_term_months: Option<u32>,
) -> Result<Vec<LadderMonth>, LadderError> {
    run_ladder(history, spec, original_term_months, true)
}

/// Explicit fund-level approximation: distribute positive monthly earned
/// interest net of expenses, with full shareholder reinvestment. Underlying
/// coupons, acquisition accrual and total returns still come from one ladder.
/// This does not model a RIC's capital-gain distributions, tax elections,
/// shareholder flows, equalization or in-kind redemptions.
#[derive(Clone, Debug, Serialize)]
pub struct IncomeFundMonth {
    pub month: YearMonth,
    pub nominal_total_return: f64,
    pub distribution_yield: f64,
    pub ex_distribution_return: f64,
    pub net_investment_income_yield: f64,
    /// Retained diagnostic, not automatically taxable shareholder income.
    pub economic_realized_gain_yield: f64,
    pub initialization_period: bool,
}

pub fn historical_income_fund(
    history: &[MonthlyCurve],
    spec: LadderSpec,
    original_term_months: Option<u32>,
) -> Result<Vec<IncomeFundMonth>, LadderError> {
    historical_accrual_ladder(history, spec, original_term_months)?
        .into_iter()
        .map(|row| {
            let accrual = row.accrual.ok_or(LadderError::Value)?;
            let net_income = accrual.interest_yield - row.expense_yield;
            let distribution = net_income.max(0.);
            let retained_return = row.nominal_total_return - distribution;
            if !net_income.is_finite() || !retained_return.is_finite() || retained_return <= -1. {
                return Err(LadderError::Value);
            }
            Ok(IncomeFundMonth {
                month: row.month,
                nominal_total_return: row.nominal_total_return,
                distribution_yield: distribution,
                ex_distribution_return: retained_return,
                net_investment_income_yield: net_income,
                economic_realized_gain_yield: accrual.realized_gain_yield,
                initialization_period: row.initialization_period,
            })
        })
        .collect()
}

fn run_ladder(
    history: &[MonthlyCurve],
    mut spec: LadderSpec,
    original_term: Option<u32>,
    accrue: bool,
) -> Result<Vec<LadderMonth>, LadderError> {
    if spec.min_months < 6
        || spec.max_months <= spec.min_months
        || spec.max_months > 360
        || spec.min_months % 6 != 0
        || spec.max_months % 6 != 0
        || !spec.annual_fee.is_finite()
        || !(0. ..1.).contains(&spec.annual_fee)
    {
        return Err(LadderError::Specification);
    }
    if original_term.is_some_and(|term| term <= spec.min_months || term > 360 || term % 6 != 0) {
        return Err(LadderError::Specification);
    }
    if history.len() < 2 || history.windows(2).any(|p| p[0].month.next() != p[1].month) {
        return Err(LadderError::Calendar);
    }
    let start = match original_term {
        Some(term) => {
            spec.max_months = spec.max_months.min(term);
            (term - spec.min_months - 1) as usize
        }
        None => 0,
    };
    if history.len() < start + 2 {
        return Err(LadderError::Calendar);
    }
    let coupon_at = |index: usize, remaining: u32| -> Result<f64, BondError> {
        match original_term {
            Some(term) => history[index - (term - remaining) as usize]
                .curve
                .par_coupon(term),
            None => history[index].curve.par_coupon(remaining),
        }
    };
    let count = spec.max_months - spec.min_months;
    let opening = &history[start].curve;
    let mut book = Vec::new();
    for months in spec.min_months + 1..=spec.max_months {
        let coupon = coupon_at(start, months)?;
        let price = opening.dirty_price(months, coupon)?;
        book.push(Holding::new(
            months,
            coupon,
            1. / count as f64 / price,
            price,
            accrue,
        )?);
    }
    let mut result = Vec::new();
    for (i, pair) in history[start..].windows(2).enumerate() {
        let before = value(&book, &pair[0].curve)?;
        let opening_carrying = book.iter().map(Holding::carrying_value).sum::<f64>();
        let curve = &pair[1].curve;
        let mut coupons = 0.;
        let mut interest = 0.;
        let mut realized = 0.;
        for holding in &mut book {
            if let Some(lots) = &mut holding.accrual {
                for lot in lots {
                    interest += lot.face * lot.book.accrue_month()?.interest;
                }
            }
            holding.months -= 1;
            if holding.months % 6 == 0 {
                coupons += holding.face * holding.coupon / 2.;
            }
        }
        let assets = value(&book, curve)?;
        // Rolling exchanges equal-value assets; it cannot create a return.
        for holding in &mut book {
            if holding.months == spec.min_months {
                let proceeds = holding.face * curve.dirty_price(holding.months, holding.coupon)?;
                if accrue {
                    realized += proceeds - holding.carrying_value();
                }
                let coupon = coupon_at(start + i + 1, spec.max_months)?;
                let price = curve.dirty_price(spec.max_months, coupon)?;
                *holding = Holding::new(spec.max_months, coupon, proceeds / price, price, accrue)?;
            }
        }
        let fee = (assets + coupons) * spec.annual_fee / 12.;
        let distribution = (coupons - fee).max(0.);
        let asset_fee = (fee - coupons).max(0.);
        let retained = assets - asset_fee;
        let closing = retained + distribution;
        if !closing.is_finite() || !retained.is_finite() || retained <= 0. || closing <= 0. {
            return Err(LadderError::Value);
        }
        // Deduct any fee paid from assets and reinvest the distributed cash.
        // The resulting index book includes reinvestment exactly once.
        for holding in &mut book {
            let scale = closing / assets;
            let carrying = holding.carrying_value();
            if let Some(lots) = &mut holding.accrual {
                let price = curve.dirty_price(holding.months, holding.coupon)?;
                if scale > 1. {
                    lots.push(AccrualLot {
                        face: holding.face * (scale - 1.),
                        book: BondAccrual::new(holding.months, holding.coupon, price)?,
                    });
                } else if scale < 1. {
                    realized += (holding.face * price - carrying) * (1. - scale);
                    for lot in lots {
                        lot.face *= scale;
                    }
                }
            }
            holding.face *= closing / assets;
        }
        let after = value(&book, curve)?;
        if (after - closing).abs() > 1e-10 * closing.max(1.) {
            return Err(LadderError::Value);
        }
        let closing_carrying = book.iter().map(Holding::carrying_value).sum::<f64>();
        // Coupons exchange accrued book value for cash; they are not a second
        // source of income. Reinvestments enter at current cost. With all cash
        // reinvested, book growth equals earned interest + realized gains - fees.
        if accrue
            && (closing_carrying - opening_carrying - interest - realized + fee).abs()
                > 1e-10 * after.max(1.)
        {
            return Err(LadderError::Value);
        }
        result.push(LadderMonth {
            month: pair[1].month,
            nominal_total_return: closing / before - 1.,
            ex_distribution_return: retained / before - 1.,
            distribution_yield: distribution / before,
            gross_coupon_yield: coupons / before,
            expense_yield: fee / before,
            initialization_period: i < count as usize,
            accrual: accrue.then(|| LadderAccrual {
                interest_yield: interest / before,
                realized_gain_yield: realized / before,
                carrying_value_fraction: closing_carrying / after,
            }),
        });
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn history(yields: &[f64]) -> Vec<MonthlyCurve> {
        let mut m = YearMonth::new(2000, 1).unwrap();
        yields
            .iter()
            .map(|y| {
                let result = MonthlyCurve {
                    month: m,
                    observed_on: NaiveDate::from_ymd_opt(m.year(), m.month(), 28).unwrap(),
                    curve: DiscountCurve::from_par_yields(&BTreeMap::from([(12, *y), (36, *y)]))
                        .unwrap(),
                };
                m = m.next();
                result
            })
            .collect()
    }
    fn spec(fee: f64) -> LadderSpec {
        LadderSpec {
            min_months: 12,
            max_months: 36,
            annual_fee: fee,
        }
    }

    #[test]
    fn fund_distributes_earned_income_without_adding_returns_or_coupon_income_twice() {
        let curves = long_history(&[0.01; 100]);
        for fee in [0., 0.012] {
            let original = historical_accrual_ladder(&curves, spec(fee), Some(60)).unwrap();
            let fund = historical_income_fund(&curves, spec(fee), Some(60)).unwrap();
            for (bond, fund) in original.iter().zip(&fund) {
                let income = bond.accrual.as_ref().unwrap().interest_yield - bond.expense_yield;
                assert_eq!(fund.nominal_total_return, bond.nominal_total_return);
                assert_eq!(fund.net_investment_income_yield, income);
                assert_eq!(fund.distribution_yield, income.max(0.));
                assert!(
                    (fund.ex_distribution_return + fund.distribution_yield
                        - fund.nominal_total_return)
                        .abs()
                        < 1e-15
                );
                assert_eq!(fund.initialization_period, bond.initialization_period);
            }
            if fee > 0. {
                assert!(fund.iter().all(|r| r.distribution_yield == 0.));
            }
        }
    }

    #[test]
    fn earned_distribution_tracks_acquisition_yield_not_seasoned_coupon() {
        let mut rates = vec![0.06; 60];
        rates.extend(vec![0.01; 60]);
        let curves = long_history(&rates);
        let coupons = historical_accrual_ladder(&curves, spec(0.), Some(60)).unwrap();
        let fund = historical_income_fund(&curves, spec(0.), Some(60)).unwrap();
        assert!(
            coupons
                .iter()
                .zip(&fund)
                .any(|(c, f)| (c.distribution_yield - f.distribution_yield).abs() > 0.0001)
        );
        for (c, f) in coupons.iter().zip(&fund) {
            assert_eq!(c.nominal_total_return, f.nominal_total_return);
            assert_eq!(
                c.accrual.as_ref().unwrap().realized_gain_yield,
                f.economic_realized_gain_yield
            );
        }
    }
    #[test]
    fn flat_curve_earns_its_discount_carry_and_expenses_are_not_paid_twice() {
        let curves = history(&[0.06; 61]);
        let gross = historical_ladder(&curves, spec(0.)).unwrap();
        let net = historical_ladder(&curves, spec(0.012)).unwrap();
        let expected = 1.03_f64.powf(1. / 6.);
        for (g, n) in gross.iter().zip(&net) {
            assert!((1. + g.nominal_total_return - expected).abs() < 1e-12);
            assert!((1. + n.nominal_total_return - expected * 0.999).abs() < 1e-12);
            assert!(
                (n.nominal_total_return - n.ex_distribution_return - n.distribution_yield).abs()
                    < 1e-12
            );
            assert!((n.gross_coupon_yield - n.expense_yield - n.distribution_yield).abs() < 1e-12);
            assert!(
                ((1. + n.nominal_total_return) * n.distribution_fraction() - n.distribution_yield)
                    .abs()
                    < 1e-12
            );
        }
        assert_eq!(gross.iter().filter(|r| r.initialization_period).count(), 24);
    }
    #[test]
    fn rising_rates_create_price_losses_while_existing_coupons_continue() {
        let steady = historical_ladder(&history(&[0.02, 0.02]), spec(0.)).unwrap();
        let shock = historical_ladder(&history(&[0.02, 0.08]), spec(0.)).unwrap();
        assert!(shock[0].nominal_total_return < -0.08);
        assert!(shock[0].distribution_yield > 0.);
        assert_eq!(steady[0].gross_coupon_yield, shock[0].gross_coupon_yield);
        let fee_from_assets = historical_ladder(&history(&[0., 0.]), spec(0.012)).unwrap();
        assert_eq!(fee_from_assets[0].distribution_yield, 0.);
        assert!((fee_from_assets[0].nominal_total_return + 0.001).abs() < 1e-12);
    }
    #[test]
    fn history_rejects_gaps_stale_endpoints_and_partial_final_month() {
        let row = |year, month, day| DailyParYields {
            date: NaiveDate::from_ymd_opt(year, month, day).unwrap(),
            par_yields: BTreeMap::from([(12, 0.03), (36, 0.04)]),
        };
        let rows = [row(2020, 1, 31), row(2020, 2, 28), row(2020, 3, 2)];
        let curves = month_end_curves(&rows).unwrap();
        assert_eq!(curves.len(), 2);
        assert_eq!(curves[1].month, YearMonth::new(2020, 2).unwrap());
        assert!(month_end_curves(&[row(2020, 1, 15), row(2020, 2, 28), row(2020, 3, 2)]).is_err());
        assert!(month_end_curves(&[row(2020, 1, 31), row(2020, 3, 31), row(2020, 4, 2)]).is_err());
        let mut curves = history(&[0.03; 3]);
        curves.remove(1);
        assert!(historical_ladder(&curves, spec(0.)).is_err());
        assert!(historical_ladder(&history(&[0.03; 3]), spec(f64::NAN)).is_err());
    }

    fn long_history(yields: &[f64]) -> Vec<MonthlyCurve> {
        let mut rows = history(yields);
        for (row, yield_) in rows.iter_mut().zip(yields) {
            row.curve = DiscountCurve::from_par_yields(&BTreeMap::from([
                (12, *yield_),
                (36, *yield_),
                (120, *yield_),
            ]))
            .unwrap();
        }
        rows
    }

    #[test]
    fn seasoned_high_coupons_do_not_manufacture_excess_total_return() {
        let mut yields = vec![0.06; 36];
        yields.extend([0.01; 80]);
        let curves = long_history(&yields);
        let seasoned = historical_vintage_ladder(&curves, spec(0.), 60).unwrap();
        // The first book uses coupons issued 24..47 months before its opening.
        // All those issues have 6% coupons; their current curve yields only 1%.
        let fresh = historical_ladder(&curves[47..], spec(0.)).unwrap();
        assert_eq!(seasoned[0].month, fresh[0].month);
        assert!(seasoned[0].gross_coupon_yield > 4. * fresh[0].gross_coupon_yield);
        assert!(seasoned[0].ex_distribution_return < 0.);
        let carry = 1.005_f64.powf(1. / 6.) - 1.;
        for (s, f) in seasoned.iter().zip(&fresh) {
            assert!((s.nominal_total_return - carry).abs() < 1e-12);
            assert!((s.nominal_total_return - f.nominal_total_return).abs() < 1e-12);
            assert!(
                (s.ex_distribution_return + s.distribution_yield - s.nominal_total_return).abs()
                    < 1e-12
            );
        }
    }

    #[test]
    fn vintage_uses_only_past_curves_and_shorter_issues_enter_at_original_term() {
        let curves = long_history(&[0.04; 160]);
        for (term, lookback, count) in [(24, 11, 12), (36, 23, 24), (120, 107, 24)] {
            let short = historical_vintage_ladder(&curves[..145], spec(0.012), term).unwrap();
            let mut extended = curves.clone();
            for row in &mut extended[145..] {
                row.curve = long_history(&[0.20])[0].curve.clone();
            }
            let long = historical_vintage_ladder(&extended, spec(0.012), term).unwrap();
            assert_eq!(short[0].month, curves[lookback + 1].month);
            assert_eq!(
                short.iter().filter(|r| r.initialization_period).count(),
                count
            );
            assert_eq!(
                serde_json::to_value(&short).unwrap(),
                serde_json::to_value(&long[..short.len()]).unwrap()
            );
            for row in short {
                let expected = 1.02_f64.powf(1. / 6.) * 0.999 - 1.;
                assert!((row.nominal_total_return - expected).abs() < 1e-12);
            }
        }
    }

    #[test]
    fn vintage_rejects_missing_lookback_and_unsupported_original_terms() {
        let curves = long_history(&[0.04; 160]);
        for term in [0, 12, 25, 366] {
            assert!(historical_vintage_ladder(&curves, spec(0.), term).is_err());
        }
        assert!(historical_vintage_ladder(&curves[..108], spec(0.), 120).is_err());
        assert!(historical_vintage_ladder(&history(&[0.04; 160]), spec(0.), 120).is_err());
    }

    #[test]
    fn accrual_book_tracks_earned_income_instead_of_premium_coupon_receipts() {
        let mut yields = vec![0.06; 36];
        yields.extend([0.01; 80]);
        let curves = long_history(&yields);
        let rows = historical_accrual_ladder(&curves, spec(0.), Some(60)).unwrap();
        for row in rows {
            let accrual = row.accrual.unwrap();
            assert!((accrual.interest_yield - row.nominal_total_return).abs() < 1e-11);
            assert!(accrual.realized_gain_yield.abs() < 1e-11);
            assert!((accrual.carrying_value_fraction - 1.).abs() < 1e-11);
        }
    }

    #[test]
    fn acquisition_accounting_preserves_returns_through_reinvestment_rate_shocks_and_fees() {
        let mut yields = vec![0.; 120];
        yields.extend([0.08; 60]);
        yields.extend([0.01; 60]);
        let curves = long_history(&yields);
        for term in [None, Some(24), Some(120)] {
            for fee in [0., 0.012] {
                let original = run_ladder(&curves, spec(fee), term, false).unwrap();
                let measured = historical_accrual_ladder(&curves, spec(fee), term).unwrap();
                let mut saw_realized = false;
                for (o, mut m) in original.iter().zip(measured) {
                    let a = m.accrual.take().unwrap();
                    saw_realized |= a.realized_gain_yield.abs() > 1e-5;
                    assert!(a.interest_yield.is_finite());
                    assert!(a.carrying_value_fraction > 0.);
                    assert_eq!(
                        serde_json::to_value(o).unwrap(),
                        serde_json::to_value(m).unwrap()
                    );
                }
                assert!(saw_realized);
            }
        }
    }
}
