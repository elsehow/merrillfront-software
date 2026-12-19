//! The annual income estimate.
use super::review::report_precision;
use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

const LIMIT: &str = "Income summary exceeds decimal limits";

fn accumulate(total: &mut Decimal, amount: Decimal) -> Result<(), String> {
    *total = total.checked_add(amount).ok_or(LIMIT)?;
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Income {
    as_of: NaiveDate,
    exported: Option<NaiveDate>,
    interest: Decimal,
    holdings: Vec<(String, Decimal)>,
    rates: BTreeMap<String, Decimal>,
    payments: Vec<(String, NaiveDate, Decimal, String)>,
}

#[derive(Default)]
struct Dividends {
    shares: Decimal,
    paid: Decimal,
    qualified: Decimal,
    capital: Decimal,
    unknown: Decimal,
}

fn prorate(amount: Decimal, part: Decimal, whole: Decimal) -> Result<Decimal, String> {
    amount
        .checked_mul(part)
        .and_then(|v| v.checked_div(whole))
        .ok_or_else(|| LIMIT.into())
}

impl Income {
    pub(crate) fn project(self) -> Result<Value, String> {
        let elapsed = Decimal::from(self.as_of.ordinal());
        let days = Decimal::from(if self.as_of.leap_year() { 366 } else { 365 });
        let current = |day: NaiveDate| day.year() == self.as_of.year() && day <= self.as_of;
        let mut symbols = BTreeMap::<_, Dividends>::new();
        for (symbol, shares) in self.holdings {
            accumulate(&mut symbols.entry(symbol).or_default().shares, shares)?;
        }
        for (symbol, day, amount, character) in self.payments {
            if !current(day) || character == "return_of_capital" {
                continue;
            }
            let d = symbols.entry(symbol).or_default();
            accumulate(&mut d.paid, amount)?;
            match character.as_str() {
                "qualified" => accumulate(&mut d.qualified, amount)?,
                "capital_gain" => accumulate(&mut d.capital, amount)?,
                "unknown" => accumulate(&mut d.unknown, amount)?,
                _ => {}
            }
        }

        let mut total = Decimal::ZERO;
        let mut projected = Decimal::ZERO;
        let mut qualified = Decimal::ZERO;
        let mut capital = Decimal::ZERO;
        let mut unknown = Decimal::ZERO;
        for (symbol, d) in symbols {
            accumulate(&mut total, d.paid)?;
            let mut estimate = d.paid.max(Decimal::ZERO);
            if d.shares > Decimal::ZERO {
                let future = match self.rates.get(&symbol) {
                    Some(rate) if !rate.is_zero() => prorate(
                        rate.checked_mul(d.shares).ok_or(LIMIT)?,
                        days - elapsed,
                        days,
                    )?,
                    _ => prorate(estimate, days - elapsed, elapsed)?,
                };
                accumulate(&mut estimate, future)?;
                estimate = report_precision(estimate)?;
            }
            accumulate(&mut projected, estimate)?;
            // Only observed payments can establish the projected character.
            if d.paid > Decimal::ZERO {
                accumulate(&mut qualified, prorate(estimate, d.qualified, d.paid)?)?;
                accumulate(&mut capital, prorate(estimate, d.capital, d.paid)?)?;
                accumulate(&mut unknown, prorate(estimate, d.unknown, d.paid)?)?;
            } else {
                accumulate(&mut unknown, estimate)?;
            }
        }
        for result in [&mut projected, &mut qualified, &mut capital, &mut unknown] {
            *result = report_precision(*result)?;
        }
        let interest = if self.exported.is_some_and(current) {
            self.interest
        } else {
            Decimal::ZERO
        };
        Ok(
            json!({"ytd_total":total,"projected_eoy":projected,"projected_qualified":qualified,
            "projected_capital_gains":capital,"unclassified":unknown,"broker_interest_ytd":interest}),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_payments_closed_positions_and_leap_year() {
        let income:Income=serde_json::from_value(json!({
            "as_of":"2032-07-01","exported":"2032-07-02","interest":"15",
            "holdings":[["Y","1"],["Y","2"],["Z","1"]],"rates":{"Y":"8"},
            "payments":[["X","2032-01-01","4","capital_gain"],["X","2032-02-01","-1","capital_gain"],
                ["Z","2032-07-01","5","qualified"],["Z","2032-07-02","1","qualified"],
                ["Z","2031-12-31","20","unknown"],["Z","2032-02-29","30","return_of_capital"]]})).unwrap();
        let r = income.project().unwrap();
        for (k, v) in [
            ("ytd_total", 8),
            ("projected_eoy", 25),
            ("projected_qualified", 10),
            ("projected_capital_gains", 3),
            ("unclassified", 12),
            ("broker_interest_ytd", 0),
        ] {
            assert_eq!(
                serde_json::from_value::<Decimal>(r[k].clone()).unwrap(),
                Decimal::from(v),
                "{k}"
            );
        }
    }
}
