//! Summaries for the order fitter, export and annual income estimate.
use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const LIMIT: &str = "Order or income summary exceeds decimal limits";

fn accumulate(total: &mut Decimal, amount: Decimal) -> Result<(), String> {
    *total = total.checked_add(amount).ok_or(LIMIT)?;
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Sales {
    lots: Vec<(String, Decimal, Option<NaiveDate>)>,
    sells: Vec<Sale>,
    bought: BTreeSet<String>,
    equivalents: BTreeMap<String, Vec<String>>,
    as_of: Option<NaiveDate>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sale {
    symbol: String,
    lot_idx: usize,
    quantity: Decimal,
    market_value: f64,
    pnl: f64,
}

#[derive(Default)]
struct Position {
    opening: Decimal,
    sold: Decimal,
    value: f64,
    pnl: f64,
    recent_loss: bool,
}

impl Sales {
    pub(crate) fn aggregate(self) -> Result<Value, String> {
        let mut positions = BTreeMap::<_, Position>::new();
        for (symbol, quantity, _) in &self.lots {
            accumulate(&mut positions.entry(symbol).or_default().opening, *quantity)?;
        }
        // Keep first sale order in the export, including interleaved symbols.
        let mut symbols = Vec::new();
        let mut sold_by_lot = vec![Decimal::ZERO; self.lots.len()];
        for sale in &self.sells {
            let Some((symbol, shares, opened)) = self.lots.get(sale.lot_idx) else {
                return Err("Missing source lot for sale".into());
            };
            // Legacy whole-lot orders have a zero quantity. The action label
            // alone cannot establish that the entire position was sold.
            let quantity = if sale.quantity.is_zero() {
                *shares
            } else {
                sale.quantity
            };
            accumulate(&mut sold_by_lot[sale.lot_idx], quantity)?;
            if symbol != &sale.symbol
                || quantity <= Decimal::ZERO
                || sold_by_lot[sale.lot_idx] > *shares
            {
                return Err("Sale does not match source lot".into());
            }
            let p = positions.get_mut(symbol).ok_or("Missing source position")?;
            if p.sold.is_zero() {
                symbols.push(symbol);
            }
            accumulate(&mut p.sold, quantity)?;
            p.value += sale.market_value;
            p.pnl += sale.pnl;
            if !p.value.is_finite() || !p.pnl.is_finite() {
                return Err(LIMIT.into());
            }
            if let (Some(day), Some(open)) = (self.as_of, opened) {
                p.recent_loss |= sale.pnl < 0. && (day - *open).num_days() <= 30;
            }
        }
        let mut rows = Vec::new();
        for symbol in symbols {
            let p = &positions[symbol];
            let mut warnings = Vec::new();
            if p.pnl < 0.
                && self.equivalents.get(symbol).is_some_and(|targets| {
                    targets.iter().any(|target| self.bought.contains(target))
                })
            {
                warnings.push("ibkr_equivalent_swap");
            }
            if p.recent_loss {
                warnings.push("recent_lot_30d");
            }
            rows.push(json!([
                symbol,
                p.sold,
                p.value,
                p.pnl,
                p.sold == p.opening,
                warnings
            ]));
        }
        Ok(Value::Array(rows))
    }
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

// The report uses 28 significant digits, half-even. Do not pad exact amounts.
fn report_precision(value: Decimal) -> Result<Decimal, String> {
    if value.mantissa().abs() >= 10_i128.pow(28) {
        value.round_sf(28).ok_or_else(|| LIMIT.into())
    } else {
        Ok(value)
    }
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
    fn sale() -> Value {
        json!({"lots":[["X","1","2030-04-01"],["X","1",null]],
            "sells":[{"symbol":"X","lot_idx":0,"quantity":"0","market_value":15.0,"pnl":-1.0}],
            "as_of":"2030-05-01","bought":["Z"],"equivalents":{"X":["Z"]}})
    }

    fn aggregate(v: Value) -> Result<Value, String> {
        serde_json::from_value::<Sales>(v).unwrap().aggregate()
    }

    #[test]
    fn warnings_distinguish_individual_loss_from_net_loss() {
        let mut v = sale();
        assert_eq!(
            aggregate(v.clone()).unwrap()[0],
            json!([
                "X",
                "1",
                15.0,
                -1.0,
                false,
                ["ibkr_equivalent_swap", "recent_lot_30d"]
            ])
        );
        let second = json!({"symbol":"X","lot_idx":1,"quantity":"1","market_value":17.0,"pnl":2.0});
        v["sells"].as_array_mut().unwrap().push(second);
        assert_eq!(
            aggregate(v.clone()).unwrap()[0],
            json!(["X", "2", 32.0, 1.0, true, ["recent_lot_30d"]])
        );
        v["as_of"] = json!("2030-05-02");
        assert_eq!(aggregate(v.clone()).unwrap()[0][5], json!([]));
        v["as_of"] = Value::Null;
        v["sells"][0]["pnl"] = json!(2.0);
        assert_eq!(aggregate(v).unwrap()[0][5], json!([]));
    }

    #[test]
    fn overlapping_sales_cannot_look_like_a_full_exit() {
        let mut v = sale();
        let second = v["sells"][0].clone();
        v["sells"].as_array_mut().unwrap().push(second);
        assert!(aggregate(v).is_err());
    }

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
