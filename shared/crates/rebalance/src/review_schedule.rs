//! Convert a dated schedule to one exact unit, then fund it through the book.
use super::verify::AMOUNT_LIMIT;
use chrono::NaiveDate;
use portfolio::units::common_weights;
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Schedule {
    as_of: NaiveDate,
    // None includes all future events. The planning horizon uses 30-day months.
    horizon_months: Option<u32>,
    cash: Decimal,
    minimum: Decimal,
    inflows: Vec<(NaiveDate, Decimal)>,
    outflows: Vec<(NaiveDate, Decimal)>,
}

impl Schedule {
    pub(crate) fn fund(self) -> Result<Value, String> {
        let valid = |v| (Decimal::ZERO..=AMOUNT_LIMIT).contains(&v);
        if !valid(self.minimum) || !valid(self.cash.abs()) {
            return Err("Invalid opening cash or reserve".into());
        }
        let mut events = Vec::new();
        for (inflow, flows) in [(true, self.inflows), (false, self.outflows)] {
            for (day, amount) in flows {
                let elapsed = (day - self.as_of).num_days();
                if elapsed < 0
                    || self
                        .horizon_months
                        .is_some_and(|m| elapsed > 30 * i64::from(m))
                {
                    continue;
                }
                if !valid(amount) {
                    return Err("Invalid scheduled cash amount".into());
                }
                // Income first, then larger bills first, preserving the dated sale sequence.
                events.push((day, !inflow, if inflow { amount } else { -amount }));
            }
        }
        events.sort_unstable();
        let opening = (self.cash - self.minimum).max(Decimal::ZERO);
        let amounts: Vec<_> = std::iter::once(opening)
            .chain(events.iter().map(|(_, _, amount)| amount.abs()))
            .collect();
        let scale = amounts.iter().map(Decimal::scale).max().unwrap_or(0);
        const LIMIT: &str = "Cash schedule exceeds exact book capacity";
        let units = common_weights(&amounts).ok_or(LIMIT)?;
        let schedule: Vec<_> = events
            .iter()
            .zip(&units[1..])
            .map(|((_, payment, _), &value)| (!payment, value))
            .collect();
        let sales = books::broker_cash::cashflow_reserve(units[0], &schedule).ok_or(LIMIT)?;
        let dollars = |v: u128| {
            Decimal::try_from_i128_with_scale(i128::try_from(v).map_err(|_| LIMIT)?, scale)
                .map_err(|_| LIMIT)
        };
        let mut dated = Vec::new();
        let mut total = 0u128;
        for ((day, _, _), sold) in events.into_iter().zip(sales) {
            if sold > 0 {
                total = total.checked_add(sold).ok_or(LIMIT)?;
                dated.push((day, dollars(sold)?));
            }
        }
        Ok(json!({"total":dollars(total)?, "sales":dated}))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn horizon_and_settlement_order() {
        let mut case = json!({
            "cash":"1.75", "minimum":"1.25", "as_of":"2032-01-01","horizon_months":1,
            "inflows":[["2032-01-01",2],["2032-01-30",7]],
            "outflows":[["2031-12-31",100],["2032-01-01",1],["2032-01-01",3],
                ["2032-01-31","7.125"],["2032-02-01",10]]
        });
        let run = |input| serde_json::from_value::<Schedule>(input).unwrap().fund();
        let result = run(case.clone()).unwrap();
        assert_eq!(
            result,
            json!({"total":"1.625","sales":[["2032-01-01","0.500"],["2032-01-01","1.000"],["2032-01-31","0.125"]]})
        );
        case["horizon_months"] = Value::Null;
        assert_eq!(run(case.clone()).unwrap()["total"], "11.625");
        case["inflows"][0][1] = json!(-1);
        assert!(run(case).is_err());
    }

    #[test]
    fn reserve_is_the_worst_prefix_deficit() {
        for code in 0..4096 {
            let mut events = Vec::new();
            let mut balance = 2i32;
            let mut low = 0;
            let mut needed = Vec::new();
            for i in 0..6 {
                let value = [-5, -2, 1, 4][(code >> (2 * i)) & 3];
                balance += value;
                let next = low.min(balance);
                needed.push((low - next) as u128);
                low = next;
                events.push((value > 0, value.unsigned_abs() as u128));
            }
            assert_eq!(
                books::broker_cash::cashflow_reserve(2, &events).unwrap(),
                needed
            );
        }
        assert!(books::broker_cash::cashflow_reserve(u128::MAX, &[(true, 1)]).is_none());
    }
}
