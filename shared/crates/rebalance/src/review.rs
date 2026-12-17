//! Before proposing trades, apply the household band and account limits.
//! The caller identifies the accounts eligible to exchange, in priority order.
//! These are internal transfers, never spendable cash in the brokerage account.
mod check_in;
use super::verify::AMOUNT_LIMIT;
use portfolio::{band::Band, units::round_cents};
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum Review {
    CheckIn(Box<check_in::Observation>),
    Cashflow(super::review_schedule::Schedule),
    Sales(super::review_orders::Sales),
    Income(super::review_orders::Income),
    Band {
        weight: Decimal,
        target: Decimal,
        band: Band<Decimal>,
    },
    Exchange {
        total: Decimal,
        equity: Decimal,
        band: Band<Decimal>,
        target: Decimal,
        buy_capacity: Vec<Decimal>,
        sell_capacity: Vec<Decimal>,
    },
    Funding {
        floor: Decimal,
        index: Decimal,
        projected: Decimal,
        available: Decimal,
    },
    Draw {
        requested: Decimal,
        balances: Vec<Decimal>,
    },
    Residual {
        total: Decimal,
        target: Decimal,
        outside_equity: Decimal,
        managed: Decimal,
        mix: BTreeMap<String, Decimal>,
    },
}

// The report uses 28 significant digits, half-even. Do not pad exact amounts.
pub(super) fn report_precision(value: Decimal) -> Result<Decimal, String> {
    if value.mantissa().abs() >= 10_i128.pow(28) {
        value
            .round_sf(28)
            .ok_or_else(|| "Report exceeds decimal limits".into())
    } else {
        Ok(value)
    }
}

fn amount(v: Decimal) -> bool {
    (Decimal::ZERO..=AMOUNT_LIMIT).contains(&v)
}
fn fraction(v: Decimal) -> bool {
    (Decimal::ZERO..=Decimal::ONE).contains(&v)
}

fn review_band(
    weight: Decimal,
    target: Decimal,
    b: Band<Decimal>,
) -> Result<Option<Decimal>, String> {
    if !(fraction(weight)
        && fraction(b.lower_trigger)
        && fraction(b.upper_trigger)
        && b.lower_trigger < b.lower_destination
        && b.lower_destination < target
        && target < b.upper_destination
        && b.upper_destination < b.upper_trigger)
    {
        return Err("Invalid equity band, target or destinations".into());
    }
    Ok(b.destination(weight))
}

fn draw(mut remaining: Decimal, balances: Vec<Decimal>) -> (Vec<Decimal>, Decimal) {
    let shifts = balances
        .into_iter()
        .map(|available| {
            let shift = remaining.min(available);
            remaining -= shift;
            shift
        })
        .collect();
    (shifts, remaining)
}

impl Review {
    pub(crate) fn run(self) -> Result<Value, String> {
        match self {
            Self::CheckIn(day) => day.report(),
            Self::Cashflow(schedule) => schedule.fund(),
            Self::Sales(sales) => sales.aggregate(),
            Self::Income(income) => income.project(),
            Self::Band {
                weight,
                target,
                band,
            } => {
                let destination = review_band(weight, target, band)?;
                let low = band.lower_trigger;
                let high = band.upper_trigger;
                let mut ranges = json!({"band":[low,high]});
                if let Some(pivot) = destination {
                    let below = weight < low;
                    let (left, right) = ([low, pivot], [pivot, high]);
                    ranges["edge"] = json!(if below { left } else { right });
                    ranges["interior"] = json!(if below { right } else { left });
                }
                Ok(ranges)
            }
            Self::Exchange {
                total,
                equity,
                band,
                target,
                buy_capacity,
                sell_capacity,
            } => {
                if !amount(total) || total.is_zero() || !amount(equity) || equity > total {
                    return Err("Inconsistent household equity and total".into());
                }
                let weight = equity / total;
                let Some(destination) = review_band(weight, target, band)? else {
                    return Ok(json!({"weight":weight}));
                };
                let buying = weight < destination;
                let (balances, limit) = if buying {
                    (buy_capacity, total - equity)
                } else {
                    (sell_capacity, equity)
                };
                if balances.len() > 10_000
                    || !balances.iter().copied().all(amount)
                    || balances.iter().sum::<Decimal>() > limit
                {
                    return Err("Eligible exchange amounts exceed the household holdings".into());
                }
                let (shifts, left) = draw((destination * total - equity).abs(), balances);
                Ok(
                    json!({"buy_equity":buying,"destination":destination,"shifts":shifts,"unfilled":left}),
                )
            }
            Self::Funding {
                floor,
                index,
                projected,
                available,
            } => {
                if !amount(floor)
                    || !amount(index)
                    || index.is_zero()
                    || !amount(projected.abs())
                    || !amount(available)
                {
                    return Err("Invalid cash forecast or reserve".into());
                }
                let threshold = floor * index;
                let need = (threshold - projected).max(Decimal::ZERO);
                let sale = need.min(available);
                Ok(json!({"floor":threshold,"sale":sale,"remaining":need-sale}))
            }
            Self::Draw {
                requested,
                balances,
            } => {
                if !amount(requested) || !balances.iter().copied().all(amount) {
                    return Err("Invalid exchange holdings".into());
                }
                let rounded = balances.into_iter().map(round_cents).collect();
                let (shifts, left) = draw(round_cents(requested), rounded);
                if !left.is_zero() {
                    return Err("Exchange exceeds eligible balances".into());
                }
                Ok(json!(shifts))
            }
            Self::Residual {
                total,
                target,
                outside_equity,
                managed,
                mix,
            } => {
                if !fraction(target)
                    || !amount(total)
                    || !amount(outside_equity)
                    || !amount(managed)
                    || managed.is_zero()
                    || managed > total
                    || outside_equity > total - managed
                    || mix.contains_key("Bonds")
                    || !mix.values().copied().all(fraction)
                    || mix.values().sum::<Decimal>() != Decimal::ONE
                {
                    return Err("Invalid outside equity or benchmark weights".into());
                }
                let needed = total * target - outside_equity;
                if needed < Decimal::ZERO || needed > managed {
                    return Err("Target is unreachable inside the managed account".into());
                }
                let weight = needed / managed;
                let mut allocation = mix;
                for share in allocation.values_mut() {
                    *share *= weight;
                }
                allocation.insert("Bonds".into(), Decimal::ONE - weight);
                Ok(json!(allocation))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn review(v: Value) -> Result<Value, String> {
        serde_json::from_value::<Review>(v).unwrap().run()
    }
    #[test]
    fn trigger_ranges_and_draw_share_the_destination() {
        let band = json!({"lower_trigger":"0.4","lower_destination":"0.45","upper_destination":"0.55","upper_trigger":"0.6"});
        let bounds =
            review(json!({"kind":"band","weight":"0.70","target":"0.5","band":band})).unwrap();
        assert_eq!(bounds["edge"], json!(["0.55", "0.6"]));
        let mut r = json!({"kind":"exchange","equity":70,"total":100,"target":"0.5","band":band,"buy_capacity":[4],"sell_capacity":[1,8]});
        let sold = review(r.clone()).unwrap();
        assert_eq!(sold["destination"], bounds["edge"][0]);
        assert_eq!(sold["shifts"], json!(["1", "8"]));
        assert_eq!(sold["unfilled"], "6.00");
        r["equity"] = json!(40);
        assert_eq!(review(r.clone()).unwrap(), json!({"weight":"0.40"}));
        r["equity"] = json!(30);
        assert_eq!(review(r.clone()).unwrap()["shifts"], json!(["4"]));
        r["buy_capacity"] = json!([71]);
        assert!(review(r).is_err());
    }
    #[test]
    fn residual_weight_and_cash_shortfall_are_separate() {
        let result=review(json!({"kind":"residual","total":200,"managed":100,"target":"0.6","outside_equity":50,"mix":{"Global":"1"}})).unwrap();
        assert_eq!(
            result["Global"]
                .as_str()
                .unwrap()
                .parse::<Decimal>()
                .unwrap(),
            Decimal::new(7, 1)
        );
        let result = review(
            json!({"kind":"funding","index":"1.1","floor":30,"projected":-3,"available":15}),
        )
        .unwrap();
        assert_eq!(result["remaining"], "21.0");
        assert_eq!(
            review(json!({"kind":"draw","requested":"1.015","balances":["0.995",5]})).unwrap(),
            json!(["1", "0.02"])
        );
    }
}
