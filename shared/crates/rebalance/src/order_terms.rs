//! Limit prices and the cash test for staged order export.
use std::collections::BTreeMap;

use portfolio::units::round_cents;
use rust_decimal::Decimal;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{
    costs::{commission, spread},
    verify::{AMOUNT_LIMIT, SHARE_LIMIT},
};

// One grouped sale can include all the source lots admitted by review.
const SOURCE_LOT_LIMIT: Decimal = Decimal::from_parts(10_000, 0, 0, false, 0);
const OUT_OF_RANGE: &str = "buy fitting amount exceeds the supported range";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sale {
    value: Decimal,
    shares: Decimal,
}

pub(crate) fn order_limit(mark: Decimal, buffer: Decimal) -> Decimal {
    let mut limit = round_cents(mark * (Decimal::ONE + buffer));
    limit.rescale(2);
    limit
}

impl Sale {
    fn valid(&self) -> bool {
        (Decimal::ZERO..=AMOUNT_LIMIT * SOURCE_LOT_LIMIT).contains(&self.value)
            && self.shares > Decimal::ZERO
            && self.shares <= SHARE_LIMIT * SOURCE_LOT_LIMIT
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExportBuy {
    shares: u64,
    dollars: Decimal,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct ExportOrderTerms {
    sales: BTreeMap<String, Sale>,
    buys: Vec<ExportBuy>,
    reported_usd: Option<Decimal>,
    settled_usd: Option<Decimal>,
    reserve: Decimal,
    limit_buffer: Decimal,
    minimum: Decimal,
    commission: Decimal,
    spread: Decimal,
}

impl ExportOrderTerms {
    pub(crate) fn run(self) -> Result<Value, String> {
        let money = |v| (Decimal::ZERO..=AMOUNT_LIMIT).contains(&v);
        if !money(self.reserve)
            || !money(self.minimum)
            || !money(self.commission)
            || !(Decimal::ZERO..=Decimal::ONE).contains(&self.spread)
            || !(Decimal::ZERO..=Decimal::ONE).contains(&self.limit_buffer)
            || self.reported_usd.is_some_and(|v| !money(v.abs()))
            || self.settled_usd.is_some_and(|v| !money(v.abs()))
            || self.sales.values().any(|sale| !sale.valid())
            || self.buys.iter().any(|buy| {
                let shares = Decimal::from(buy.shares);
                !money(buy.dollars) || shares.is_zero() || shares > SHARE_LIMIT
            })
        {
            return Err("invalid price, quantity or fee inputs for staged order export".into());
        }
        let mut sale_limits = BTreeMap::new();
        for (symbol, sale) in self.sales {
            let mark = sale.value.checked_div(sale.shares).ok_or(OUT_OF_RANGE)?;
            if mark > AMOUNT_LIMIT {
                return Err(OUT_OF_RANGE.into());
            }
            let limit = order_limit(mark, -self.limit_buffer);
            if limit <= Decimal::ZERO {
                return Err(format!("sell limit rounds to zero for {symbol}"));
            }
            sale_limits.insert(symbol, limit);
        }
        let available = self
            .reported_usd
            .unwrap_or_default()
            .min(self.settled_usd.unwrap_or_default())
            .max(Decimal::ZERO);
        let budget = (available - self.reserve).max(Decimal::ZERO);
        let required = self.buys.iter().try_fold(Decimal::ZERO, |total, buy| {
            let fees = commission(self.minimum, self.commission, Decimal::from(buy.shares))
                + spread(self.spread, buy.dollars);
            total.checked_add(buy.dollars + fees).ok_or(OUT_OF_RANGE)
        })?;
        Ok(
            json!({"sale_limits": sale_limits, "available_usd": available, "include_buys": required <= budget}),
        )
    }
}
