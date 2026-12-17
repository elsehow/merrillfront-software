//! Fit integer purchases at rounded limits and audit their spending in decimals.
use std::collections::{BTreeMap, BTreeSet};

use portfolio::units::round_cents;
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{
    company::{Amounts, Company, Stage},
    costs::{commission, spread},
    model::{Expr, Model},
    verify::{AMOUNT_LIMIT, SHARE_LIMIT},
};

type Weights = BTreeMap<String, Decimal>;
// One grouped sale can include all the source lots admitted by review.
const SOURCE_LOT_LIMIT: Decimal = Decimal::from_parts(10_000, 0, 0, false, 0);
const OUT_OF_RANGE: &str = "buy fitting amount exceeds the supported range";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Buy {
    symbol: String,
    mark: Decimal,
    desired: Decimal,
    exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sale {
    value: Decimal,
    shares: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fees {
    minimum: Decimal,
    commission: Decimal,
    spread: Decimal,
    limit_buffer: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fit {
    buys: Vec<Buy>,
    sales: BTreeMap<String, Sale>,
    post_trade: Weights,
    anchor: Option<Weights>,
    #[serde(default)]
    limits: BTreeMap<String, [f64; 2]>,
    equity_range: Option<[f64; 2]>,
    opening_cash: Decimal,
    reserve: Decimal,
    floor: Decimal,
    fees: Fees,
    company: Option<Company>,
    seconds: f64,
}

#[derive(Serialize)]
struct Order<'a> {
    symbol: &'a str,
    shares: u64,
    limit: Decimal,
    dollars: Decimal,
}

struct Purchase<'a> {
    buy: &'a Buy,
    limit: Decimal,
    quantity: Expr,
}

fn float(v: Decimal) -> f64 {
    v.to_f64().expect("decimal fits in a finite f64")
}

fn distance(m: &mut Model, x: &Expr) -> Expr {
    let (a, b) = m.bounds(x);
    let y = m.dollars(0., a.abs().max(b.abs()));
    for sign in [-1., 1.] {
        let mut gap = y.clone();
        gap.add(x, sign);
        m.constrain(&gap, Some(0.), None);
    }
    y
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

impl Fit {
    fn available(&self) -> Result<Decimal, String> {
        let mut available = self.opening_cash - self.reserve.min(self.opening_cash);
        for sale in self.sales.values() {
            if !sale.valid() {
                return Err("invalid sale for buy fitting".into());
            }
            let fee = commission(self.fees.minimum, self.fees.commission, sale.shares)
                + spread(self.fees.spread, sale.value);
            available = available
                .checked_add(sale.value)
                .and_then(|cash| cash.checked_sub(fee))
                .ok_or(OUT_OF_RANGE)?;
        }
        if self.anchor.is_none() {
            let desired = self.buys.iter().try_fold(Decimal::ZERO, |total, buy| {
                total.checked_add(buy.desired).ok_or(OUT_OF_RANGE)
            })?;
            available = available.min(desired);
        }
        if available < Decimal::ZERO {
            return Err("sale expenses breach the cash reserve".into());
        }
        Ok(available)
    }

    fn add_buys<'a>(
        &'a self,
        model: &mut Model,
        available: Decimal,
    ) -> Result<(Vec<Purchase<'a>>, Expr), String> {
        let mut total_cost = Expr::default();
        let mut symbol_error = Expr::default();
        let limit_max_shares = |amount: Decimal, unit_price: Decimal| {
            amount
                .checked_div(unit_price)
                .map(|shares| float(shares.min(SHARE_LIMIT).floor()))
                .ok_or(OUT_OF_RANGE)
        };
        let mut purchases = Vec::with_capacity(self.buys.len());
        let mut symbols = BTreeSet::new();
        for buy in &self.buys {
            if buy.symbol.is_empty()
                || !symbols.insert(&buy.symbol)
                || buy.mark <= Decimal::ZERO
                || buy.mark > AMOUNT_LIMIT
                || buy.desired < Decimal::ZERO
                || buy
                    .exposure
                    .values()
                    .any(|w| *w < Decimal::ZERO || *w > Decimal::ONE)
            {
                return Err(format!("invalid buy or quote for {}", buy.symbol));
            }
            let limit = order_limit(buy.mark, self.fees.limit_buffer);
            if limit <= Decimal::ZERO {
                return Err(format!("buy limit rounds to zero for {}", buy.symbol));
            }
            let unit_cost = limit + spread(self.fees.spread, buy.mark);
            let mut max = limit_max_shares(available, unit_cost)?;
            let nominal = if self.anchor.is_none() {
                // A manual proposal supplies a budget per symbol. Preserve its
                // usual floor-rounded order and adjust it only when required.
                let nominal = limit_max_shares(
                    (buy.desired - self.fees.minimum).max(Decimal::ZERO),
                    limit + self.fees.commission,
                )?;
                let bond_weight = buy.exposure.get("Bonds").copied().unwrap_or_default();
                if self.floor.is_zero() || bond_weight.is_zero() {
                    max = max.min(nominal);
                }
                Some(nominal)
            } else {
                None
            };
            let quantity = model.var(0., max, true);
            let commission = float(self.fees.commission);
            let minimum = float(self.fees.minimum);
            let fee = model.dollars(0., minimum.max(max * commission));
            // Charge the minimum only to symbols with an emitted order.
            if minimum > 0. && max > 0. {
                let active = model.var(0., 1., true);
                model.constrain(&quantity.difference(&active.scaled(max)), None, Some(0.));
                model.constrain(&quantity.difference(&active), Some(0.), None);
                model.constrain(&fee.difference(&active.scaled(minimum)), Some(0.), None);
            }
            model.constrain(
                &fee.difference(&quantity.scaled(commission)),
                Some(0.),
                None,
            );
            total_cost.add(&quantity, float(unit_cost));
            total_cost.add(&fee, 1.);
            let mark = float(buy.mark);
            if let Some(nominal) = nominal {
                let loss = if max <= nominal {
                    quantity.scaled(-1.)
                } else {
                    distance(model, &quantity.plus(-nominal))
                };
                symbol_error.add(&loss, mark);
            } else {
                let dev = quantity.scaled(mark).plus(-float(buy.desired));
                symbol_error.add(&distance(model, &dev), 1.);
            }
            purchases.push(Purchase {
                buy,
                limit,
                quantity,
            });
        }
        model.constrain(&total_cost, None, Some(float(available)));
        Ok((purchases, symbol_error))
    }

    fn class_fit(
        &self,
        model: &mut Model,
        purchases: &[Purchase<'_>],
    ) -> Result<(Expr, Vec<Expr>), String> {
        let mut classes = BTreeSet::new();
        if let Some(anchor) = &self.anchor {
            classes.extend(anchor.keys().map(String::as_str));
        }
        if self.equity_range.is_some() {
            classes.extend(self.post_trade.keys().map(String::as_str));
            classes.extend(
                purchases
                    .iter()
                    .flat_map(|p| p.buy.exposure.keys().map(String::as_str)),
            );
        }
        if self.floor > Decimal::ZERO {
            classes.insert("Bonds");
        }
        let mut primary = Expr::default();
        let mut equity = Expr::default();
        let mut errors = Vec::new();
        for class in classes {
            let mut base = self.post_trade.get(class).copied().unwrap_or_default();
            let mut additions = Expr::default();
            let mut tolerance = 0_f64;
            for p in purchases {
                let weight = p.buy.exposure.get(class).copied().unwrap_or_default();
                base = base
                    .checked_sub(p.buy.desired * weight)
                    .ok_or(OUT_OF_RANGE)?;
                let amount = float(p.buy.mark * weight);
                tolerance = tolerance.max(amount);
                additions.add(&p.quantity, amount);
            }
            let post = additions.plus(float(base));
            if class != "Bonds" && class != "Cash" {
                equity.add(&post, 1.);
            }
            let floor = if class == "Bonds" {
                float(self.floor)
            } else {
                0.
            };
            if let Some(anchor) = self.anchor.as_ref().and_then(|a| a.get(class)).copied() {
                let anchor = float(anchor);
                let mut lo = floor.max(anchor - tolerance);
                let mut hi = anchor + tolerance;
                if let Some([lower, upper]) = self.limits.get(class) {
                    lo = lo.max(*lower);
                    hi = hi.min(*upper);
                }
                if lo > hi + 0.01 || floor > hi {
                    return Err(format!("infeasible rounded {class} band"));
                }
                model.constrain(&post, Some(lo.min(hi)), Some(hi));
                let dev = post.plus(-anchor);
                primary.add(&distance(model, &dev), 1.);
                errors.push(dev);
            } else if class == "Bonds" && !self.floor.is_zero() {
                model.constrain(&post, Some(floor), None);
            }
        }
        if let Some([lower, upper]) = self.equity_range {
            if lower > upper {
                return Err("invalid household equity range".into());
            }
            model.constrain(&equity, Some(lower), Some(upper));
        }
        Ok((primary, errors))
    }

    pub fn run(self) -> Result<Value, String> {
        if self.buys.is_empty()
            || self.reserve < Decimal::ZERO
            || self.floor < Decimal::ZERO
            || !(Decimal::ZERO..=AMOUNT_LIMIT).contains(&self.fees.minimum)
            || !(Decimal::ZERO..=AMOUNT_LIMIT).contains(&self.fees.commission)
            || !(Decimal::ZERO..=Decimal::ONE).contains(&self.fees.spread)
            || !(Decimal::ZERO..=Decimal::ONE).contains(&self.fees.limit_buffer)
        {
            return Err("invalid buy budget or fees".into());
        }
        let available = self.available()?;
        let mut model = Model::default();
        let (purchases, symbol_error) = self.add_buys(&mut model, available)?;
        if let Some(company) = &self.company {
            let mut deltas: Amounts = self
                .sales
                .iter()
                .map(|(s, sale)| (s.clone(), Expr::constant(-float(sale.value))))
                .collect();
            for p in &purchases {
                deltas
                    .entry(p.buy.symbol.clone())
                    .or_default()
                    .add(&p.quantity, float(p.buy.mark));
            }
            company.apply(&mut model, &deltas, Stage::Fit)?;
        }
        let (class_error, errors) = self.class_fit(&mut model, &purchases)?;
        let error = |values: &[f64]| errors.iter().map(|e| e.eval(values).abs()).sum::<f64>();
        let (objective, name) = if errors.is_empty() {
            (&symbol_error, "symbol")
        } else {
            (&class_error, "class")
        };
        let mut best = model.solve(objective, self.seconds, 0.000001)?;
        if best.verification != "verified" {
            return Err(format!("unresolved whole-share {name} fit"));
        }
        let optimum = error(&best.values);
        let mut checks = vec![best.verification.clone()];
        if !errors.is_empty() && purchases.len() > 1 {
            model.constrain(&class_error, None, Some(optimum + 1e-6));
            best = model.solve(&symbol_error, self.seconds, 0.000001)?;
            if best.verification != "verified" || error(&best.values) > optimum + 0.001 {
                return Err("unresolved whole-share symbol fit".into());
            }
            checks.push(best.verification.clone());
        }
        let mut orders = Vec::new();
        let mut required = Decimal::ZERO;
        for p in purchases {
            let shares = p.quantity.eval(&best.values) as u64;
            if shares == 0 {
                continue;
            }
            let quantity = Decimal::from(shares);
            let dollars = p.limit * quantity;
            let cost = dollars
                + commission(self.fees.minimum, self.fees.commission, quantity)
                + spread(self.fees.spread, p.buy.mark * quantity);
            required = required.checked_add(cost).ok_or(OUT_OF_RANGE)?;
            orders.push(Order {
                symbol: &p.buy.symbol,
                shares,
                limit: p.limit,
                dollars,
            });
        }
        if required > available {
            return Err("rounded buy limits and fees breach the cash reserve".into());
        }
        Ok(json!({"orders": orders, "checks": checks, "class_error": optimum}))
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
