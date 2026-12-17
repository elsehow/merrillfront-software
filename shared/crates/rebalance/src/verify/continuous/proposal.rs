//! Translate audited search decisions into a marked and funded proposal.
use super::{SHARE_LIMIT, amount, fund, pnl_with_loss_sign};
use crate::costs;
use rust_decimal::{Decimal, RoundingStrategy};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

const SELECTED: Decimal = Decimal::from_parts(5, 0, 0, false, 1);
const FEE_TRIM_THRESHOLD: Decimal = Decimal::from_parts(5, 0, 0, false, 3);
const WHOLE_SHARE_TOLERANCE: Decimal = Decimal::from_parts(1, 0, 0, false, 5);
const MENU_LIMIT: usize = 10_000;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    etf: Vec<LotDecision>,
    stock: Vec<LotDecision>,
    trims: Vec<LotDecision>,
    consolidations: Vec<Consolidation>,
    buys: Vec<fund::SymbolBuy>,
    opens: Vec<Decimal>,
    cash: Decimal,
    min_reserve: Decimal,
    fees: Option<Decimal>,
    schedule: costs::Schedule,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Lot {
    lot_idx: i64,
    symbol: String,
    market_value: Decimal,
    #[serde(deserialize_with = "pnl_with_loss_sign")]
    pnl: Decimal,
    quantity: Decimal,
}

impl Lot {
    fn mark(&self) -> (Decimal, Decimal) {
        (self.market_value, self.pnl)
    }

    fn fee_basis(&self, fraction: Decimal) -> (Decimal, Decimal, Decimal) {
        (self.market_value, self.quantity, fraction)
    }

    fn trim(mut self, fraction: Decimal) -> Option<Lot> {
        let raw = fraction.clamp(Decimal::ZERO, Decimal::ONE) * self.quantity;
        let nearest = raw.round_dp_with_strategy(0, RoundingStrategy::MidpointNearestEven);
        // Keep solver tolerances from turning a whole share into a fractional order.
        let shares = if (raw - nearest).abs() <= WHOLE_SHARE_TOLERANCE && nearest <= self.quantity {
            nearest
        } else if (raw - self.quantity).abs() <= WHOLE_SHARE_TOLERANCE {
            self.quantity
        } else {
            self.quantity
                .min(raw.round_dp_with_strategy(6, RoundingStrategy::ToZero))
        };
        if shares <= Decimal::ZERO {
            return None;
        }
        let scale = shares / self.quantity;
        self.quantity = shares;
        self.market_value *= scale;
        let pnl = self.pnl * scale;
        // Wash screening still needs the loss sign when the scaled amount
        // is smaller than the decimal representation can retain.
        self.pnl = if pnl.is_zero() && self.pnl < Decimal::ZERO {
            Decimal::new(-1, Decimal::MAX_SCALE)
        } else {
            pnl
        };
        Some(self)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LotDecision {
    lot: Lot,
    selected: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Consolidation {
    symbol: String,
    selected: Decimal,
    gains: Vec<Lot>,
    unitemized: (Decimal, u32),
}

#[derive(Serialize)]
pub(crate) struct Proposal {
    etf_sells: Vec<Lot>,
    stock_harvests: Vec<Lot>,
    etf_rebal_sells: Vec<Lot>,
    consolidations: Vec<String>,
    // Retain the order of the class and symbol menus for the broker adapter.
    buys: Vec<(String, Decimal)>,
    buy_symbols: Vec<(String, String)>,
    symbol_buys: Vec<(String, Decimal)>,
    buy_splits: Vec<(String, String, String)>,
    gains: Decimal,
    losses: Decimal,
    fees: Decimal,
    unrounded_fees: Decimal,
    opened: usize,
}

struct ClassBuy {
    class: String,
    budget: Decimal,
    leading_symbol: String,
    leading_amount: Decimal,
}

fn select_full_lots(decisions: Vec<LotDecision>) -> Vec<Lot> {
    decisions
        .into_iter()
        .filter_map(|decision| (decision.selected > SELECTED).then_some(decision.lot))
        .collect()
}

fn rounded_buy_amount(amount: Decimal) -> Result<Decimal, String> {
    // The solver supplies binary floats. Match Python's round(amount, 2),
    // including the side of a half-cent on which a float actually lies.
    let amount = amount
        .to_string()
        .parse::<f64>()
        .map_err(|e| e.to_string())?;
    format!("{amount:.2}")
        .parse()
        .map_err(|e: rust_decimal::Error| e.to_string())
}

pub(crate) fn propose(r: Request) -> Result<Proposal, String> {
    if [
        r.etf.len(),
        r.stock.len(),
        r.trims.len(),
        r.consolidations.len(),
        r.buys.len(),
        r.opens.len(),
    ]
    .into_iter()
    .any(|count| count > MENU_LIMIT)
        || r.trims.iter().any(|decision| {
            let lot = &decision.lot;
            lot.quantity.abs() > SHARE_LIMIT || !amount(lot.market_value) || !amount(lot.pnl)
        })
        || r.buys.iter().any(|buy| !amount(buy.amount))
    {
        return Err("Invalid order amount, source quantity, or continuous proposal menu".into());
    }
    let etf_sells = select_full_lots(r.etf);
    let stock_harvests = select_full_lots(r.stock);
    let consolidations: Vec<_> = r
        .consolidations
        .into_iter()
        .filter(|consolidation| consolidation.selected > SELECTED)
        .collect();
    if consolidations
        .iter()
        .map(|consolidation| consolidation.gains.len())
        .sum::<usize>()
        > MENU_LIMIT
    {
        return Err("Too many consolidation lots for the continuous proposal".into());
    }

    let fees = match r.fees {
        Some(fees) => fees,
        None => {
            let lots: Vec<_> = etf_sells
                .iter()
                .chain(&stock_harvests)
                .chain(
                    consolidations
                        .iter()
                        .flat_map(|consolidation| &consolidation.gains),
                )
                .map(|lot| lot.fee_basis(Decimal::ONE))
                .chain(
                    r.trims
                        .iter()
                        .filter(|decision| decision.selected > FEE_TRIM_THRESHOLD)
                        .map(|decision| {
                            decision.lot.fee_basis(decision.selected.min(Decimal::ONE))
                        }),
                )
                .collect();
            let unitemized: Vec<_> = consolidations
                .iter()
                .map(|consolidation| consolidation.unitemized)
                .collect();
            let amounts: Vec<_> = r.buys.iter().map(|buy| buy.amount).collect();
            let estimate = costs::estimate_orders(r.schedule, &lots, &unitemized, &amounts)?.total;
            // Keep the search fee precision at the binary-float interface.
            let estimate = estimate
                .to_string()
                .parse::<f64>()
                .map_err(|e| e.to_string())?;
            estimate
                .to_string()
                .parse::<Decimal>()
                .map_err(|e| e.to_string())?
        }
    };
    let etf_rebal_sells: Vec<_> = r
        .trims
        .into_iter()
        .filter_map(|decision| decision.lot.trim(decision.selected))
        .collect();

    let mut buy_splits = Vec::new();
    let mut class_positions = BTreeMap::new();
    let mut classes: Vec<ClassBuy> = Vec::new();
    let symbol_buys: Vec<_> = r
        .buys
        .into_iter()
        .filter(|buy| buy.amount > Decimal::ONE)
        .collect();
    for buy in &symbol_buys {
        let budget = rounded_buy_amount(buy.amount)?;
        let position = *class_positions.entry(&buy.class).or_insert(classes.len());
        if let Some(class) = classes.get_mut(position) {
            buy_splits.push((
                buy.class.clone(),
                class.leading_symbol.clone(),
                buy.symbol.clone(),
            ));
            class.budget += budget;
            if buy.amount > class.leading_amount {
                class.leading_symbol = buy.symbol.clone();
                class.leading_amount = buy.amount;
            }
        } else {
            classes.push(ClassBuy {
                class: buy.class.clone(),
                budget,
                leading_symbol: buy.symbol.clone(),
                leading_amount: buy.amount,
            });
        }
    }

    let funded = fund::fund(fund::Request {
        sells: etf_sells
            .iter()
            .chain(&stock_harvests)
            .chain(&etf_rebal_sells)
            .map(Lot::mark)
            .collect(),
        consolidation_gains: consolidations
            .iter()
            .flat_map(|consolidation| &consolidation.gains)
            .map(Lot::mark)
            .collect(),
        buys: classes
            .iter()
            .map(|class| (class.class.clone(), class.budget))
            .collect(),
        symbol_buys: symbol_buys
            .iter()
            .map(|buy| fund::SymbolBuy {
                symbol: buy.symbol.clone(),
                class: buy.class.clone(),
                amount: buy.amount,
            })
            .collect(),
        cash: r.cash,
        min_reserve: r.min_reserve,
        fees,
    })?;

    Ok(Proposal {
        etf_sells,
        stock_harvests,
        etf_rebal_sells,
        consolidations: consolidations
            .into_iter()
            .map(|consolidation| consolidation.symbol)
            .collect(),
        buys: classes
            .iter()
            .filter_map(|class| {
                funded
                    .buys
                    .get(&class.class)
                    .map(|dollars| (class.class.clone(), *dollars))
            })
            .collect(),
        buy_symbols: classes
            .into_iter()
            .map(|class| (class.class, class.leading_symbol))
            .collect(),
        symbol_buys: symbol_buys
            .into_iter()
            .filter_map(|buy| {
                funded
                    .symbol_buys
                    .get(&buy.symbol)
                    .map(|dollars| (buy.symbol, *dollars))
            })
            .collect(),
        buy_splits,
        gains: funded.gains,
        losses: funded.losses,
        fees: funded.fees,
        unrounded_fees: fees,
        opened: r
            .opens
            .into_iter()
            .filter(|value| *value > SELECTED)
            .count(),
    })
}

#[cfg(test)]
mod tests;
