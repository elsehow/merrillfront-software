//! The rule's operation: choose a basket, then book and check that basket.
//!
//! The caller states every figure once. The rule reads the lots it may sell
//! and the quotes, and the verifier reads all the lots, the basket's sales and
//! orders, and the tax context. Both views are derived here from the one
//! request, so the basket that is shown is the basket that is booked.
use std::collections::{BTreeMap, BTreeSet};

use chrono::NaiveDate;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use tax_optimize::composition_optimizer::OptimizerRequest;

use books::basket::{SCREENING_DAYS, near};

use crate::rule::{self, Basket};
use crate::verify::{self, Receipt, TaxContext, Weights};

#[cfg(test)]
pub(crate) mod tests;

/// A lot the rule may sell: an index into the request's lots.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Offered {
    lot: usize,
    bond: bool,
}

/// A fund the rule may buy, with its mark and how the books classify it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fund {
    symbol: String,
    mark: Decimal,
    asset_class: String,
    exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    schema_version: u32,
    as_of: NaiveDate,
    cash_usd: Decimal,
    valued_cash_usd: Decimal,
    settled_cash_usd: Option<Decimal>,
    min_cash_reserve: Decimal,
    /// Every lot of the account, in the caller's order.
    lots: Vec<verify::Lot>,
    offered: Vec<Offered>,
    band: rule::Band,
    max_gain_per_excess: Decimal,
    min_excess_share: Decimal,
    trading_cost: Decimal,
    min_order_usd: Decimal,
    stock_buy: Fund,
    bond_buy: Fund,
    fees: rule::Fees,
    recent_losses: BTreeMap<String, Vec<NaiveDate>>,
    replacement_groups: BTreeMap<String, BTreeSet<String>>,
    non_tradable: BTreeSet<String>,
    composition: OptimizerRequest,
    tax: Option<TaxContext>,
}

#[derive(Serialize)]
pub struct Proposed {
    pub basket: Basket,
    pub receipt: Receipt,
}

/// Whether the symbol or one of the symbols the request lists with it is `other`.
fn listed_with(request: &Request, symbol: &str, other: &str) -> bool {
    symbol == other
        || request
            .replacement_groups
            .get(symbol)
            .is_some_and(|group| group.contains(other))
}

/// Whether the offered lot `at` is held back for the replacement rules: it is
/// at a loss, in US dollars at the marks or in Canadian dollars at the low-gain
/// estimate of its Canadian cost, and its symbol, or one the request lists with it, was
/// acquired within the screening window of the day of the order (by any lot,
/// before or after, tested by the proved `near`), or is one of the two funds the
/// rule buys or listed with one of them.
fn held_for_replacement(request: &Request, at: usize) -> bool {
    let lot = &request.lots[at];
    let market = lot.quantity * lot.price_usd;
    let low_loss = request.tax.as_ref().and_then(|tax| {
        let cost = tax.native_basis.get(&at)?.costs_cad[1];
        Some(market / tax.reference.usd_per_cad < cost)
    });
    if !(market < lot.basis_usd || low_loss == Some(true)) {
        return false;
    }
    let today = verify::day(request.as_of);
    request.lots.iter().any(|other| {
        listed_with(request, &lot.symbol, &other.symbol)
            && near(verify::day(other.acquired), today, SCREENING_DAYS)
    }) || [&request.stock_buy, &request.bond_buy]
        .into_iter()
        .any(|fund| listed_with(request, &lot.symbol, &fund.symbol))
}

/// The rule's view of the request: the offered lots, less those held back for
/// the replacement rules, and the quotes.
pub(crate) fn rule_request(request: &Request) -> Result<rule::Request, String> {
    if let Some(symbol) = verify::unbuyable(
        [&request.stock_buy.symbol, &request.bond_buy.symbol].map(String::as_str),
        request.non_tradable.iter(),
        &request.recent_losses,
        request.as_of,
    ) {
        return Err(format!(
            "{symbol} cannot be bought now: a loss on it was realized in the last 30 days"
        ));
    }
    let mut seen = BTreeSet::new();
    let mut lots = Vec::with_capacity(request.offered.len());
    for offer in &request.offered {
        let lot = request
            .lots
            .get(offer.lot)
            .ok_or_else(|| format!("offered lot {} is not one of the lots", offer.lot))?;
        if !seen.insert(offer.lot) {
            return Err(format!("lot {} is offered twice", offer.lot));
        }
        if held_for_replacement(request, offer.lot) {
            continue;
        }
        lots.push(rule::Lot {
            lot: offer.lot,
            symbol: lot.symbol.clone(),
            quantity: lot.quantity,
            price_usd: lot.price_usd,
            basis_usd: lot.basis_usd,
            holding_started: lot.holding_started,
            bond: offer.bond,
        });
    }
    let quote = |fund: &Fund| rule::Quote {
        symbol: fund.symbol.clone(),
        mark: fund.mark,
    };
    Ok(rule::Request {
        schema_version: request.schema_version,
        as_of: request.as_of,
        projection: request.composition.projection.clone(),
        lots,
        band: request.band.clone(),
        max_gain_per_excess: request.max_gain_per_excess,
        min_excess_share: request.min_excess_share,
        trading_cost: request.trading_cost,
        min_order_usd: request.min_order_usd,
        max_company_drift_weight: Some(request.composition.max_company_drift_weight()),
        stock_buy: quote(&request.stock_buy),
        bond_buy: quote(&request.bond_buy),
        fees: request.fees.clone(),
        cash_usd: request.cash_usd,
        min_cash_reserve: request.min_cash_reserve,
    })
}

/// The verifier's view of the request and a basket: every sale and purchase
/// as the basket states it, at the marks the rule used.
pub(crate) fn verifier_request(
    request: Request,
    basket: &Basket,
) -> Result<verify::Request, String> {
    let mut sells = Vec::with_capacity(basket.sells.len());
    let (mut gains, mut losses) = (Decimal::ZERO, Decimal::ZERO);
    for sale in &basket.sells {
        let lot = request
            .lots
            .get(sale.lot)
            .ok_or_else(|| format!("the basket sells lot {}, which is not a lot", sale.lot))?;
        gains += sale.gain_usd.max(Decimal::ZERO);
        losses += (-sale.gain_usd).max(Decimal::ZERO);
        sells.push(verify::Sell {
            lot: sale.lot,
            lot_id: lot.lot_id.clone(),
            symbol: sale.symbol.clone(),
            quantity: sale.shares,
            value: sale.value_usd,
            pnl: sale.gain_usd,
            exposure: lot.exposure.clone(),
        });
    }
    let mut buys = Vec::with_capacity(basket.buys.len());
    let mut orders = Vec::with_capacity(basket.buys.len());
    let mut marks = BTreeMap::new();
    for purchase in &basket.buys {
        let fund = [&request.stock_buy, &request.bond_buy]
            .into_iter()
            .find(|fund| fund.symbol == purchase.symbol)
            .ok_or_else(|| format!("the basket buys {}, which is not a fund", purchase.symbol))?;
        let shares = purchase
            .shares
            .to_u64()
            .filter(|n| Decimal::from(*n) == purchase.shares)
            .ok_or("a purchase is not a whole number of shares")?;
        buys.push(verify::Buy {
            symbol: purchase.symbol.clone(),
            asset_class: fund.asset_class.clone(),
            quantity: shares,
            value: purchase
                .mark
                .checked_mul(purchase.shares)
                .ok_or(rule::RANGE)?,
            exposure: fund.exposure.clone(),
        });
        orders.push(verify::Order {
            symbol: purchase.symbol.clone(),
            asset_class: fund.asset_class.clone(),
            shares,
            mark: purchase.mark,
            limit: purchase.limit,
            limit_value: purchase.limit_value_usd,
            exposure: fund.exposure.clone(),
        });
    }
    for fund in [&request.stock_buy, &request.bond_buy] {
        marks.insert(fund.symbol.clone(), fund.mark);
    }
    Ok(verify::Request {
        schema_version: request.schema_version,
        as_of: request.as_of,
        cash_usd: request.cash_usd,
        valued_cash_usd: request.valued_cash_usd,
        settled_cash_usd: request.settled_cash_usd,
        min_cash_reserve: request.min_cash_reserve,
        lots: request.lots,
        sells,
        buys,
        orders,
        frozen_marks: Some(marks),
        fees: verify::Fees {
            commission_per_share: request.fees.commission_per_share,
            min_commission: request.fees.min_commission,
            spread_rate: request.fees.spread_rate,
            limit_buffer: request.fees.limit_buffer,
        },
        reported: verify::Reported {
            gross_gains: gains,
            gross_losses: losses,
        },
        recent_losses: request.recent_losses,
        replacement_groups: request.replacement_groups,
        non_tradable: request.non_tradable,
        composition: Some(request.composition),
        tax: request.tax,
    })
}

/// Choose the basket by rule, then book it and check it. A basket the books
/// reject is still returned, with the receipt that names why.
pub fn propose(request: Request) -> Result<Proposed, String> {
    let basket = rule::propose(rule_request(&request)?)?;
    let receipt = verify::finalize(verifier_request(request, &basket)?)?;
    Ok(Proposed { basket, receipt })
}
