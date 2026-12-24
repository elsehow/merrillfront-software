//! The rule's operation: choose a basket, then book and check that basket.
//!
//! The caller states every figure once. The rule reads the lots it may sell,
//! the quotes and the facts of its wash-sale gate, and the verifier reads all
//! the lots, the basket's sales and orders, and the tax context. Both views
//! are derived here from the one request, so the basket that is shown is the
//! basket that is booked.
use std::collections::{BTreeMap, BTreeSet};

use chrono::NaiveDate;
use domain::AssetClass;
use portfolio::units::round_cents;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use tax_optimize::composition_optimizer::OptimizerRequest;

use crate::cash_rows;
use crate::policy::RebalancingRule;
use crate::rule::{self, Basket};
use crate::verify::{self, Receipt, TaxContext, Weights};

#[cfg(test)]
pub(crate) mod tests;

/// A trade the broker reports as realized: its symbol, its date and its result
/// in US dollars, a loss when negative.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealizedTrade {
    symbol: String,
    date: NaiveDate,
    result_usd: Decimal,
}

/// A fund the rule may buy, with its mark and how the books classify it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fund {
    mark: Decimal,
    /// Stated, and not read.
    #[serde(rename = "asset_class")]
    _asset_class: String,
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
    /// Cash the household must have on hand beyond the section's reserve.
    cash_needed_usd: Decimal,
    /// Whether this run reviews the mix; when false it only raises or invests cash.
    review: bool,
    /// Every lot of the account, in the caller's order.
    lots: Vec<verify::Lot>,
    /// The policy's rebalancing rule, embedded as stated.
    rebalancing_rule: RebalancingRule,
    /// The marks and classes of the rule's two funds.
    stock_buy: Fund,
    bond_buy: Fund,
    /// The trades the broker reports as realized, as read.
    realized_trades: Vec<RealizedTrade>,
    non_tradable: BTreeSet<String>,
    /// Every sheltered account of the household, as the rule reads it.
    sheltered: Vec<rule::ShelteredAccount>,
    composition: OptimizerRequest,
    tax: Option<TaxContext>,
}

#[derive(Serialize)]
pub struct Proposed {
    pub basket: Basket,
    pub realized: Realized,
    pub receipt: Receipt,
}

/// The basket's sales in all, in US dollars: the gains they realize and the
/// losses they harvest, each sale's result counted in one of them.
#[derive(Debug, PartialEq, Serialize)]
pub struct Realized {
    pub gains_usd: Decimal,
    pub losses_usd: Decimal,
}

impl Realized {
    fn of(basket: &Basket) -> Self {
        let (mut gains_usd, mut losses_usd) = (Decimal::ZERO, Decimal::ZERO);
        for sale in &basket.sells {
            gains_usd += sale.gain_usd.max(Decimal::ZERO);
            losses_usd += (-sale.gain_usd).max(Decimal::ZERO);
        }
        Self {
            gains_usd,
            losses_usd,
        }
    }
}

/// The days of the losses realized, by symbol: each trade whose result is
/// below zero, in the order the trades are stated.
fn recent_losses(request: &Request) -> BTreeMap<String, Vec<NaiveDate>> {
    let mut losses = BTreeMap::<String, Vec<NaiveDate>>::new();
    for trade in &request.realized_trades {
        if trade.result_usd < Decimal::ZERO {
            losses
                .entry(trade.symbol.clone())
                .or_default()
                .push(trade.date);
        }
    }
    losses
}

/// What a Canadian pool holds as the books post it: its shares, the three
/// estimates of its cost, each lot's to the cent, and how many lots share them.
#[derive(Default)]
struct Pool {
    shares: Decimal,
    costs: [Decimal; 3],
    lots: u64,
}

fn pools(request: &Request) -> BTreeMap<&str, Pool> {
    let mut pools = BTreeMap::<&str, Pool>::new();
    for (at, basis) in request.tax.iter().flat_map(|tax| &tax.native_basis) {
        let Some(lot) = request.lots.get(*at) else {
            continue;
        };
        let pool = pools.entry(&basis.pool).or_default();
        pool.shares = pool.shares.saturating_add(lot.quantity);
        for (sum, cost) in pool.costs.iter_mut().zip(basis.costs_cad) {
            *sum = sum.saturating_add(round_cents(cost));
        }
        pool.lots += 1;
    }
    pools
}

/// The US cents the smallest sale of lot `at` must bring for no sale of it to be
/// booked at a loss in Canadian dollars against any of the three estimates of
/// what its pool cost, averaged over the pool as the books release it
/// (`cash_rows::needs`). A lot with no stated Canadian cost has no Canadian
/// result.
fn canadian_needs(request: &Request, pools: &BTreeMap<&str, Pool>, at: usize) -> u64 {
    let Some(tax) = &request.tax else {
        return 0;
    };
    let Some(pool) = (tax.native_basis.get(&at)).and_then(|basis| pools.get(basis.pool.as_str()))
    else {
        return 0;
    };
    let piece = cash_rows::smallest(request.lots[at].quantity);
    // The rate to the nearest unit; at one that does not fit no cents are enough.
    let rate = (tax.reference.usd_per_cad.checked_mul(rule::US_RATE.into()))
        .and_then(|rate| rate.round().to_u64())
        .unwrap_or(0);
    let needs = (pool.costs.iter())
        .map(|&cost| cash_rows::needs(piece, [pool.shares, cost], rate, pool.lots));
    needs.max().unwrap_or(0)
}

/// The Canadian pool of lot `at`, when the request states one.
fn pool(request: &Request, at: usize) -> Option<String> {
    let basis = request.tax.as_ref()?.native_basis.get(&at)?;
    Some(basis.pool.clone())
}

/// The lots the rule may sell, as each lot's index and whether it is a bond,
/// in the request's order. Left out, and so other acquisitions: a lot of a
/// symbol that is not tradable, a lot whose price is
/// not above zero, a lot whose symbol the composition does not class as stock,
/// REIT or bond, and a lot with an identical twin (`verify::identity`), which the
/// books cannot tell from it. A lot of less than one share is offered: the rule
/// sells it only when it exits the security.
fn offered(request: &Request) -> Vec<(usize, bool)> {
    let mut twins = BTreeMap::<_, usize>::new();
    for lot in &request.lots {
        *twins.entry(verify::identity(lot)).or_default() += 1;
    }
    let offered = (request.lots.iter().enumerate()).filter_map(|(at, lot)| {
        let class = request.composition.asset_class(&lot.symbol)?;
        let sellable = !request.non_tradable.contains(&lot.symbol)
            && lot.price_usd > Decimal::ZERO
            && matches!(
                class,
                AssetClass::Equity | AssetClass::Reit | AssetClass::Bond
            );
        let told_apart = twins[&verify::identity(lot)] == 1;
        (sellable && told_apart).then_some((at, class == AssetClass::Bond))
    });
    offered.collect()
}

/// The rule's view of the request: the lots it may sell and the quotes, and
/// the facts its wash-sale gate reads (every lot's symbol, Canadian pool and
/// day of acquisition, the recent losses and what may not be bought).
pub(crate) fn rule_request(request: &Request) -> Result<rule::Request, String> {
    offering(request, &offered(request))
}

/// The rule's view of the request with `offered` the lots it may sell, each a
/// lot's index and whether it is a bond.
fn offering(request: &Request, offered: &[(usize, bool)]) -> Result<rule::Request, String> {
    let seen: BTreeSet<usize> = offered.iter().map(|(at, _)| *at).collect();
    let pools = pools(request);
    let lots = (offered.iter())
        .map(|&(at, bond)| {
            let lot = &request.lots[at];
            rule::Lot {
                lot: at,
                symbol: lot.symbol.clone(),
                quantity: lot.quantity,
                price_usd: lot.price_usd,
                basis_usd: lot.basis_usd,
                holding_started: lot.holding_started,
                acquired: lot.acquired,
                pool: pool(request, at),
                canadian_needs: canadian_needs(request, &pools, at),
                us_needs: 0,
                bond,
            }
        })
        .collect();
    let other_acquisitions = request
        .lots
        .iter()
        .enumerate()
        .filter(|(at, _)| !seen.contains(at))
        .map(|(at, lot)| rule::Acquisition {
            symbol: lot.symbol.clone(),
            pool: pool(request, at),
            acquired: lot.acquired,
        })
        .collect();
    let quote = |symbol: &String, fund: &Fund| rule::Quote {
        mark: fund.mark,
        pool: request
            .tax
            .as_ref()
            .map(|tax| tax.buy_pool(symbol).to_string()),
    };
    Ok(rule::Request {
        schema_version: request.schema_version,
        as_of: request.as_of,
        projection: request.composition.projection.clone(),
        lots,
        other_acquisitions,
        recent_losses: recent_losses(request),
        non_tradable: request.non_tradable.clone(),
        sheltered: request.sheltered.clone(),
        rebalancing_rule: request.rebalancing_rule.clone(),
        max_company_drift_weight: Some(request.composition.max_company_drift_weight()),
        stock_buy: quote(&request.rebalancing_rule.stock_fund, &request.stock_buy),
        bond_buy: quote(&request.rebalancing_rule.bond_fund, &request.bond_buy),
        cash_usd: request.cash_usd,
        cash_needed_usd: request.cash_needed_usd,
        review: request.review,
    })
}

/// The verifier's view of the request and a basket: every sale and purchase
/// as the basket states it, with the sheltered
/// exchanges as signed dollars of each fund and each sheltered account's last
/// purchases.
pub(crate) fn verifier_request(
    request: Request,
    basket: &Basket,
) -> Result<verify::Request, String> {
    let sells = basket.sells.iter().map(|sale| verify::Sell {
        lot: sale.lot,
        quantity: sale.shares,
    });
    let mut orders = Vec::with_capacity(basket.buys.len());
    for purchase in &basket.buys {
        let fund = if purchase.symbol == request.rebalancing_rule.stock_fund {
            &request.stock_buy
        } else {
            &request.bond_buy
        };
        orders.push(verify::Order {
            symbol: purchase.symbol.clone(),
            shares: purchase.shares.to_u64().ok_or(rule::RANGE)?,
            mark: purchase.mark,
            limit: purchase.limit,
            limit_value: purchase.limit_value_usd,
            exposure: fund.exposure.clone(),
        });
    }
    let mut sheltered_trades = vec![];
    for exchange in &basket.exchanges {
        let account = request
            .sheltered
            .iter()
            .find(|account| account.name == exchange.name)
            .ok_or_else(|| {
                format!(
                    "the basket exchanges in {}, which is not stated",
                    exchange.name
                )
            })?;
        for (position, delta_usd) in [
            (&account.stock, exchange.stock_usd),
            (&account.bond, exchange.bond_usd),
        ] {
            if !delta_usd.is_zero() {
                sheltered_trades.push(verify::ShelteredTrade {
                    symbol: position.symbol.clone(),
                    delta_usd,
                });
            }
        }
    }
    let mut sheltered_acquisitions = vec![];
    for account in &request.sheltered {
        let last = &account.last_bought;
        for (position, day) in [(&account.stock, last.stock), (&account.bond, last.bond)] {
            if let Some(acquired) = day {
                sheltered_acquisitions.push(verify::Acquired {
                    symbol: position.symbol.clone(),
                    acquired,
                });
            }
        }
    }
    Ok(verify::Request {
        as_of: request.as_of,
        cash_usd: request.cash_usd,
        valued_cash_usd: request.valued_cash_usd,
        settled_cash_usd: request.settled_cash_usd,
        // The verifier's reserve is the cash to keep.
        min_cash_reserve: request
            .rebalancing_rule
            .min_cash_reserve
            .checked_add(request.cash_needed_usd)
            .ok_or(rule::RANGE)?,
        sells: sells.collect(),
        lots: request.lots,
        orders,
        fees: request.rebalancing_rule.fees.clone(),
        sheltered_trades,
        sheltered_acquisitions,
        withdrawals: basket
            .withdrawals
            .iter()
            .map(|w| verify::Withdrawn {
                name: w.name.clone(),
                gross_usd: w.gross_usd,
                withheld_usd: w.withheld_usd,
                net_usd: w.net_usd,
            })
            .collect(),
        replacement_groups: request.rebalancing_rule.replacements,
        composition: Some(request.composition),
        review: request.review,
        outside_company_limit: basket.outside_company_limit.iter().cloned().collect(),
        tax: request.tax,
    })
}

/// Choose the basket by rule, then book it and check it. A basket the books
/// reject is still returned, with the receipt that names why.
pub fn propose(request: Request) -> Result<Proposed, String> {
    let basket = rule::propose(rule_request(&request)?)?;
    let receipt = verify::finalize(verifier_request(request, &basket)?)?;
    let realized = Realized::of(&basket);
    Ok(Proposed {
        basket,
        realized,
        receipt,
    })
}
