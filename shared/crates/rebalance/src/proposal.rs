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
use serde::{Deserialize, Serialize};
use tax_optimize::composition_optimizer::OptimizerRequest;

use crate::cash_rows;
use crate::policy::RebalancingRule;
use crate::rule::{self, Basket};
use crate::verify::{self, Receipt, TaxContext, Weights};

/// A trade the broker reports as realized: its symbol, its date and its result
/// in US dollars, a loss when negative.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealizedTrade {
    pub(crate) symbol: String,
    pub(crate) date: NaiveDate,
    pub(crate) result_usd: Decimal,
}

/// A fund the rule may buy, with its mark and how the books classify it.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Fund {
    pub(crate) mark: Decimal,
    /// Stated, and not read.
    #[serde(rename = "asset_class")]
    pub(crate) _asset_class: String,
    pub(crate) exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub(crate) schema_version: u32,
    pub(crate) as_of: NaiveDate,
    pub(crate) cash_usd: Decimal,
    pub(crate) valued_cash_usd: Decimal,
    pub(crate) settled_cash_usd: Option<Decimal>,
    /// Cash the household must have on hand beyond the section's reserve.
    pub(crate) cash_needed_usd: Decimal,
    /// Whether this run reviews the mix; when false it only raises or invests cash.
    pub(crate) review: bool,
    /// Every lot of the account, in the caller's order.
    pub(crate) lots: Vec<verify::Lot>,
    /// The policy's rebalancing rule, embedded as stated.
    pub(crate) rebalancing_rule: RebalancingRule,
    /// The marks and classes of the rule's two funds.
    pub(crate) stock_buy: Fund,
    pub(crate) bond_buy: Fund,
    /// The trades the broker reports as realized, as read.
    pub(crate) realized_trades: Vec<RealizedTrade>,
    pub(crate) non_tradable: BTreeSet<String>,
    /// Every sheltered account of the household, as the rule reads it.
    pub(crate) sheltered: Vec<rule::ShelteredAccount>,
    pub(crate) composition: OptimizerRequest,
    pub(crate) tax: Option<TaxContext>,
}

impl Request {
    /// The fund of the rule's two that `symbol` names.
    pub(crate) fn fund(&self, symbol: &str) -> &Fund {
        if symbol == self.rebalancing_rule.stock_fund {
            &self.stock_buy
        } else {
            &self.bond_buy
        }
    }

    /// The Canadian pool of lot `at`, when the request states one.
    pub(crate) fn pool(&self, at: usize) -> Option<&str> {
        let basis = self.tax.as_ref()?.native_basis.get(&at)?;
        Some(&basis.pool)
    }

    /// The lots the rule may sell, in the request's order. Left out are a lot of a
    /// symbol that is not tradable, one whose price is not above zero, one whose
    /// symbol the composition does not class as stock, REIT or bond, and one with an
    /// identical twin (`verify::identity`), which the books cannot tell from it.
    pub(crate) fn offered(&self) -> Vec<rule::Lot<'_>> {
        let mut twins = BTreeMap::<_, usize>::new();
        for lot in &self.lots {
            *twins.entry(verify::identity(lot)).or_default() += 1;
        }
        let pools = pools(self);
        let offered = (self.lots.iter().enumerate()).filter_map(|(at, lot)| {
            let bond = match self.composition.asset_class(&lot.symbol)? {
                AssetClass::Equity | AssetClass::Reit => false,
                AssetClass::Bond => true,
                _ => return None,
            };
            let sellable = !self.non_tradable.contains(&lot.symbol)
                && lot.price_usd > Decimal::ZERO
                && twins[&verify::identity(lot)] == 1;
            sellable.then(|| rule::Lot {
                lot: at,
                stated: lot,
                bond,
                canadian_needs: canadian_needs(self, &pools, at),
            })
        });
        offered.collect()
    }
}

#[derive(Serialize)]
pub struct Proposed {
    pub basket: Basket,
    pub realized: Realized,
    pub receipt: Receipt,
}

/// The basket's sales in all, in US dollars: the gains they realize and the
/// losses they harvest, each sale's result counted in one of them.
#[derive(Serialize)]
pub struct Realized {
    pub gains_usd: Decimal,
    pub losses_usd: Decimal,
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
    let needs = (pool.costs.iter())
        .map(|&cost| cash_rows::needs(piece, [pool.shares, cost], tax.rate(), pool.lots));
    needs.max().unwrap_or(0)
}

/// Choose the basket by rule, then book it and check it. A basket the books
/// reject is still returned, with the receipt that names why.
pub fn propose(request: Request) -> Result<Proposed, String> {
    let (basket, rows) = rule::propose(&request)?;
    let receipt = verify::finalize(&request, &basket, &rows)?;
    let results = || basket.sells.iter().map(|sale| sale.gain_usd);
    let realized = Realized {
        gains_usd: results().map(|gain| gain.max(Decimal::ZERO)).sum(),
        losses_usd: results().map(|gain| (-gain).max(Decimal::ZERO)).sum(),
    };
    Ok(Proposed {
        basket,
        realized,
        receipt,
    })
}
