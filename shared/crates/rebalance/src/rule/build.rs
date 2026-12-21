//! The rule's entry for a Rust caller whose household holds its stock as one
//! pooled sleeve, such as the lifetime simulator. The caller states typed
//! facts; `Request::single_company` turns them into the same `Request` the
//! JSON states, and `propose` decides as it does for any request.
//!
//! The look-through is built here: every stock symbol is a fund that holds one
//! synthetic company, the benchmark fund included, so the company review has
//! nothing to compare and `max_company_drift_weight` is none. The section goes
//! in as stated, except that its band is moved to the month's target with
//! `Band::around` and its target is the month's.
use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use chrono::NaiveDate;
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use sha2::{Digest, Sha256};
use tax_optimize::asset_location::AllocationWeight;
use tax_optimize::composition::{MarkedHolding, ProjectionRequest};

use super::{Acquisition, Booked, Lot, Quote, Request, ShelteredAccount};
use crate::policy::RebalancingRule;

/// The one company every stock symbol holds.
pub(crate) const COMPANY: &str = "pooled stock";

/// The symbol of the household's cash among the projection's holdings.
pub(crate) const CASH: &str = "USD";

/// A projection with no book and no holdings, whose content identity is the
/// SHA-256 of `COMPANY`; `single_company` fills in the rest.
static EMPTY: LazyLock<ProjectionRequest> = LazyLock::new(|| {
    let identity: String = Sha256::digest(COMPANY.as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    serde_json::from_value(serde_json::json!({
        "schema_version": 1,
        "composition_id": identity,
        "book": {"funds": {}, "direct": {}},
        "target_fund": "",
        "allocation": {"equity": "0", "bond": "1", "reit": "0", "cash": "0"},
        "holdings": []
    }))
    .expect("the empty projection is well formed")
});

/// What a caller states of a household whose stock is one pooled sleeve.
pub struct PooledHousehold {
    pub as_of: NaiveDate,
    /// The policy's rebalancing rule section, as stated.
    pub rebalancing_rule: RebalancingRule,
    /// The month's price level, 1 being the dollars the section states: its
    /// settings in dollars are multiplied by it
    /// (`RebalancingRule::at_price_level`).
    pub price_level: Decimal,
    /// The stock share of the household this month aims at, from 0 (all
    /// bonds) to 1 (all stock).
    pub month_target: Decimal,
    /// The taxable account's stock and its bonds at the marks: all its lots,
    /// offered or not. With one company the rule reads only these totals.
    pub taxable_stock_usd: Decimal,
    pub taxable_bonds_usd: Decimal,
    /// The lots offered for sale.
    pub lots: Vec<Lot>,
    /// The taxable account's lots that are not offered, for the replacement
    /// rules.
    pub other_acquisitions: Vec<Acquisition>,
    /// The days on which a loss was realized, by symbol.
    pub recent_losses: BTreeMap<String, Vec<NaiveDate>>,
    /// Every sheltered account of the household.
    pub sheltered: Vec<ShelteredAccount>,
    /// The marks of the section's stock fund and bond fund.
    pub stock_buy: Quote,
    pub bond_buy: Quote,
    /// The taxable account's USD cash, the cash needed beyond the section's
    /// reserve, and whether this run reviews the mix.
    pub cash_usd: Decimal,
    pub cash_needed_usd: Decimal,
    pub review: bool,
    /// What the household's books would record of the rule's sales, when the
    /// caller keeps them: the loss check reads it in place of the lots' costs
    /// and Canadian flags.
    pub booked: Option<Booked>,
}

impl Request {
    /// The request for a household whose stock is one pooled sleeve.
    ///
    /// - The section is the household's in the dollars of the month's price
    ///   level (`RebalancingRule::at_price_level`), with its band moved to the
    ///   month's target by `Band::around` and that target as its own; at the
    ///   policy's target and a level of 1 it is the section unchanged.
    /// - The projection's holdings are the taxable stock and bonds, as
    ///   holdings of the section's stock fund and bond fund, then the taxable
    ///   cash, then each sheltered account's stock fund, bond fund and cash.
    ///   Its book lists every stock symbol among them and the offered lots' as
    ///   a fund holding one company, and its allocation is the month's target
    ///   in stock and the rest in bonds.
    /// - No symbol is stated non-tradable and there is no company limit.
    ///
    /// Refused only when the month's target is outside 0 to 1 or the price
    /// level is not positive; `propose` checks the rest, as for any request.
    pub fn single_company(household: PooledHousehold) -> Result<Request, String> {
        let PooledHousehold {
            as_of,
            rebalancing_rule,
            price_level,
            month_target,
            taxable_stock_usd,
            taxable_bonds_usd,
            lots,
            other_acquisitions,
            recent_losses,
            sheltered,
            stock_buy,
            bond_buy,
            cash_usd,
            cash_needed_usd,
            review,
            booked,
        } = household;
        let weight = |share: Decimal| {
            AllocationWeight::new(share)
                .map_err(|_| format!("the month's target {month_target} is outside 0 to 1"))
        };
        let mut rebalancing_rule = rebalancing_rule.at_price_level(price_level)?;
        let mut projection = EMPTY.clone();
        projection.allocation.equity = weight(month_target)?;
        projection.allocation.bond = weight(Decimal::ONE - month_target)?;
        // `around` at the policy's own target moves no bound, but restates
        // each at the scale of the sum, so the section is kept as written.
        if month_target != rebalancing_rule.target {
            rebalancing_rule.band = rebalancing_rule
                .band
                .around(rebalancing_rule.target, month_target);
            rebalancing_rule.target = month_target;
        }

        let held = |symbol: &str, bond: bool, value: Decimal| MarkedHolding {
            symbol: Symbol::new(symbol),
            asset_class: if bond {
                AssetClass::Bond
            } else {
                AssetClass::Equity
            },
            value_usd: Currency::new(value),
        };
        let cash = |value: Decimal| MarkedHolding {
            symbol: Symbol::new(CASH),
            asset_class: AssetClass::Cash,
            value_usd: Currency::new(value),
        };
        let mut holdings = Vec::with_capacity(3 + 3 * sheltered.len());
        holdings.push(held(&rebalancing_rule.stock_fund, false, taxable_stock_usd));
        holdings.push(held(&rebalancing_rule.bond_fund, true, taxable_bonds_usd));
        holdings.push(cash(cash_usd));
        for account in &sheltered {
            holdings.push(held(&account.stock.symbol, false, account.stock.value_usd));
            holdings.push(held(&account.bond.symbol, true, account.bond.value_usd));
            holdings.push(cash(account.cash_usd));
        }

        let one = BTreeMap::from([(
            COMPANY.to_string(),
            AllocationWeight::new(Decimal::ONE).expect("one is a weight"),
        )]);
        let stock: BTreeSet<&str> = holdings
            .iter()
            .filter(|h| h.asset_class == AssetClass::Equity)
            .map(|h| h.symbol.as_str())
            .chain(
                lots.iter()
                    .filter(|lot| !lot.bond)
                    .map(|lot| lot.symbol.as_str()),
            )
            .collect();
        projection.book.funds = stock
            .into_iter()
            .map(|symbol| (Symbol::new(symbol), one.clone()))
            .collect();
        projection.target_fund = Symbol::new(rebalancing_rule.stock_fund.as_str());
        projection.holdings = holdings;

        Ok(Request {
            schema_version: 1,
            as_of,
            projection,
            lots,
            other_acquisitions,
            recent_losses,
            non_tradable: BTreeSet::new(),
            sheltered,
            rebalancing_rule,
            max_company_drift_weight: None,
            stock_buy,
            bond_buy,
            cash_usd,
            cash_needed_usd,
            review,
            booked,
        })
    }
}

#[cfg(test)]
mod tests;
