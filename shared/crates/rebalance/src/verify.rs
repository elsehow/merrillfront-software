//! Book the rule's basket on the source lots, and check of it what the rule cannot
//! know: that no loss the books record is barred, and the companies at the booked cost.
use std::collections::{BTreeMap, BTreeSet};

use crate::proposal::Request;
use crate::rule::{Basket, Rows, cash_to_keep};
use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use tax_optimize::composition_optimizer as composition;

use books::broker_cash as cash;
mod ledger;
mod losses;
mod reprice;
pub(crate) use reprice::TaxContext;

pub(crate) type Weights = BTreeMap<String, Decimal>;
pub(crate) const AMOUNT_LIMIT: Decimal = Decimal::from_parts(0, 0x100, 0, false, 0);
pub(crate) const SHARE_LIMIT: Decimal = Decimal::from_parts(100_000_000, 0, 0, false, 0);

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Lot {
    pub(crate) symbol: String,
    pub(crate) lot_id: Option<String>,
    #[serde(default)]
    pub(crate) originating_reference: bool,
    pub(crate) quantity: Decimal,
    pub(crate) basis_usd: Decimal,
    pub(crate) price_usd: Decimal,
    pub(crate) acquired: NaiveDate,
    pub(crate) holding_started: NaiveDate,
    pub(crate) exposure: Weights,
}

/// A withdrawal to the taxable account: the account's name, the gross taken
/// from its cash, what is withheld and the net received.
#[derive(Clone, Debug, Serialize)]
pub struct Withdrawn {
    pub name: String,
    pub gross_usd: Decimal,
    pub withheld_usd: Decimal,
    pub net_usd: Decimal,
}

#[derive(Debug, Serialize)]
pub struct Violation {
    pub kind: &'static str,
    pub message: String,
}

#[derive(Serialize)]
pub struct Receipt {
    pub schema_version: u32,
    pub as_of: NaiveDate,
    pub status: &'static str,
    pub violations: Vec<Violation>,
    /// What the caller should know of a basket that stands.
    pub notes: Vec<String>,
    pub unsupported: Vec<String>,
    pub booking: Option<ledger::Booking>,
    pub sells: Vec<ledger::SoldLot>,
    pub purchases: Vec<ledger::BoughtOrder>,
    pub opening_allocation: Weights,
    pub allocation: Weights,
    pub composition: Option<composition::CompanyReview>,
    pub tax: Option<reprice::TaxReceipt>,
    /// The basket's withdrawals to the taxable account, as stated.
    pub withdrawals: Vec<Withdrawn>,
}

impl Receipt {
    fn reject(&mut self, kind: &'static str, message: impl Into<String>) {
        let message = message.into();
        self.violations.push(Violation { kind, message });
    }

    fn unsupported(&mut self, message: &str) {
        self.unsupported.push(message.into());
    }
}

/// What tells a lot from another: its symbol, reference, dates, quantity and cost.
pub(crate) type Identity<'a> = (
    &'a str,
    Option<&'a str>,
    NaiveDate,
    NaiveDate,
    Decimal,
    Decimal,
);

pub(crate) fn identity(lot: &Lot) -> Identity<'_> {
    (
        &lot.symbol,
        lot.lot_id.as_deref(),
        lot.acquired,
        lot.holding_started,
        lot.quantity,
        lot.basis_usd,
    )
}

fn valid_weights(w: &Weights) -> bool {
    !w.is_empty()
        && w.len() <= 100
        && w.values()
            .all(|v| *v >= Decimal::ZERO && *v <= Decimal::ONE)
        && (w.values().sum::<Decimal>() - Decimal::ONE).abs() <= Decimal::new(1, 8)
}

fn add_exposure(total: &mut Weights, delta: Decimal, exposure: &Weights) {
    for (class, weight) in exposure {
        *total.entry(class.clone()).or_default() += delta * weight;
    }
}

/// What the rule does not check of the request, as it is not offered every lot: the amounts
/// within range, every day known by the order's, the exposures.
fn check_domain(r: &Request, basket: &Basket) -> Result<(), String> {
    let fees = &r.rebalancing_rule.fees;
    let money = |v: Decimal| v.abs() <= AMOUNT_LIMIT;
    let shares = |v: Decimal| v <= SHARE_LIMIT && ledger::shares(v).is_ok();
    let known = |v: NaiveDate| v.year() >= 1 && v <= r.as_of;
    if r.lots.len() > 10_000
        || !money(r.cash_usd)
        || !money(r.valued_cash_usd)
        || r.settled_cash_usd.is_some_and(|v| !money(v))
        || !money(cash_to_keep(&r.rebalancing_rule, r.cash_needed_usd)?)
        || !money(fees.commission_per_share)
        || !money(fees.min_commission)
    {
        return Err("unsupported rounded basket scale or cash/fee input".into());
    }
    for (i, lot) in r.lots.iter().enumerate() {
        if lot.symbol.is_empty()
            || lot.quantity <= Decimal::ZERO
            || !shares(lot.quantity)
            || !(Decimal::ZERO..=AMOUNT_LIMIT).contains(&lot.basis_usd)
            || !(Decimal::ZERO..=AMOUNT_LIMIT).contains(&lot.price_usd)
            || !money(lot.quantity * lot.price_usd)
            || !known(lot.holding_started)
            || !known(lot.acquired)
            || !valid_weights(&lot.exposure)
        {
            return Err(format!("invalid source lot {i}"));
        }
    }
    if (basket.buys.iter()).any(|buy| !valid_weights(&r.fund(&buy.symbol).exposure)) {
        return Err("invalid fund exposure".into());
    }
    Ok(())
}

/// Book `basket`, of the cent `rows` the rule counted, and check it.
pub(crate) fn finalize(r: &Request, basket: &Basket, rows: &Rows) -> Result<Receipt, String> {
    check_domain(r, basket)?;
    let withdrawals = basket.withdrawals.iter().map(|w| Withdrawn {
        name: w.name.clone(),
        gross_usd: w.gross_usd,
        withheld_usd: w.withheld_usd,
        net_usd: w.net_usd,
    });
    let mut out = Receipt {
        schema_version: 1,
        as_of: r.as_of,
        status: "limited",
        violations: Vec::new(),
        notes: Vec::new(),
        unsupported: Vec::new(),
        booking: None,
        sells: Vec::new(),
        purchases: Vec::new(),
        opening_allocation: Weights::new(),
        allocation: Weights::new(),
        composition: None,
        tax: None,
        withdrawals: withdrawals.collect(),
    };
    let unnamed = |lot: &Lot| lot.lot_id.is_none() || lot.originating_reference;
    if basket.sells.iter().any(|sale| unnamed(&r.lots[sale.lot])) {
        out.unsupported("Persistent broker lot IDs are unavailable for some sold lots.");
    }
    if r.tax.as_ref().is_none_or(|t| !t.owner_evidenced) {
        out.unsupported("Broker data lacks independent evidence of beneficial ownership and legal tax attribution.");
    }
    if !basket.sells.is_empty() || !basket.buys.is_empty() {
        out.unsupported("Replacement screening covers supplied broker history and modeled related securities. Complete affiliated-account history and future acquisitions are unavailable.");
        out.unsupported("Funding assumes sale proceeds at snapshot marks are available to the purchases. Fill prices, settlement timing and broker buying power are unverified.");
    }
    // One of the two is always said, so no receipt is without a limit.
    out.unsupported(if r.tax.is_some() {
        "Annual pricing uses the declared trial assumptions for US citizens resident in British Columbia."
    } else {
        "Annual tax, native CAD basis and loss carry changes require a declared tax context."
    });
    check_lots(r, &mut out);
    if let Some(tax) = &r.tax {
        tax.validate(r.as_of.year())?;
    }
    if out.violations.is_empty() {
        match ledger::execute(r, basket, rows) {
            Ok(book) => {
                if !book.keeps_reserve {
                    out.reject("budget", "Rounded buy limits and estimated costs breach available USD cash or reserve");
                }
                losses::check(r.as_of, &rows.beside, &book.sells, &mut out)?;
                let cost = book.booking.transaction_cost;
                allocate(r, basket, cost, &mut out);
                check_composition(r, basket, cost, &mut out);
                if let Some(tax) = r.tax.as_ref().filter(|_| out.violations.is_empty()) {
                    out.tax = reprice::assess(tax, basket, &book.sells, &mut out)?;
                }
                out.sells = book.sells;
                out.purchases = book.purchases;
                out.booking = Some(book.booking);
            }
            Err(error) => out.reject("book", error),
        }
    }
    if !out.violations.is_empty() {
        out.status = "rejected";
    }
    Ok(out)
}

/// No two lots of a symbol carry one broker reference, but those split from one order.
fn check_lots(r: &Request, out: &mut Receipt) {
    let mut seen = BTreeSet::new();
    for lot in &r.lots {
        if lot.lot_id.as_ref().is_some_and(|id| {
            id.is_empty() || (!lot.originating_reference && !seen.insert((&lot.symbol, id)))
        }) {
            out.reject(
                "lot_identity",
                format!("Invalid or duplicate {} lot identity", lot.symbol),
            );
        }
    }
}

/// The allocation at the marks, before the basket and after it. The booking apart
/// rounds each debit and credit to the cent and has a view at the limit prices.
fn allocate(r: &Request, basket: &Basket, cost: Decimal, out: &mut Receipt) {
    let mut opening = Weights::new();
    for lot in &r.lots {
        add_exposure(&mut opening, lot.quantity * lot.price_usd, &lot.exposure);
    }
    let mut after = opening.clone();
    let mut cash = r.valued_cash_usd - cost;
    for sale in &basket.sells {
        add_exposure(&mut after, -sale.value_usd, &r.lots[sale.lot].exposure);
        cash += sale.value_usd;
    }
    for buy in &basket.buys {
        let value = buy.mark * buy.shares;
        add_exposure(&mut after, value, &r.fund(&buy.symbol).exposure);
        cash -= value;
    }
    opening.insert("Cash".into(), r.valued_cash_usd);
    after.insert("Cash".into(), cash);
    out.opening_allocation = opening;
    out.allocation = after;
}

/// The company review of the basket and the sheltered exchanges, in signed dollars.
fn check_composition(r: &Request, basket: &Basket, cost: Decimal, out: &mut Receipt) {
    let sold = basket.sells.iter().map(|s| (&s.symbol, -s.value_usd));
    let bought = basket.buys.iter().map(|b| (&b.symbol, b.mark * b.shares));
    let exchanged = basket.exchanges.iter().flat_map(|exchange| {
        let mut accounts = r.sheltered.iter();
        let account = accounts.find(|account| account.account == exchange.account);
        account.into_iter().flat_map(|account| {
            [
                (&account.stock.symbol, exchange.stock_usd),
                (&account.bond.symbol, exchange.bond_usd),
            ]
        })
    });
    let trades = (sold.chain(bought))
        .chain(exchanged.filter(|(_, delta)| !delta.is_zero()))
        .map(|(symbol, delta_usd)| composition::Trade {
            symbol: domain::symbol::Symbol::new(symbol.as_str()),
            delta_usd,
        })
        .collect();
    match composition::review(&composition::ReviewRequest {
        model: r.composition.clone(),
        trades,
        transaction_cost_usd: cost,
    }) {
        Ok(result) => {
            // The rule has taken its company step: what is still outside is named.
            let (budget, outside): (Vec<&String>, _) = (result.violations.iter())
                .partition(|name| *name == "unidentified_exposure_budget");
            if !budget.is_empty() {
                out.reject(
                    "company_band",
                    "The trades leave more unidentified stock than its budget",
                );
            }
            let held = |name: &String| match result.fixed_target_drift_usd.get(name) {
                Some(drift) if *drift < Decimal::ZERO => format!("{name} (too little)"),
                _ => format!("{name} (too much)"),
            };
            let outside: Vec<String> = outside.into_iter().map(held).collect();
            if !outside.is_empty() {
                let outside = outside.join(", ");
                out.notes
                    .push(format!("Outside the company limit: {outside}"));
            }
            out.composition = Some(result);
        }
        Err(error) => out.reject("company_band", error.to_string()),
    }
}
