//! Book the rule's basket on the source lots, and check of it what the rule cannot
//! know: that no loss the books record is barred, and the companies at the booked cost.
use std::collections::{BTreeMap, BTreeSet};

use crate::policy::Fees;
use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use tax_optimize::composition_optimizer as composition;

use books::broker_cash as cash;
mod ledger;
mod losses;
mod reprice;
pub(crate) use reprice::TaxContext;
#[cfg(test)]
mod tests;

pub(crate) type Weights = BTreeMap<String, Decimal>;
pub(crate) const AMOUNT_LIMIT: Decimal = Decimal::from_parts(0, 0x100, 0, false, 0);
pub(crate) const SHARE_LIMIT: Decimal = Decimal::from_parts(100_000_000, 0, 0, false, 0);

#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub struct Request {
    pub(crate) as_of: NaiveDate,
    pub(crate) cash_usd: Decimal,
    pub(crate) valued_cash_usd: Decimal,
    pub(crate) settled_cash_usd: Option<Decimal>,
    pub(crate) min_cash_reserve: Decimal,
    pub(crate) lots: Vec<Lot>,
    pub(crate) sells: Vec<Sell>,
    pub(crate) orders: Vec<Order>,
    pub(crate) fees: Fees,
    /// The rule's sheltered exchanges, as signed dollars of each fund. A
    /// positive one is a purchase the wash-sale checks count; all of them join
    /// the company review.
    pub(crate) sheltered_trades: Vec<ShelteredTrade>,
    /// Each sheltered account's last purchase of each fund: acquisitions the
    /// loss check counts.
    pub(crate) sheltered_acquisitions: Vec<Acquired>,
    /// The rule's withdrawals from sheltered accounts to the taxable account.
    /// The receipt lists them; the taxable account's books here hold only its
    /// own cash, sales and purchases.
    pub(crate) withdrawals: Vec<Withdrawn>,
    pub(crate) replacement_groups: BTreeMap<String, BTreeSet<String>>,
    pub(crate) composition: Option<composition::OptimizerRequest>,
    /// Whether the run is a review. In any other the rule does not look at companies.
    pub(crate) review: bool,
    /// The companies the rule names outside the limit: no lot it may sell brings
    /// one back.
    pub(crate) outside_company_limit: BTreeSet<String>,
    pub(crate) tax: Option<TaxContext>,
}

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

/// A sale of `quantity` shares of the lot at `lot`.
#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Sell {
    pub(crate) lot: usize,
    pub(crate) quantity: Decimal,
}

/// A purchase, at its mark and its limit.
#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Order {
    pub(crate) symbol: String,
    pub(crate) shares: u64,
    pub(crate) mark: Decimal,
    pub(crate) limit: Decimal,
    pub(crate) limit_value: Decimal,
    pub(crate) exposure: Weights,
}

#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub(crate) struct ShelteredTrade {
    pub(crate) symbol: String,
    pub(crate) delta_usd: Decimal,
}

/// A withdrawal to the taxable account: the account's name, the gross taken
/// from its cash, what is withheld and the net received.
#[derive(Clone, Debug, Serialize)]
#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub struct Withdrawn {
    pub name: String,
    pub gross_usd: Decimal,
    pub withheld_usd: Decimal,
    pub net_usd: Decimal,
}

#[cfg_attr(test, derive(Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Acquired {
    pub(crate) symbol: String,
    pub(crate) acquired: NaiveDate,
}

#[derive(Debug, Serialize)]
pub struct Violation {
    pub kind: &'static str,
    pub message: String,
}

impl Violation {
    fn new(kind: &'static str, message: impl Into<String>) -> Self {
        Self {
            kind,
            message: message.into(),
        }
    }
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
        self.violations.push(Violation::new(kind, message));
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

/// What the rule does not check of the request: the amounts within range, every day
/// known by the order's, the exposures.
fn check_domain(r: &Request) -> Result<(), String> {
    let money = |v: Decimal| v.abs() <= AMOUNT_LIMIT;
    let shares = |v: Decimal| v <= SHARE_LIMIT && ledger::shares(v).is_ok();
    let known = |v: NaiveDate| v.year() >= 1 && v <= r.as_of;
    if r.lots.len() > 10_000
        || !money(r.cash_usd)
        || !money(r.valued_cash_usd)
        || r.settled_cash_usd.is_some_and(|v| !money(v))
        || !money(r.min_cash_reserve)
        || !money(r.fees.commission_per_share)
        || !money(r.fees.min_commission)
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
    if r.orders.iter().any(|o| !valid_weights(&o.exposure))
        || (r.sheltered_acquisitions.iter()).any(|a| !known(a.acquired))
    {
        return Err("invalid fund exposure or sheltered purchase date".into());
    }
    Ok(())
}

/// Produce the cost and allocation from the same rounded book used for verification.
pub(crate) fn finalize(r: Request) -> Result<Receipt, String> {
    check_domain(&r)?;
    let mut out = Receipt {
        schema_version: 1,
        as_of: r.as_of,
        status: "verified",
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
        withdrawals: r.withdrawals.clone(),
    };
    if r.sells.iter().any(|s| {
        r.lots
            .get(s.lot)
            .is_some_and(|l| l.lot_id.is_none() || l.originating_reference)
    }) {
        out.unsupported("Persistent broker lot IDs are unavailable for some sold lots.");
    }
    if r.tax.as_ref().is_none_or(|t| !t.owner_evidenced) {
        out.unsupported("Broker data lacks independent evidence of beneficial ownership and legal tax attribution.");
    }
    if !r.sells.is_empty() || !r.orders.is_empty() {
        out.unsupported("Replacement screening covers supplied broker history and modeled related securities. Complete affiliated-account history and future acquisitions are unavailable.");
        out.unsupported("Funding assumes sale proceeds at snapshot marks are available to the purchases. Fill prices, settlement timing and broker buying power are unverified.");
    }
    if r.tax.is_some() {
        out.unsupported("Annual pricing uses the declared trial assumptions for US citizens resident in British Columbia.");
    } else {
        out.unsupported(
            "Annual tax, native CAD basis and loss carry changes require a declared tax context.",
        );
    }
    check_lots(&r, &mut out);
    if let Some(tax) = &r.tax {
        tax.validate(r.as_of.year())?;
    }
    if out.violations.is_empty() {
        match ledger::execute(&r) {
            Ok(book) => {
                if !book.keeps_reserve {
                    out.reject("budget", "Rounded buy limits and estimated costs breach available USD cash or reserve");
                }
                losses::check(&r, &book.sells, &mut out)?;
                check_allocation(&r, &book.booking, &mut out);
                check_composition(&r, book.booking.transaction_cost, &mut out);
                if out.violations.is_empty() {
                    out.tax = reprice::assess(&r, &book.sells, &mut out)?;
                }
                out.sells = book.sells;
                out.purchases = book.purchases;
                out.booking = Some(book.booking);
            }
            Err(error) => out.reject("book", error),
        }
    }
    out.status = if !out.violations.is_empty() {
        "rejected"
    } else if out.unsupported.is_empty() {
        "verified"
    } else {
        "limited"
    };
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

fn check_allocation(r: &Request, book: &ledger::Booking, out: &mut Receipt) {
    let mut opening = Weights::new();
    for lot in &r.lots {
        add_exposure(&mut opening, lot.quantity * lot.price_usd, &lot.exposure);
    }
    let mut after = opening.clone();
    for s in &r.sells {
        add_exposure(
            &mut after,
            -s.quantity * r.lots[s.lot].price_usd,
            &r.lots[s.lot].exposure,
        );
    }
    for o in &r.orders {
        add_exposure(&mut after, o.mark * Decimal::from(o.shares), &o.exposure);
    }
    // Allocation is marked in USD; the funding receipt rounds each booked debit
    // and credit in cents and has a separate limit-price view.
    let marked_proceeds: Decimal = r
        .sells
        .iter()
        .map(|s| s.quantity * r.lots[s.lot].price_usd)
        .sum();
    let marked_buys: Decimal = r
        .orders
        .iter()
        .map(|o| o.mark * Decimal::from(o.shares))
        .sum();
    after.insert(
        "Cash".into(),
        r.valued_cash_usd + marked_proceeds - marked_buys - book.transaction_cost,
    );
    opening.insert("Cash".into(), r.valued_cash_usd);
    out.opening_allocation = opening;
    out.allocation = after;
}

fn check_composition(r: &Request, cost: Decimal, out: &mut Receipt) {
    let Some(model) = &r.composition else { return };
    let trades = r
        .sells
        .iter()
        .map(|s| (&r.lots[s.lot], s.quantity))
        .map(|(lot, quantity)| (&lot.symbol, -quantity * lot.price_usd))
        .chain(
            r.orders
                .iter()
                .map(|o| (&o.symbol, o.mark * Decimal::from(o.shares))),
        )
        .chain(r.sheltered_trades.iter().map(|t| (&t.symbol, t.delta_usd)))
        .map(|(symbol, delta_usd)| composition::Trade {
            symbol: domain::symbol::Symbol::new(symbol.as_str()),
            delta_usd,
        })
        .collect();
    match composition::review(&composition::ReviewRequest {
        model: model.clone(),
        trades,
        transaction_cost_usd: cost,
    }) {
        Ok(result) => {
            // What no sale brings back is no fault of the basket, nor is a company the
            // run did not look at.
            let mut breached: Vec<&str> = vec![];
            let mut stuck: Vec<&str> = vec![];
            let mut little: Vec<&str> = vec![];
            for name in &result.violations {
                if !r.review || r.outside_company_limit.contains(name) {
                    stuck.push(name);
                } else if result.too_little(name) {
                    little.push(name);
                } else {
                    breached.push(name);
                }
            }
            if !breached.is_empty() {
                out.reject(
                    "company_band",
                    format!(
                        "The trades breach the company drift band: {}",
                        breached.join(", ")
                    ),
                );
            }
            let why = if r.review {
                "Outside the company limit, with no lot that may be sold to bring them back"
            } else {
                "Companies were not reviewed in this run. Outside the company limit"
            };
            for (why, names) in [
                (why, stuck),
                ("Held less of than the company limit allows", little),
            ] {
                if !names.is_empty() {
                    out.notes.push(format!("{why}: {}", names.join(", ")));
                }
            }
            out.composition = Some(result);
        }
        Err(error) => out.reject("company_band", error.to_string()),
    }
}
