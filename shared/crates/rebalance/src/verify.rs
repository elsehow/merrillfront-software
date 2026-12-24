//! Reconcile the broker's rounded orders with the independent source lot book.
use std::collections::{BTreeMap, BTreeSet};

use crate::policy::Fees;
use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use tax_optimize::composition_optimizer as composition;

use books::broker_cash as cash;
mod basket;
mod ledger;
mod reprice;
pub(crate) use reprice::TaxContext;
#[cfg(test)]
mod tests;

pub(crate) type Weights = BTreeMap<String, Decimal>;
const CENT: Decimal = Decimal::from_parts(1, 0, 0, false, 2);
pub(crate) const AMOUNT_LIMIT: Decimal = Decimal::from_parts(0, 0x100, 0, false, 0);
pub(crate) const SHARE_LIMIT: Decimal = Decimal::from_parts(100_000_000, 0, 0, false, 0);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub schema_version: u32,
    pub(crate) as_of: NaiveDate,
    pub(crate) cash_usd: Decimal,
    pub(crate) valued_cash_usd: Decimal,
    pub(crate) settled_cash_usd: Option<Decimal>,
    pub(crate) min_cash_reserve: Decimal,
    pub(crate) lots: Vec<Lot>,
    pub(crate) sells: Vec<Sell>,
    pub(crate) buys: Vec<Buy>,
    pub(crate) orders: Vec<Order>,
    pub(crate) frozen_marks: Option<Weights>,
    pub(crate) fees: Fees,
    pub(crate) reported: Reported,
    pub(crate) recent_losses: BTreeMap<String, Vec<NaiveDate>>,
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
    pub(crate) non_tradable: BTreeSet<String>,
    pub(crate) composition: Option<composition::OptimizerRequest>,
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Sell {
    pub(crate) lot: usize,
    pub(crate) lot_id: Option<String>,
    pub(crate) symbol: String,
    pub(crate) quantity: Decimal,
    pub(crate) value: Decimal,
    pub(crate) pnl: Decimal,
    pub(crate) exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Buy {
    pub(crate) symbol: String,
    pub(crate) asset_class: String,
    pub(crate) quantity: u64,
    pub(crate) value: Decimal,
    pub(crate) exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Order {
    pub(crate) symbol: String,
    pub(crate) asset_class: String,
    pub(crate) shares: u64,
    pub(crate) mark: Decimal,
    pub(crate) limit: Decimal,
    pub(crate) limit_value: Decimal,
    pub(crate) exposure: Weights,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ShelteredTrade {
    pub(crate) symbol: String,
    pub(crate) delta_usd: Decimal,
}

/// A withdrawal to the taxable account: the account's name, the gross taken
/// from its cash, what is withheld and the net received.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Withdrawn {
    pub name: String,
    pub gross_usd: Decimal,
    pub withheld_usd: Decimal,
    pub net_usd: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Acquired {
    pub(crate) symbol: String,
    pub(crate) acquired: NaiveDate,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Reported {
    pub(crate) gross_gains: Decimal,
    pub(crate) gross_losses: Decimal,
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

/// What tells a lot from another without its broker lot reference: its
/// symbol, reference, dates, quantity and cost.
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

fn close(a: Decimal, b: Decimal) -> bool {
    a.checked_sub(b).is_some_and(|delta| delta.abs() <= CENT)
}

#[derive(Default)]
struct GrossRealized {
    gains: Decimal,
    losses: Decimal,
}

impl GrossRealized {
    fn record(&mut self, pnl: Decimal) {
        self.gains += pnl.max(Decimal::ZERO);
        self.losses += (-pnl).max(Decimal::ZERO);
    }
}

fn marked_sale(
    shares: Decimal,
    held: Decimal,
    price: Decimal,
    basis: Decimal,
) -> Option<(Decimal, Decimal)> {
    let value = shares.checked_mul(price)?;
    let released = basis.checked_mul(shares.checked_div(held)?)?;
    Some((value, value.checked_sub(released)?))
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

fn check_domain(r: &Request) -> Result<(), String> {
    let money = |v: Decimal| v.abs() <= AMOUNT_LIMIT;
    let nonnegative = |v: Decimal| v >= Decimal::ZERO && money(v);
    let rate = |v: Decimal| v >= Decimal::ZERO && v <= Decimal::ONE;
    let shares = |v: Decimal| v > Decimal::ZERO && v <= SHARE_LIMIT && ledger::shares(v).is_ok();
    let valid_date = |v: NaiveDate| (1..=9999).contains(&v.year());
    if r.schema_version != 1
        || !valid_date(r.as_of)
        || r.lots.len() > 10_000
        || r.sells.len() > 10_000
        || r.orders.len() > 10_000
        || r.buys.len() > 10_000
        || !money(r.cash_usd)
        || !money(r.valued_cash_usd)
        || r.settled_cash_usd.is_some_and(|v| !money(v))
        || !nonnegative(r.min_cash_reserve)
        || !nonnegative(r.fees.commission_per_share)
        || !nonnegative(r.fees.min_commission)
        || !rate(r.fees.spread_rate)
        || !rate(r.fees.limit_buffer)
    {
        return Err("unsupported rounded basket schema, scale or cash/fee input".into());
    }
    for (i, lot) in r.lots.iter().enumerate() {
        if lot.symbol.is_empty()
            || !shares(lot.quantity)
            || !nonnegative(lot.basis_usd)
            || !nonnegative(lot.price_usd)
            || !money(lot.quantity * lot.price_usd)
            || !valid_date(lot.holding_started)
            || !valid_date(lot.acquired)
            || lot.acquired > r.as_of
            || lot.holding_started > r.as_of
            || !valid_weights(&lot.exposure)
        {
            return Err(format!("invalid source lot {i}"));
        }
    }
    if r.sells.iter().any(|s| {
        !shares(s.quantity) || !money(s.value) || !money(s.pnl) || !valid_weights(&s.exposure)
    }) || r.buys.iter().any(|b| {
        !shares(Decimal::from(b.quantity)) || !money(b.value) || !valid_weights(&b.exposure)
    }) || r.orders.iter().any(|o| {
        !shares(Decimal::from(o.shares))
            || !nonnegative(o.mark)
            || !nonnegative(o.limit)
            || !nonnegative(o.limit_value)
            || !money(o.mark * Decimal::from(o.shares))
            || !valid_weights(&o.exposure)
    }) || [r.reported.gross_gains, r.reported.gross_losses]
        .iter()
        .any(|v| !nonnegative(*v))
        || r.sheltered_trades.len() > 10_000
        || r.sheltered_acquisitions.len() > 10_000
        || r.sheltered_trades
            .iter()
            .any(|t| t.symbol.is_empty() || !money(t.delta_usd))
        || r.sheltered_acquisitions
            .iter()
            .any(|a| a.symbol.is_empty() || !valid_date(a.acquired) || a.acquired > r.as_of)
        || r.withdrawals.len() > 10_000
        || r.withdrawals.iter().any(|w| {
            w.name.is_empty()
                || ![w.gross_usd, w.withheld_usd, w.net_usd]
                    .iter()
                    .all(|v| nonnegative(*v) && money(*v))
                || w.withheld_usd.checked_add(w.net_usd) != Some(w.gross_usd)
        })
    {
        return Err("invalid amount, share count or exposure in the emitted basket".into());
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
    if !r.orders.is_empty() && r.frozen_marks.is_none() {
        out.unsupported("No independent frozen purchase marks were supplied.");
    }
    if r.tax.as_ref().is_none_or(|t| !t.owner_evidenced) {
        out.unsupported("Broker data lacks independent evidence of beneficial ownership and legal tax attribution.");
    }
    if !r.sells.is_empty() || !r.buys.is_empty() {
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
    check_orders(&r, &mut out)?;
    if let Some(tax) = &r.tax {
        tax.validate(r.as_of.year())?;
    }
    if out.violations.is_empty() {
        match ledger::execute(&r) {
            Ok(book) => {
                if !book.keeps_reserve {
                    out.reject("budget", "Rounded buy limits and estimated costs breach available USD cash or reserve");
                }
                basket::losses(&r, &book.sells, &mut out)?;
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

fn check_orders(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let mut sold = vec![Decimal::ZERO; r.lots.len()];
    let mut source_ids = BTreeSet::new();
    let mut realized = GrossRealized::default();
    for lot in &r.lots {
        if lot.lot_id.as_ref().is_some_and(|id| {
            id.is_empty() || (!lot.originating_reference && !source_ids.insert((&lot.symbol, id)))
        }) {
            out.reject(
                "lot_identity",
                format!("Invalid or duplicate {} lot identity", lot.symbol),
            );
        }
    }
    for s in &r.sells {
        // The proved sale check below refuses a sale of a lot that does not exist.
        let Some(lot) = r.lots.get(s.lot) else {
            continue;
        };
        if s.symbol != lot.symbol || s.lot_id != lot.lot_id || s.exposure != lot.exposure {
            out.reject(
                "lot_identity",
                format!(
                    "Sale identity or exposure differs from source lot {}",
                    s.lot
                ),
            );
        }
        if r.non_tradable.contains(&s.symbol) || lot.price_usd <= Decimal::ZERO {
            out.reject(
                "sale_eligibility",
                format!("Sale of {} source lot {} is ineligible", s.symbol, s.lot),
            );
        }
        let (value, pnl) = marked_sale(s.quantity, lot.quantity, lot.price_usd, lot.basis_usd)
            .ok_or_else(|| {
                format!(
                    "Sale mark or source basis exceeds the supported range for lot {}",
                    s.lot
                )
            })?;
        if !close(s.value, value) || !close(s.pnl, pnl) {
            out.reject(
                "lot_basis",
                format!("Stated mark or gain differs from source lot {}", s.lot),
            );
        }
        realized.record(pnl);
        sold[s.lot] += s.quantity;
    }
    basket::sales(r, out)?;
    let mut symbol_orders = BTreeMap::<_, (Decimal, Decimal)>::new();
    let mut references = BTreeMap::<_, usize>::new();
    let mut identities = BTreeMap::<_, usize>::new();
    for (i, lot) in r.lots.iter().enumerate() {
        let position = symbol_orders.entry(lot.symbol.as_str()).or_default();
        position.0 += sold[i];
        position.1 += lot.quantity;
        *references.entry((&lot.symbol, &lot.lot_id)).or_default() += 1;
        *identities.entry(identity(lot)).or_default() += 1;
    }
    // A lot is told apart by a broker lot reference no other lot of its symbol
    // carries, or else by its dates, quantity and cost.
    let ambiguous = |lot: &Lot| {
        let referenced = lot.lot_id.is_some()
            && !lot.originating_reference
            && references[&(&lot.symbol, &lot.lot_id)] == 1;
        !referenced && identities[&identity(lot)] > 1
    };
    for (symbol, (quantity, held)) in symbol_orders {
        if quantity > Decimal::ZERO
            && quantity < held
            && (r.sells.iter())
                .filter(|s| s.symbol == symbol)
                .any(|s| r.lots.get(s.lot).is_some_and(ambiguous))
        {
            out.reject(
                "lot_identity",
                format!(
                    "{symbol} has an ambiguous lot reference in a partial position sale: a lot \
                     sold has no broker lot reference of its own and a twin with the same \
                     dates, quantity and cost"
                ),
            );
        }
    }
    if !close(realized.gains, r.reported.gross_gains)
        || !close(realized.losses, r.reported.gross_losses)
    {
        out.reject(
            "gain_accounting",
            "Reported gross gains or losses differ from lot marks and released source basis",
        );
    }

    let mut orders = BTreeMap::new();
    for o in &r.orders {
        if orders.insert(&o.symbol, o).is_some() {
            out.reject(
                "order_match",
                format!("Multiple buy orders for {}", o.symbol),
            );
        }
    }
    let mut buys = BTreeSet::new();
    for b in &r.buys {
        buys.insert(&b.symbol);
        let Some(o) = orders.get(&b.symbol) else {
            out.reject(
                "order_match",
                format!("No rounded buy order for {}", b.symbol),
            );
            continue;
        };
        if b.quantity != o.shares
            || b.asset_class != o.asset_class
            || b.exposure != o.exposure
            || b.value <= Decimal::ZERO
            || (b.value - o.mark * Decimal::from(o.shares)).abs() > CENT
        {
            out.reject(
                "order_match",
                format!("{} plan buy differs from rounded order", b.symbol),
            );
        }
        if r.frozen_marks
            .as_ref()
            .is_some_and(|marks| marks.get(&o.symbol) != Some(&o.mark))
        {
            out.reject(
                "order_price",
                format!("{} differs from the frozen quote", o.symbol),
            );
        }
        if o.mark <= Decimal::ZERO
            || o.limit <= Decimal::ZERO
            || o.limit != crate::order_terms::order_limit(o.mark, r.fees.limit_buffer)
            || o.limit_value != o.limit * Decimal::from(o.shares)
        {
            out.reject(
                "order_price",
                format!(
                    "{} limit or reserved notional is inconsistent with its frozen mark",
                    b.symbol
                ),
            );
        }
    }
    if orders.keys().any(|s| !buys.contains(s)) {
        out.reject(
            "order_match",
            "Rounded orders contain a buy missing from the plan",
        );
    }
    basket::buys(r, out)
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
        .map(|s| (&s.symbol, -s.quantity * r.lots[s.lot].price_usd))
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
            // A company no lot can move is no fault of the basket.
            let (stuck, breached): (Vec<&String>, _) = (result.violations.iter())
                .partition(|name| r.outside_company_limit.contains(*name));
            let list = |names: Vec<&String>| {
                let names: Vec<&str> = names.into_iter().map(String::as_str).collect();
                names.join(", ")
            };
            if !breached.is_empty() {
                out.reject(
                    "company_band",
                    format!(
                        "The trades breach the company drift band: {}",
                        list(breached)
                    ),
                );
            }
            if !stuck.is_empty() {
                out.notes.push(format!(
                    "Outside the company limit, with no lot that may be sold to bring them back: {}",
                    list(stuck)
                ));
            }
            out.composition = Some(result);
        }
        Err(error) => out.reject("company_band", error.to_string()),
    }
}
