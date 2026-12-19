//! Reconcile the broker's rounded orders with the independent source lot book.
use std::collections::{BTreeMap, BTreeSet};

use chrono::{Datelike, NaiveDate};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use tax::replacement_window::Window;
use tax_optimize::composition_optimizer as composition;

use books::broker_cash as cash;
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
    pub(crate) replacement_groups: BTreeMap<String, BTreeSet<String>>,
    pub(crate) blocked_buys: BTreeSet<String>,
    pub(crate) non_tradable: BTreeSet<String>,
    pub(crate) composition: Option<composition::OptimizerRequest>,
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
    pub(crate) action: String,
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
pub(crate) struct Fees {
    pub(crate) commission_per_share: Decimal,
    pub(crate) min_commission: Decimal,
    pub(crate) spread_rate: Decimal,
    pub(crate) limit_buffer: Decimal,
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
    pub unsupported: Vec<String>,
    pub booking: Option<ledger::Booking>,
    pub sells: Vec<ledger::SoldLot>,
    pub purchases: Vec<ledger::BoughtOrder>,
    pub opening_allocation: Weights,
    pub allocation: Weights,
    pub composition: Option<composition::CompanyReview>,
    pub tax: Option<reprice::TaxReceipt>,
}

impl Receipt {
    fn reject(&mut self, kind: &'static str, message: impl Into<String>) {
        self.violations.push(Violation::new(kind, message));
    }

    fn unsupported(&mut self, message: &str) {
        self.unsupported.push(message.into());
    }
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
        unsupported: Vec::new(),
        booking: None,
        sells: Vec::new(),
        purchases: Vec::new(),
        opening_allocation: Weights::new(),
        allocation: Weights::new(),
        composition: None,
        tax: None,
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
    if let Some(tax) = &r.tax {
        if tax.household_evidence.is_none() {
            out.unsupported("Annual pricing uses the declared trial assumptions for US citizens resident in British Columbia.");
        }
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
                for sale in &book.sells {
                    let canadian_loss = sale
                        .ca_gain_cad
                        .is_some_and(|gains| gains.into_iter().any(|gain| gain < Decimal::ZERO));
                    if sale.tax_gain_usd < Decimal::ZERO || canadian_loss {
                        check_loss(&r, sale.source_index, canadian_loss, &mut out)?;
                    }
                }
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

fn check_loss(
    r: &Request,
    idx: usize,
    canadian_loss: bool,
    out: &mut Receipt,
) -> Result<(), String> {
    let lot = &r.lots[idx];
    let canada_pool = r
        .tax
        .as_ref()
        .filter(|_| canadian_loss)
        .and_then(|tax| tax.native_basis.get(&idx).map(|basis| (tax, &basis.pool)));
    let same_pool = |buy: &Buy| {
        canada_pool.is_some_and(|(tax, pool)| {
            tax.buy_pools.get(&buy.symbol).unwrap_or(&buy.symbol) == pool
        })
    };
    if r.buys
        .iter()
        .any(|buy| buy.symbol == lot.symbol || same_pool(buy))
    {
        out.reject(
            "wash_sale",
            format!("{} is both loss-sold and bought", lot.symbol),
        );
    }
    let window = Window::screening(31)?;
    let related = r.replacement_groups.get(&lot.symbol);
    let known = r
        .lots
        .iter()
        .enumerate()
        .filter(|(i, l)| {
            l.symbol == lot.symbol
                || related.is_some_and(|v| v.contains(&l.symbol))
                || canada_pool.is_some_and(|(tax, pool)| {
                    tax.native_basis.get(i).is_some_and(|b| &b.pool == pool)
                })
        })
        .any(|(_, l)| window.contains_delta(l.acquired.signed_duration_since(r.as_of).num_days()));
    if known {
        out.reject(
            "wash_sale",
            format!(
                "Known recent purchases restrict a loss sale of {} (source lot {idx})",
                lot.symbol
            ),
        );
    }
    Ok(())
}

fn check_orders(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let mut sold = vec![Decimal::ZERO; r.lots.len()];
    let mut complete = BTreeSet::new();
    let mut exits = BTreeSet::new();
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
        let Some(lot) = r.lots.get(s.lot) else {
            out.reject("lot_identity", format!("Unknown source lot {}", s.lot));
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
        if r.non_tradable.contains(&s.symbol)
            || !matches!(
                s.action.as_str(),
                "sell" | "swap" | "harvest" | "rebal_sell" | "consolidate"
            )
            || lot.price_usd <= Decimal::ZERO
        {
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
        if pnl < Decimal::ZERO {
            check_loss(r, s.lot, false, out)?;
        }
        realized.record(pnl);
        if !sold[s.lot].is_zero()
            || s.quantity > lot.quantity
            || (s.action != "rebal_sell" && s.quantity != lot.quantity)
        {
            out.reject(
                "lot_quantity",
                format!(
                    "Invalid repeated, oversized or non-whole lot sale of {} source lot {}",
                    s.symbol, s.lot
                ),
            );
        }
        sold[s.lot] += s.quantity;
        if !s.quantity.fract().is_zero() {
            complete.insert(s.symbol.as_str());
        }
        if s.action == "consolidate" {
            exits.insert(s.symbol.as_str());
        }
    }
    complete.extend(&exits);
    for symbol in complete {
        if !r.lots.iter().any(|l| l.symbol == symbol)
            || r.lots
                .iter()
                .enumerate()
                .any(|(i, l)| l.symbol == symbol && sold[i] != l.quantity)
        {
            out.reject(
                "required_exit",
                format!("{symbol} requires the sale of every source lot"),
            );
        }
    }
    let mut symbol_orders = BTreeMap::<_, (Decimal, Decimal)>::new();
    let mut fallback_keys = BTreeMap::<_, usize>::new();
    for (i, lot) in r.lots.iter().enumerate() {
        let position = symbol_orders.entry(lot.symbol.as_str()).or_default();
        position.0 += sold[i];
        position.1 += lot.quantity;
        if lot.lot_id.is_none() || lot.originating_reference {
            *fallback_keys
                .entry((
                    lot.symbol.as_str(),
                    &lot.lot_id,
                    lot.acquired,
                    lot.holding_started,
                    lot.quantity,
                    lot.basis_usd,
                ))
                .or_default() += 1;
        }
    }
    for (symbol, (quantity, held)) in symbol_orders {
        if quantity > Decimal::ZERO
            && quantity < held
            && r.sells.iter().filter(|s| s.symbol == symbol).any(|s| {
                r.lots.get(s.lot).is_some_and(|lot| {
                    (lot.lot_id.is_none() || lot.originating_reference)
                        && fallback_keys
                            .get(&(
                                symbol,
                                &lot.lot_id,
                                lot.acquired,
                                lot.holding_started,
                                lot.quantity,
                                lot.basis_usd,
                            ))
                            .is_some_and(|count| *count > 1)
                })
            })
        {
            out.reject(
                "lot_identity",
                format!("{symbol} has an ambiguous lot reference in a partial position sale"),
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
        if !buys.insert(&b.symbol) {
            out.reject(
                "order_match",
                format!("Multiple plan buys for {}", b.symbol),
            );
        }
        if exits.contains(b.symbol.as_str()) {
            out.reject(
                "required_exit",
                format!("{} cannot be repurchased in a complete exit", b.symbol),
            );
        }
        if r.non_tradable.contains(&b.symbol) {
            out.reject(
                "buy_eligibility",
                format!("{} is ineligible for purchase", b.symbol),
            );
        }
        let prior = r.recent_losses.get(&b.symbol).is_some_and(|v| {
            v.iter().any(|day| {
                *day <= r.as_of
                    && Window::STATUTORY
                        .contains_delta(day.signed_duration_since(r.as_of).num_days())
            })
        });
        if r.blocked_buys.contains(&b.symbol) || prior {
            out.reject(
                "wash_sale",
                format!("Recent loss sale restricts buying {}", b.symbol),
            );
        }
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
    Ok(())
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
            if !result.within_band {
                out.reject(
                    "company_band",
                    format!(
                        "The trades breach the company drift band: {}",
                        result.violations.join(", ")
                    ),
                );
            }
            out.composition = Some(result);
        }
        Err(error) => out.reject("company_band", error.to_string()),
    }
}
