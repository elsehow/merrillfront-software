//! Mark and check the solver's proposal before prices and shares are fitted.

pub(crate) mod fund;
pub(crate) mod proposal;

use super::{
    AMOUNT_LIMIT, BTreeSet, CENT, Decimal, Deserialize, GrossRealized, SHARE_LIMIT, Violation,
    Weights, add_exposure, close, marked_sale, valid_weights, value,
};
use serde::{Deserializer, de::Error};

const AMOUNT_TOLERANCE: Decimal = Decimal::from_parts(2, 0, 0, false, 2);
const SHARE_TOLERANCE: Decimal = Decimal::from_parts(1, 0, 0, false, 7);
// The preliminary test allows for whole-share sales and mark differences.
// The rounded order review applies its own cent-level floor.
const BOND_FLOOR_TOLERANCE: Decimal = Decimal::from_parts(100, 0, 0, false, 0);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Mark {
    value: Decimal,
    exposure: Weights,
}

impl Mark {
    fn valid(&self) -> bool {
        amount(self.value) && valid_weights(&self.exposure)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct MarkRequest {
    opening: Weights,
    sells: Vec<Mark>,
    buys: Vec<Mark>,
    total_value: Option<Decimal>,
    transaction_cost: Decimal,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    sells: Vec<Sell>,
    buys: Vec<Buy>,
    opening: Weights,
    allocation: Weights,
    anchor: Weights,
    tolerance: Weights,
    bond_floor: Decimal,
    gross_gains: Decimal,
    gross_losses: Decimal,
    transaction_cost: Decimal,
    blocked_buys: BTreeSet<String>,
    non_tradable: BTreeSet<String>,
    source: Option<Source>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sell {
    symbol: String,
    lot: i64,
    quantity: Decimal,
    #[serde(deserialize_with = "pnl_with_loss_sign")]
    pnl: Decimal,
    mark: Mark,
}

fn pnl_with_loss_sign<'de, D: Deserializer<'de>>(d: D) -> Result<Decimal, D::Error> {
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Input {
        Text(String),
        Number(serde_json::Number),
    }

    let text = match Input::deserialize(d)? {
        Input::Text(text) => text,
        Input::Number(number) => number.to_string(),
    };
    let pnl = text.parse::<Decimal>().map_err(D::Error::custom)?;
    // Keep loss screening conservative when conversion rounds a tiny loss to zero.
    let significand = text.split(['e', 'E']).next().unwrap_or_default();
    if pnl.is_zero()
        && significand.starts_with('-')
        && significand.bytes().any(|b| matches!(b, b'1'..=b'9'))
    {
        return Ok(Decimal::new(-1, Decimal::MAX_SCALE));
    }
    Ok(pnl)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Buy {
    symbol: String,
    mark: Mark,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Source {
    cash_usd: Decimal,
    min_cash_reserve: Decimal,
    lots: Vec<Lot>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lot {
    symbol: String,
    quantity: Decimal,
    price: Decimal,
    basis: Decimal,
}

fn amount(value: Decimal) -> bool {
    value.abs() <= AMOUNT_LIMIT
}

fn spendable_cash(cash: Decimal, reserve: Decimal) -> Decimal {
    cash - reserve.min(cash)
}

fn allocation<'a>(
    mut opening: Weights,
    sells: impl Iterator<Item = &'a Mark>,
    buys: impl Iterator<Item = &'a Mark>,
) -> Weights {
    let changes = sells
        .map(|s| (-s.value, &s.exposure))
        .chain(buys.map(|b| (b.value, &b.exposure)));
    for (delta, exposure) in changes {
        add_exposure(&mut opening, delta, exposure);
    }
    opening
}

pub(crate) fn mark(r: MarkRequest) -> Result<Weights, String> {
    if r.sells.len() > 10_000
        || r.buys.len() > 10_000
        || r.opening.len() > 10_000
        || !r.opening.values().copied().all(amount)
        || !r.sells.iter().chain(&r.buys).all(Mark::valid)
        || !r.total_value.is_none_or(amount)
        || !amount(r.transaction_cost)
        || r.transaction_cost < Decimal::ZERO
    {
        return Err("Invalid amount or exposure in the continuous allocation".into());
    }
    let mut after = allocation(r.opening, r.sells.iter(), r.buys.iter());
    if let Some(total) = r.total_value {
        let cash = total - after.values().sum::<Decimal>() - r.transaction_cost;
        after.insert("Cash".into(), cash);
    }
    Ok(after)
}

pub(crate) fn validate(r: Request) -> Vec<Violation> {
    if r.sells.len() > 10_000
        || r.buys.len() > 10_000
        || r.opening.len() > 10_000
        || r.sells
            .iter()
            .any(|s| !s.mark.valid() || !amount(s.pnl) || s.quantity.abs() > SHARE_LIMIT)
        || r.buys.iter().any(|b| !b.mark.valid())
        || [
            r.bond_floor,
            r.gross_gains,
            r.gross_losses,
            r.transaction_cost,
        ]
        .into_iter()
        .chain(r.opening.values().copied())
        .chain(r.allocation.values().copied())
        .chain(r.anchor.values().copied())
        .chain(r.tolerance.values().copied())
        .any(|v| !amount(v))
        || r.transaction_cost < Decimal::ZERO
    {
        return vec![Violation::new(
            "invalid_input",
            "Invalid amount or exposure in the continuous proposal",
        )];
    }

    let mut violations = Vec::new();
    let mut reject = |kind, message| violations.push(Violation::new(kind, message));
    for symbol in r
        .sells
        .iter()
        .map(|s| &s.symbol)
        .chain(r.buys.iter().map(|b| &b.symbol))
        .filter(|s| r.non_tradable.contains(*s))
    {
        reject("non_tradable", format!("{symbol} is a non-tradable right."));
    }
    let buys: BTreeSet<_> = r.buys.iter().map(|b| &b.symbol).collect();
    let loss_sales: BTreeSet<_> = r
        .sells
        .iter()
        .filter(|s| s.pnl < Decimal::ZERO)
        .map(|s| &s.symbol)
        .collect();
    for symbol in loss_sales.intersection(&buys) {
        reject(
            "wash_sale",
            format!("Symbol {symbol} is both loss-sold and bought in the same plan"),
        );
    }
    for symbol in buys.into_iter().filter(|s| r.blocked_buys.contains(*s)) {
        reject(
            "wash_sale",
            format!(
                "Symbol {symbol} was sold at a loss within the last 30 days; buying it now would disallow that loss"
            ),
        );
    }
    let bonds = value(&r.allocation, "Bonds");
    if r.bond_floor > Decimal::ZERO && bonds < r.bond_floor - BOND_FLOOR_TOLERANCE {
        reject(
            "bond_floor",
            format!(
                "Post-trade bonds ${bonds:.0} below cashflow floor ${:.0}",
                r.bond_floor
            ),
        );
    }
    let mut realized = GrossRealized::default();
    for sell in &r.sells {
        realized.record(sell.pnl);
    }
    for (kind, reported, emitted) in [
        ("gains", r.gross_gains, realized.gains),
        ("losses", r.gross_losses, realized.losses),
    ] {
        if (emitted - reported).abs() > Decimal::ONE {
            reject(
                "gain_accounting",
                format!("Reported {kind} ${reported:.2} differ from ${emitted:.2} in sell orders"),
            );
        }
    }

    if !r.anchor.is_empty() {
        if r.opening.is_empty() {
            reject(
                "allocation_match",
                "Missing opening allocation for the allocation constraint".into(),
            );
        }
        let executed = allocation(
            r.opening,
            r.sells.iter().map(|s| &s.mark),
            r.buys.iter().map(|b| &b.mark),
        );
        for (class, anchor) in &r.anchor {
            let actual = value(&executed, class);
            let tolerance = r.tolerance.get(class).copied().unwrap_or(CENT);
            let difference = actual - anchor;
            if tolerance < Decimal::ZERO
                || difference.abs() > tolerance + AMOUNT_TOLERANCE
                || (actual - value(&r.allocation, class)).abs() > AMOUNT_TOLERANCE
            {
                reject(
                    "allocation_match",
                    format!(
                        "{class} differs from the financial-only allocation by ${difference:.2}; whole-share tolerance is ${tolerance:.2}"
                    ),
                );
            }
        }
    }
    if let Some(source) = &r.source {
        check_source(source, &r.sells, &r.buys, r.transaction_cost, &mut reject);
    } else if r.buys.iter().any(|b| b.mark.value <= Decimal::ZERO) {
        reject("budget", "Buy amounts must be positive".into());
    }
    violations
}

fn check_source(
    source: &Source,
    sells: &[Sell],
    buys: &[Buy],
    cost: Decimal,
    reject: &mut impl FnMut(&'static str, String),
) {
    if source.lots.len() > 10_000
        || !amount(source.cash_usd)
        || !amount(source.min_cash_reserve)
        || source
            .lots
            .iter()
            .any(|l| !amount(l.price) || !amount(l.basis) || l.quantity.abs() > SHARE_LIMIT)
    {
        reject("invalid_input", "Invalid source lot or cash amount".into());
        return;
    }
    let mut sold = vec![Decimal::ZERO; source.lots.len()];
    for sell in sells {
        let Some((lot, sold)) = usize::try_from(sell.lot)
            .ok()
            .and_then(|i| source.lots.get(i).zip(sold.get_mut(i)))
        else {
            reject("lot_quantity", format!("Unknown source lot {}", sell.lot));
            continue;
        };
        if sell.quantity <= Decimal::ZERO || lot.quantity <= Decimal::ZERO {
            reject(
                "lot_quantity",
                format!("Invalid sell quantity for {}", sell.symbol),
            );
            continue;
        }
        *sold += sell.quantity;
        if lot.symbol != sell.symbol || *sold > lot.quantity + SHARE_TOLERANCE {
            reject(
                "lot_quantity",
                format!(
                    "Sell exceeds or mismatches source lot {} ({})",
                    sell.lot, sell.symbol
                ),
            );
        }
        if !marked_sale(sell.quantity, lot.quantity, lot.price, lot.basis)
            .is_some_and(|(value, pnl)| close(sell.mark.value, value) && close(sell.pnl, pnl))
        {
            reject(
                "lot_basis",
                format!("Reported value/gain does not match source lot {}", sell.lot),
            );
        }
    }
    if buys.iter().any(|b| b.mark.value <= Decimal::ZERO) {
        reject("budget", "Buy amounts must be positive".into());
    }
    let proceeds = sells.iter().map(|s| s.mark.value).sum::<Decimal>();
    let purchases = buys.iter().map(|b| b.mark.value).sum::<Decimal>();
    let available = spendable_cash(source.cash_usd, source.min_cash_reserve) + proceeds - cost;
    if purchases > available + AMOUNT_TOLERANCE {
        reject(
            "budget",
            "Proposed trades and estimated costs breach available USD cash or reserve".into(),
        );
    }
}
