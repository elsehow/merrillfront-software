//! The loss check of the order review, on the cents the books record: the proved
//! `books::basket::check_losses` (`shared/spec/Merrillfront/Household/BrokerLossCheck.lean`).
//! The rule holds back a lot by what its US cost and its Canadian pool's average need. That
//! the cents the books release are no more than that is not proved, and this reads them. This file only
//! turns the request into the check's integers and a refusal into a violation.
use books::basket::{SCREENING_DAYS, Sale, check_losses};

use rust_decimal::Decimal;

use super::{Receipt, Request, ledger};
use crate::gate::{Index, day};
use portfolio::units::cents;

/// No sale at a loss, in US or Canadian dollars, stands beside a purchase of its
/// security (or, for a Canadian loss, of its pool) or beside a lot acquired within
/// the screening window of the order that is of its security, of a related one or
/// (for a Canadian loss) of its pool. The sales are the booked ones, after
/// commission. The purchases include the sheltered exchanges', and the
/// acquisitions each sheltered account's last purchases, none in a Canadian
/// pool. Stops at the first sale that is not.
pub(super) fn check(
    r: &Request,
    booked: &[ledger::SoldLot],
    out: &mut Receipt,
) -> Result<(), String> {
    let mut index = Index::default();
    let mut lots: Vec<_> = r
        .lots
        .iter()
        .enumerate()
        .map(|(i, lot)| {
            let basis = r.tax.as_ref().and_then(|tax| tax.native_basis.get(&i));
            index.lot(&lot.symbol, basis.map(|b| b.pool.as_str()), lot.acquired)
        })
        .collect();
    // After the account's own, so a sale's lot keeps its place.
    for acquisition in &r.sheltered_acquisitions {
        lots.push(index.lot(&acquisition.symbol, None, acquisition.acquired));
    }
    let mut buys: Vec<_> = r
        .orders
        .iter()
        .map(|buy| {
            let pool = r.tax.as_ref().map(|tax| tax.buy_pool(&buy.symbol));
            index.bought(&buy.symbol, pool)
        })
        .collect();
    for symbol in sheltered_buys(r) {
        buys.push(index.bought(symbol, None));
    }
    let related = index.related(&r.replacement_groups);
    let sales = booked.iter().map(sold).collect::<Result<Vec<_>, _>>()?;
    let (reason, at) = check_losses(&sales, &lots, &buys, &related, day(r.as_of), SCREENING_DAYS);
    if reason == 0 {
        return Ok(());
    }
    let sale = booked
        .get(at)
        .ok_or("The loss check refused a sale that does not exist")?;
    let symbol = &r
        .lots
        .get(sale.source_index)
        .ok_or("The loss check refused a sale of a lot that does not exist")?
        .symbol;
    match reason {
        2 => out.reject(
            "wash_sale",
            format!("{symbol} is both loss-sold and bought"),
        ),
        3 => out.reject(
            "wash_sale",
            format!(
                "Known recent purchases restrict a loss sale of {symbol} (source lot {})",
                sale.source_index
            ),
        ),
        _ => return Err("The loss check refused a sale that names no lot".into()),
    }
    Ok(())
}

/// The funds the sheltered exchanges buy, in order, once each.
fn sheltered_buys(r: &Request) -> Vec<&str> {
    let mut symbols: Vec<&str> = vec![];
    for trade in &r.sheltered_trades {
        if trade.delta_usd > Decimal::ZERO && !symbols.contains(&trade.symbol.as_str()) {
            symbols.push(&trade.symbol);
        }
    }
    symbols
}

/// A booked sale in cents. The Canadian proceeds are below zero or a number of cents.
fn sold(sale: &ledger::SoldLot) -> Result<Sale, String> {
    let canadian = sale.cad_proceeds.zip(sale.released_basis_cad);
    let (proceeds, costs) = canadian.unzip();
    let proceeds = proceeds.unwrap_or_default();
    let costs = match costs {
        Some(costs) => [cents(costs[0])?, cents(costs[1])?, cents(costs[2])?],
        None => [0; 3],
    };
    Ok(Sale {
        lot: sale.source_index,
        gross: cents(sale.gross_proceeds_usd)?,
        commission: cents(sale.commission_usd)?,
        cost: cents(sale.released_basis_usd)?,
        canadian: canadian.is_some(),
        ca_negative: proceeds < Decimal::ZERO,
        ca_proceeds: cents(proceeds.abs())?,
        ca_cost0: costs[0],
        ca_cost1: costs[1],
        ca_cost2: costs[2],
    })
}
