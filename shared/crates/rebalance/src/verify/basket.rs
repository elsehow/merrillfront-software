//! The sale and purchase checks of the order review. Each is the proved integer
//! check in `books::basket` (`shared/spec/Merrillfront/Household/BrokerBasketCheck.lean`):
//! this file only turns the request into its integers and a refusal into a
//! violation. The share units are the ledger's; securities, pools, days and the
//! related pairs are the wash-sale gate's (`crate::gate`), which the rule runs
//! too.
use books::basket::{SCREENING_DAYS, Sale, Sold, check_losses, check_sales};

use rust_decimal::Decimal;

use super::{Receipt, Request, ledger};
use crate::cash_rows::SHARE_UNIT;
use crate::gate::{Index, Purchases, day};
use portfolio::units::cents;

/// Every sale names a lot, once, and sells part or all of it; a sale of part of a
/// share is of a position sold in every lot. Stops at the first sale that is not.
pub(super) fn sales(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let mut securities = Index::default();
    let held = r
        .lots
        .iter()
        .map(|lot| ledger::shares(lot.quantity))
        .collect::<Result<Vec<_>, _>>()?;
    let of: Vec<usize> = r
        .lots
        .iter()
        .map(|lot| securities.security(&lot.symbol))
        .collect();
    let sold = r
        .sells
        .iter()
        .map(|s| {
            Ok(Sold {
                lot: s.lot,
                units: ledger::shares(s.quantity)?,
            })
        })
        .collect::<Result<Vec<_>, &str>>()?;
    let (reason, at) = check_sales(&held, &of, SHARE_UNIT, &sold);
    if reason == 0 {
        return Ok(());
    }
    let s = r
        .sells
        .get(at)
        .ok_or("The sale check refused a sale that does not exist")?;
    match reason {
        1 => out.reject("lot_identity", format!("Unknown source lot {}", s.lot)),
        2 => out.reject(
            "lot_quantity",
            format!(
                "Source lot {} is sold more than once, by the sale of {} at position {at}",
                s.lot, s.symbol
            ),
        ),
        3 => out.reject(
            "lot_quantity",
            format!(
                "The sale of {} source lot {} sells nothing or more than the lot holds",
                s.symbol, s.lot
            ),
        ),
        _ => out.reject(
            "required_exit",
            format!(
                "{} requires the sale of every source lot: the sale of source lot {} \
                 sells part of a share",
                s.symbol, s.lot
            ),
        ),
    }
    Ok(())
}

/// No purchase is of a barred security, of one with a loss realized in the
/// window on it or on a security that lists it, or of one already bought. The
/// purchases are the basket's, then each fund the sheltered exchanges buy that
/// the basket does not. Stops at the first purchase that is not.
pub(super) fn buys(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let mut index = Index::default();
    let mut bought: Vec<usize> = r.buys.iter().map(|b| index.security(&b.symbol)).collect();
    let mut names: Vec<&str> = r.buys.iter().map(|b| b.symbol.as_str()).collect();
    for symbol in sheltered_buys(r) {
        let security = index.security(symbol);
        if !bought.contains(&security) {
            bought.push(security);
            names.push(symbol);
        }
    }
    let related = index.related(&r.replacement_groups);
    let (reason, at) = Purchases::new(
        &mut index,
        r.non_tradable.iter(),
        &r.recent_losses,
        &related,
        r.as_of,
    )
    .refused(&bought);
    if reason == 0 {
        return Ok(());
    }
    let symbol = names
        .get(at)
        .ok_or("The purchase check refused a purchase that does not exist")?;
    match reason {
        1 => out.reject(
            "buy_eligibility",
            format!("{symbol} is ineligible for purchase"),
        ),
        2 => out.reject(
            "wash_sale",
            format!("Recent loss sale restricts buying {symbol}"),
        ),
        _ => out.reject("order_match", format!("Multiple plan buys for {symbol}")),
    }
    Ok(())
}

/// No sale at a loss, in US or Canadian dollars, stands beside a purchase of its
/// security (or, for a Canadian loss, of its pool) or beside a lot acquired within
/// the screening window of the order that is of its security, of a related one or
/// (for a Canadian loss) of its pool. The sales are the booked ones, after
/// commission. The purchases include the sheltered exchanges', and the
/// acquisitions each sheltered account's last purchases, none in a Canadian
/// pool. Stops at the first sale that is not.
pub(super) fn losses(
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
        .buys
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
