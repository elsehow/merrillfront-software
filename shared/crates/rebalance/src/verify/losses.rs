//! The loss check of the order review, on the cents the books record: the proved
//! `books::basket::check_losses` (`shared/spec/Merrillfront/Household/BrokerLossCheck.lean`).
//! The rule holds back a lot by what its US cost and its Canadian pool's average need. That
//! the cents the books release are no more than that is not proved, and this reads them.
//! The lots, purchases and related pairs are the rule's own list (`Beside`): it is read
//! once, and a mistake in it is not seen here.
use books::basket::{SCREENING_DAYS, Sale, check_losses};

use rust_decimal::Decimal;

use super::{Receipt, Request, ledger};
use crate::gate::{Beside, day};
use portfolio::units::cents;

/// No sale at a loss, in US or Canadian dollars, stands beside a purchase of its
/// security (or, for a Canadian loss, of its pool) or beside a lot acquired within
/// the screening window of the order that is of its security, of a related one or
/// (for a Canadian loss) of its pool. The sales are the booked ones, after
/// commission. Sheltered purchases count, today's and each account's last. Stops at the first sale that is not.
pub(super) fn check(
    r: &Request,
    booked: &[ledger::SoldLot],
    out: &mut Receipt,
) -> Result<(), String> {
    let Beside {
        lots,
        buys,
        related,
    } = &r.beside;
    let sales = (booked.iter().enumerate())
        .map(|(at, sale)| sold(at, sale))
        .collect::<Result<Vec<_>, _>>()?;
    let (reason, at) = check_losses(&sales, lots, buys, related, day(r.as_of), SCREENING_DAYS);
    if reason == 0 {
        return Ok(());
    }
    let sale = booked
        .get(at)
        .ok_or("The loss check refused a sale that does not exist")?;
    let symbol = &sale.symbol;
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

/// The booked sale at `at` in the basket, in cents. The Canadian proceeds are below
/// zero or a number of cents.
fn sold(at: usize, sale: &ledger::SoldLot) -> Result<Sale, String> {
    let canadian = sale.cad_proceeds.zip(sale.released_basis_cad);
    let (proceeds, costs) = canadian.unzip();
    let proceeds = proceeds.unwrap_or_default();
    let costs = match costs {
        Some(costs) => [cents(costs[0])?, cents(costs[1])?, cents(costs[2])?],
        None => [0; 3],
    };
    Ok(Sale {
        lot: at,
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
