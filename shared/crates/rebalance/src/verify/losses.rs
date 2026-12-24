//! The loss check of the order review, on the cents the books record: the proved
//! `books::basket::check_losses`. The rule holds back a lot by what a share of it must
//! bring. That the cents the books release are no more than that is not proved, and this
//! reads them, beside the rule's own list (`Beside`).
use books::basket::{SCREENING_DAYS, Sale, check_losses};

use chrono::NaiveDate;
use rust_decimal::Decimal;

use super::{Receipt, ledger};
use crate::gate::{Beside, day};
use portfolio::units::cents;

/// No booked sale is at a loss, in US or Canadian dollars after commission, beside
/// what bars it. Stops at the first that is.
pub(super) fn check(
    as_of: NaiveDate,
    beside: &Beside,
    booked: &[ledger::SoldLot],
    out: &mut Receipt,
) -> Result<(), String> {
    let Beside {
        lots,
        buys,
        related,
    } = beside;
    let sales = (booked.iter().enumerate())
        .map(|(at, sale)| sold(at, sale))
        .collect::<Result<Vec<_>, _>>()?;
    let (reason, at) = check_losses(&sales, lots, buys, related, day(as_of), SCREENING_DAYS);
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
