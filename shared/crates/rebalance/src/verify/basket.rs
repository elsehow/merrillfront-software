//! The sale and purchase checks of the order review. Each is the proved integer
//! check in `books::basket` (`shared/spec/Merrillfront/Household/BrokerBasketCheck.lean`):
//! this file only turns the request into its integers and a refusal into a
//! violation. The share units are the ledger's, a security is the index of its
//! symbol, a day is a count of days, and the window is the statutory one.
use std::collections::BTreeMap;

use books::basket::{Loss, Sold, check_buys, check_sales};
use chrono::{Datelike, NaiveDate};
use tax::replacement_window::Window;

use super::{Receipt, Request, ledger};
use crate::cash_rows::SHARE_UNIT;

/// The index of each symbol, in the order the symbols are first met.
#[derive(Default)]
struct Securities<'a>(BTreeMap<&'a str, usize>);

impl<'a> Securities<'a> {
    fn index(&mut self, symbol: &'a str) -> usize {
        let next = self.0.len();
        *self.0.entry(symbol).or_insert(next)
    }
}

/// Days since the earliest date chrono holds: whole, and ordered as the dates are.
fn day(date: NaiveDate) -> u64 {
    let days = i64::from(date.num_days_from_ce()) - i64::from(NaiveDate::MIN.num_days_from_ce());
    u64::try_from(days).expect("no date is before the earliest")
}

/// The statutory window, in days before the day of the sale, as that window gives it.
pub(super) fn window(as_of: NaiveDate) -> Result<u64, String> {
    let (first, _) = Window::STATUTORY
        .bounds(as_of)
        .map_err(|error| error.to_string())?;
    day(as_of)
        .checked_sub(day(first))
        .ok_or_else(|| "The replacement window starts after the day it is of".to_string())
}

/// Every sale names a lot, once, and sells part or all of it; a sale of part of a
/// share is of a position sold in every lot. Stops at the first sale that is not.
pub(super) fn sales(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let mut securities = Securities::default();
    let held = r
        .lots
        .iter()
        .map(|lot| ledger::shares(lot.quantity))
        .collect::<Result<Vec<_>, _>>()?;
    let of: Vec<usize> = r
        .lots
        .iter()
        .map(|lot| securities.index(&lot.symbol))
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
/// window, or of one already bought. Stops at the first purchase that is not.
pub(super) fn buys(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let mut securities = Securities::default();
    let bought: Vec<usize> = r.buys.iter().map(|b| securities.index(&b.symbol)).collect();
    let barred: Vec<usize> = r
        .blocked_buys
        .iter()
        .chain(&r.non_tradable)
        .map(|symbol| securities.index(symbol))
        .collect();
    let losses: Vec<Loss> = r
        .recent_losses
        .iter()
        .flat_map(|(symbol, days)| days.iter().map(move |d| (symbol, d)))
        .map(|(symbol, d)| Loss {
            security: securities.index(symbol),
            day: day(*d),
        })
        .collect();
    let (reason, at) = check_buys(&bought, &barred, &losses, day(r.as_of), window(r.as_of)?);
    if reason == 0 {
        return Ok(());
    }
    let symbol = &r
        .buys
        .get(at)
        .ok_or("The purchase check refused a purchase that does not exist")?
        .symbol;
    match reason {
        1 if r.blocked_buys.contains(symbol) => out.reject(
            "wash_sale",
            format!("Recent loss sale restricts buying {symbol}"),
        ),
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
