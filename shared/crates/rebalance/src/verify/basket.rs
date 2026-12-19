//! The sale and purchase checks of the order review. Each is the proved integer
//! check in `books::basket` (`shared/spec/Merrillfront/Household/BrokerBasketCheck.lean`):
//! this file only turns the request into its integers and a refusal into a
//! violation. The share units are the ledger's, a security is the index of its
//! symbol, a day is a count of days, and the windows are the proved `REPLACEMENT_DAYS` and
//! `SCREENING_DAYS`.
use std::collections::BTreeMap;

use books::basket::{
    Bought, HeldLot, Loss, REPLACEMENT_DAYS, Related, SCREENING_DAYS, Sale, Sold, check_buys,
    check_losses, check_sales,
};
use chrono::{Datelike, NaiveDate};

use rust_decimal::Decimal;

use super::{Receipt, Request, ledger};
use crate::cash_rows::{SHARE_UNIT, cents};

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
pub(crate) fn day(date: NaiveDate) -> u64 {
    let days = i64::from(date.num_days_from_ce()) - i64::from(NaiveDate::MIN.num_days_from_ce());
    u64::try_from(days).expect("no date is before the earliest")
}

/// The indices of Canadian pools. A lot or purchase with no pool is given an
/// index that no other has.
#[derive(Default)]
struct Pools<'a> {
    named: BTreeMap<&'a str, usize>,
    next: usize,
}

impl<'a> Pools<'a> {
    fn index(&mut self, name: &'a str) -> usize {
        if let Some(at) = self.named.get(name) {
            return *at;
        }
        let at = self.unique();
        self.named.insert(name, at);
        at
    }

    fn unique(&mut self) -> usize {
        let at = self.next;
        self.next += 1;
        at
    }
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

/// The proved purchase check (`check_buys`) of purchases of `bought`, in order:
/// `(0, 0)` when every one is admissible, otherwise the reason and the index of
/// the first that is not (1 barred, 2 a loss on it in the window, 3 bought twice).
/// A loss is recent when it was realized no later than the day of the order and
/// within `REPLACEMENT_DAYS` of it.
fn refused_buys<'a>(
    bought: &[&'a str],
    barred: impl Iterator<Item = &'a String>,
    recent_losses: &'a BTreeMap<String, Vec<NaiveDate>>,
    as_of: NaiveDate,
) -> (u8, usize) {
    let mut securities = Securities::default();
    let bought: Vec<usize> = bought.iter().map(|b| securities.index(b)).collect();
    let barred: Vec<usize> = barred.map(|symbol| securities.index(symbol)).collect();
    let losses: Vec<Loss> = recent_losses
        .iter()
        .flat_map(|(symbol, days)| days.iter().map(move |d| (symbol, d)))
        .map(|(symbol, d)| Loss {
            security: securities.index(symbol),
            day: day(*d),
        })
        .collect();
    check_buys(&bought, &barred, &losses, day(as_of), REPLACEMENT_DAYS)
}

/// The first of the two funds the rule may buy that the purchase check refuses
/// to buy today: barred, or with a loss realized in the last 30 days.
pub(crate) fn unbuyable<'a>(
    funds: [&'a str; 2],
    barred: impl Iterator<Item = &'a String>,
    recent_losses: &'a BTreeMap<String, Vec<NaiveDate>>,
    as_of: NaiveDate,
) -> Option<&'a str> {
    match refused_buys(&funds, barred, recent_losses, as_of) {
        (1 | 2, at) => funds.get(at).copied(),
        _ => None,
    }
}

/// No purchase is of a barred security, of one with a loss realized in the
/// window, or of one already bought. Stops at the first purchase that is not.
pub(super) fn buys(r: &Request, out: &mut Receipt) -> Result<(), String> {
    let symbols: Vec<&str> = r.buys.iter().map(|b| b.symbol.as_str()).collect();
    let (reason, at) = refused_buys(&symbols, r.non_tradable.iter(), &r.recent_losses, r.as_of);
    if reason == 0 {
        return Ok(());
    }
    let symbol = &r
        .buys
        .get(at)
        .ok_or("The purchase check refused a purchase that does not exist")?
        .symbol;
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
/// commission. Stops at the first sale that is not.
pub(super) fn losses(
    r: &Request,
    booked: &[ledger::SoldLot],
    out: &mut Receipt,
) -> Result<(), String> {
    let mut securities = Securities::default();
    let mut pools = Pools::default();
    let lots: Vec<HeldLot> = r
        .lots
        .iter()
        .enumerate()
        .map(|(i, lot)| HeldLot {
            security: securities.index(&lot.symbol),
            pool: match r.tax.as_ref().and_then(|tax| tax.native_basis.get(&i)) {
                Some(basis) => pools.index(&basis.pool),
                None => pools.unique(),
            },
            day: day(lot.acquired),
        })
        .collect();
    let buys: Vec<Bought> = r
        .buys
        .iter()
        .map(|buy| Bought {
            security: securities.index(&buy.symbol),
            pool: match &r.tax {
                Some(tax) => pools.index(tax.buy_pools.get(&buy.symbol).unwrap_or(&buy.symbol)),
                None => pools.unique(),
            },
        })
        .collect();
    let related: Vec<Related> = r
        .replacement_groups
        .iter()
        .flat_map(|(symbol, group)| group.iter().map(move |other| (symbol, other)))
        .map(|(symbol, other)| Related {
            a: securities.index(symbol),
            b: securities.index(other),
        })
        .collect();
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
