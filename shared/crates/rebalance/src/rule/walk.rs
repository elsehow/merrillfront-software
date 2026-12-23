//! A sleeve's lots as the proved walk reads them (`books::choice`, proved in
//! `shared/spec/Merrillfront/Household/OneBasket.lean`). This file only turns
//! decimals and dates into its integers; the order is the proved functions'.
//!
//! What is rounded, and only for the walk: a price to the nearest unit of its
//! fourteenth decimal, a cost to the nearest of its twenty-third, and a lot's
//! shares down to their ninth. A caller may state a price converted at an
//! exchange rate of 28 digits; the basket's rows keep the figures as stated.
//! Prices of at most fourteen decimals, as the simulator's are, are exact.
//!
//! A lot is refused, by its reference, only when it is then worth nothing, or
//! when ten times its worth, or its cost, passes 128 bits: with fourteen
//! decimals, about a hundred trillion dollars.
use super::Lot;
use crate::cash_rows::SHARE_UNIT;
use crate::gate::{Index, day};
use books::choice::{self, Rank, reached_before};
use chrono::NaiveDate;
use portfolio::units::shares;
use rust_decimal::Decimal;
use std::cmp::Ordering;
use tax::us::cap_gains::long_term_anniversary;

/// The decimal places of a share unit.
const UNIT_DIGITS: u32 = SHARE_UNIT.ilog10();

/// The most decimals of a price the walk reads.
const PRICE_DIGITS: u32 = 14;

/// `v` in the nearest units of ten to minus `places`.
fn units(v: Decimal, places: u32) -> Option<u128> {
    let magnitude = u128::try_from(v.mantissa()).ok()?;
    books::rounding::units(magnitude, v.scale(), places, false)
}

/// `lot` in integers, its price with `digits` decimals.
fn read(lot: &Lot, security: usize, digits: u32, as_of: NaiveDate) -> Option<choice::Lot> {
    Some(choice::Lot {
        security,
        bond: lot.bond,
        units: shares(lot.quantity.trunc_with_scale(UNIT_DIGITS)).ok()?,
        price: units(lot.price_usd, digits)?,
        cost: units(lot.basis_usd, digits + UNIT_DIGITS)?,
        short: as_of <= long_term_anniversary(lot.holding_started),
        acquired: day(lot.acquired),
    })
}

/// Each lot's rank in the walk over `lots`.
fn ranks(lots: &[&Lot], as_of: NaiveDate) -> Result<Vec<Rank>, String> {
    // The digits of a price that state every price, and every cost at nine more.
    let digits = |lot: &&Lot| {
        let cost = lot.basis_usd.scale().saturating_sub(UNIT_DIGITS);
        lot.price_usd.scale().max(cost)
    };
    let digits = lots.iter().map(digits).max().unwrap_or(0).min(PRICE_DIGITS);
    let mut names = Index::default();
    lots.iter()
        .map(|lot| {
            read(lot, names.security(&lot.symbol), digits, as_of)
                .and_then(|read| choice::rank(read, SHARE_UNIT, lot.lot))
                .ok_or_else(|| {
                    format!(
                        "lot {} of {} is worth nothing, or its worth or cost is too large to order",
                        lot.lot, lot.symbol
                    )
                })
        })
        .collect()
}

/// The places of `lots` in the order a walk reaches them.
pub(super) fn order(lots: &[&Lot], as_of: NaiveDate) -> Result<Vec<usize>, String> {
    let ranks = ranks(lots, as_of)?;
    let mut order: Vec<usize> = (0..lots.len()).collect();
    order.sort_by(|a, b| {
        if reached_before(ranks[*a], ranks[*b]) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    });
    Ok(order)
}
