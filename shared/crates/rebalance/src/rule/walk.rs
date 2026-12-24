//! A sleeve's lots as the proved walk reads them (`books::choice`, proved in
//! `shared/spec/Merrillfront/Household/OneBasket.lean`). This file only turns
//! decimals and dates into its integers; the order is the proved functions'.
//!
//! What is rounded, and only for the walk: a price to the nearest unit of its
//! fourteenth decimal, a cost to the nearest of its twenty-third, and a lot's
//! shares down to their ninth. A caller may state a price converted at an
//! exchange rate of 28 digits; the basket's rows keep the figures as stated.
//! A sum to raise that a rounded worth covers to the unit can so take a share
//! more or less than the stated price would. Prices of at most fourteen
//! decimals, as the simulator's are, are exact.
//!
//! A lot is refused, by its reference, only when it is then worth nothing, or
//! when ten times its worth, or its cost, passes 128 bits: with fourteen
//! decimals, about a hundred trillion dollars.
use super::Lot;
use crate::cash_rows::SHARE_UNIT;
use crate::gate::{Index, day};
use books::choice::{self, Item, reached_before};
use chrono::NaiveDate;
use portfolio::units::shares;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::cmp::Ordering;
use std::collections::BTreeMap;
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

/// `v` in units of ten to minus `places`, rounded up.
fn units_up(v: Decimal, places: u32) -> Option<u128> {
    let finer = v.scale().saturating_sub(places);
    let digits = places - (v.scale() - finer);
    let magnitude = u128::try_from(v.mantissa()).ok()?;
    magnitude
        .div_ceil(10u128.checked_pow(finer)?)
        .checked_mul(10u128.checked_pow(digits)?)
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

/// A walk over the lots of a sleeve: what each is to the proved walk, and the
/// order in which it reaches them.
pub(super) struct Walk {
    lots: Vec<choice::Lot>,
    /// By place: the lot's whole shares, or no share for a lot under one.
    items: Vec<Item>,
    /// The places in the order the walk reaches them.
    order: Vec<usize>,
    /// The decimals of a price in `lots`.
    digits: u32,
}

impl Walk {
    pub(super) fn new<'l>(
        offered: impl Iterator<Item = &'l Lot> + Clone,
        as_of: NaiveDate,
    ) -> Result<Self, String> {
        // The digits of a price that state every price, and every cost at nine
        // more.
        let digits = |lot: &Lot| {
            let cost = lot.basis_usd.scale().saturating_sub(UNIT_DIGITS);
            lot.price_usd.scale().max(cost)
        };
        let digits = offered
            .clone()
            .map(digits)
            .max()
            .unwrap_or(0)
            .min(PRICE_DIGITS);
        let mut names = Index::default();
        let (mut lots, mut items) = (vec![], vec![]);
        for lot in offered {
            let read = read(lot, names.security(&lot.symbol), digits, as_of);
            let item = read.and_then(|read| {
                choice::whole_shares(read, SHARE_UNIT, lot.lot).or_else(|| {
                    Some(Item {
                        rank: choice::rank(read, SHARE_UNIT, lot.lot)?,
                        count: 0,
                        each: 0,
                        last: 0,
                    })
                })
            });
            let (Some(read), Some(item)) = (read, item) else {
                return Err(format!(
                    "lot {} of {} is worth nothing, or its worth or cost is too large to order",
                    lot.lot, lot.symbol
                ));
            };
            lots.push(read);
            items.push(item);
        }
        let mut order: Vec<usize> = (0..items.len()).collect();
        order.sort_by(|a, b| {
            if reached_before(items[*a].rank, items[*b].rank) {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        });
        Ok(Walk {
            lots,
            items,
            order,
            digits,
        })
    }

    /// The places of the lots in the order the walk reaches them.
    pub(super) fn order(&self) -> &[usize] {
        &self.order
    }

    /// The sales of the first point of the walk worth `wanted` dollars, or of
    /// all it reaches: places and whole shares, in the order of the walk. `left`
    /// gives the whole shares still to sell at a place, and `exit`, when a sale
    /// there may exit the lot's security, the whole shares still held of it
    /// and the places of its lots. The last whole share of such a security
    /// brings along the parts of a share of all its lots; one held only in
    /// parts of a share is one piece, given as no whole share of the first of
    /// its lots the walk reaches.
    ///
    /// The proved walk answers whenever its items are in order, none is empty,
    /// and each is worth less than 2^128: the references of the lots are
    /// distinct, so their order is strict; no empty item is made; and every
    /// lot's worth was held to a tenth of that in [`Walk::new`]. So a refusal
    /// needs parts of a share in many lots of about 10^14 dollars each.
    pub(super) fn reach<'e>(
        &self,
        left: impl Fn(usize) -> Decimal,
        exit: impl Fn(usize) -> Option<(Decimal, &'e [usize])>,
        wanted: Decimal,
    ) -> Result<Vec<(usize, Decimal)>, String> {
        const TOO_LARGE: &str = "the dollars a walk over the lots counts do not fit";
        let parts = |places: &[usize]| {
            places.iter().try_fold(0u128, |worth, at| {
                let lot = &self.lots[*at];
                let part = u128::from(lot.units % SHARE_UNIT);
                worth.checked_add(lot.price.checked_mul(part)?)
            })
        };
        // Every worth is a whole number of units, so it covers `wanted` when it
        // covers the next whole number of them. `wanted` can be finer than a
        // unit: it can be what sales of the other sleeve left.
        let need = units_up(wanted, self.digits + UNIT_DIGITS).ok_or(TOO_LARGE)?;
        let (mut places, mut items) = (vec![], vec![]);
        // The whole shares the walk has reached of each security it may exit.
        let mut reached: BTreeMap<usize, Decimal> = BTreeMap::new();
        for at in &self.order {
            let (whole, mut item) = (left(*at), self.items[*at]);
            item.count = whole.to_u64().ok_or(TOO_LARGE)?;
            if let Some((held, lots)) = exit(*at) {
                let security = self.lots[*at].security;
                let first = !reached.contains_key(&security);
                let so_far = reached.entry(security).or_default();
                *so_far += whole;
                if item.count > 0 && *so_far == held {
                    item.last = parts(lots).ok_or(TOO_LARGE)?;
                } else if held == Decimal::ZERO && first {
                    (item.count, item.each) = (1, parts(lots).ok_or(TOO_LARGE)?);
                }
            }
            if item.count > 0 {
                places.push((*at, whole));
                items.push(item);
            }
        }
        let taken = choice::walk(&items, need).ok_or(TOO_LARGE)?;
        Ok(places
            .into_iter()
            .zip(taken)
            .filter(|(_, pieces)| *pieces > 0)
            .map(|((at, whole), pieces)| (at, whole.min(pieces.into())))
            .collect())
    }
}
