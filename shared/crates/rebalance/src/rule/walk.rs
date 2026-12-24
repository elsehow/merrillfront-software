//! A sleeve's lots as the proved rule reads them (`books::choice`, proved in
//! `OneBasket.lean`, `OneBasketBand.lean` and `OneBasketCash.lean` of
//! `shared/spec/Merrillfront/Household`).
//! This file only turns decimals and dates into its integers and its units back
//! into shares; the order and what is sold are the proved functions'.
//!
//! What is rounded, and only for the walk: a price to the nearest unit of its
//! fourteenth decimal, a cost to the nearest of its twenty-third, and a lot's
//! shares down to their ninth. A caller may state a price converted at an
//! exchange rate of 28 digits; the basket's rows keep the figures as stated.
//! A sum to raise that a rounded worth covers to the unit can so take a share
//! more or less than the stated price would. Prices of at most fourteen
//! decimals, as the simulator's are, are exact.
//!
//! A lot that is then worth nothing ([`worthless`]) is not offered for sale. A
//! lot is refused, by its reference, only when ten times its worth, or its
//! cost, passes 128 bits: with fourteen decimals, about a hundred trillion
//! dollars.
use super::Lot;
use crate::cash_rows::{PRICE_DIGITS, SHARE_UNIT, Securities};
use crate::gate::day;
use books::broker_cash::Charges;
use books::choice::{self, Offer, reached_before};
use chrono::NaiveDate;
use portfolio::units::shares;
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use std::cmp::Ordering;
use std::collections::BTreeSet;
use tax::us::cap_gains::long_term_anniversary;

/// The decimal places of a share unit.
const UNIT_DIGITS: u32 = SHARE_UNIT.ilog10();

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

/// Whether the walk reads `lot` as worth nothing: at a price of nothing, or
/// holding less than a share unit.
pub(super) fn worthless(lot: &Lot) -> bool {
    lot.quantity.trunc_with_scale(UNIT_DIGITS).is_zero()
        || units(lot.price_usd, PRICE_DIGITS) == Some(0)
}

/// `lot` in integers.
fn read(lot: &Lot, security: usize, as_of: NaiveDate) -> Option<choice::Lot> {
    Some(choice::Lot {
        security,
        bond: lot.bond,
        units: shares(lot.quantity.trunc_with_scale(UNIT_DIGITS)).ok()?,
        price: units(lot.price_usd, PRICE_DIGITS)?,
        cost: units(lot.basis_usd, choice::MONEY)?,
        short: as_of <= long_term_anniversary(lot.holding_started),
        acquired: day(lot.acquired),
    })
}

/// The cash a sleeve is sold for: what the run's orders sell of each security
/// so far, by its number, the cash the account opens with and the cash to keep,
/// in cents, and the broker's charges.
pub(super) struct CashNeed {
    pub orders: Vec<choice::Sold>,
    pub cash: u64,
    pub keep: u64,
    pub charges: Charges,
}

/// What a caller sells of some lots: the place of each among the lots offered,
/// and its shares.
pub(super) type Sales = Vec<(usize, Decimal)>;

const TOO_LARGE: &str = "the dollars a walk over the lots counts do not fit";

/// The lots of a sleeve that the rule may sell, in the order a walk reaches
/// them, with what is still left of each.
#[derive(Clone)]
pub(super) struct Sleeve {
    /// In the order of the walk.
    offers: Vec<Offer>,
    /// The place of each offer among the lots the sleeve was made of, and the
    /// offer of each place.
    places: Vec<usize>,
    at: Vec<usize>,
    /// By place: the lot's share units.
    whole: Vec<u64>,
}

impl Sleeve {
    /// The sleeve of `offered`, none of it sold and none of it worthless. A lot
    /// of a security in `kept` may not be sold to its last part of a share.
    pub(super) fn new<'l>(
        offered: impl Iterator<Item = &'l Lot>,
        securities: &Securities,
        kept: &BTreeSet<String>,
        as_of: NaiveDate,
    ) -> Result<Self, String> {
        let (mut found, mut whole) = (vec![], vec![]);
        for lot in offered {
            let read = read(lot, securities[lot.symbol.as_str()], as_of);
            let offer = read.and_then(|read| {
                Some(Offer {
                    rank: choice::rank(read, SHARE_UNIT, lot.lot)?,
                    security: read.security,
                    price: read.price,
                    left: read.units,
                    entire: !kept.contains(&lot.symbol),
                })
            });
            let Some(offer) = offer else {
                return Err(format!(
                    "the worth or the cost of lot {} of {} is too large to order",
                    lot.lot, lot.symbol
                ));
            };
            whole.push(offer.left);
            found.push(offer);
        }
        let mut places: Vec<usize> = (0..found.len()).collect();
        places.sort_by(|a, b| {
            if reached_before(found[*a].rank, found[*b].rank) {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        });
        let mut at = vec![0; places.len()];
        for (offer, place) in places.iter().enumerate() {
            at[*place] = offer;
        }
        Ok(Sleeve {
            offers: places.iter().map(|place| found[*place]).collect(),
            places,
            at,
            whole,
        })
    }

    /// The places of the lots in the order the walk reaches them.
    pub(super) fn order(&self) -> &[usize] {
        &self.places
    }

    /// The whole shares left of the lot at `place`, when it has one.
    pub(super) fn left(&self, place: usize) -> Option<Decimal> {
        let shares = self.offers[self.at[place]].left / SHARE_UNIT;
        (shares > 0).then(|| shares.into())
    }

    /// Leave the lot at `place` out of the sleeve, or offer all of it again.
    pub(super) fn offer(&mut self, place: usize, offered: bool) {
        self.offers[self.at[place]].left = if offered { self.whole[place] } else { 0 };
    }

    /// Sell `shares` whole shares of the lot at `place`, and what that brings
    /// along (`choice::units_sold`).
    pub(super) fn sell(&mut self, place: usize, shares: Decimal) -> Result<Sales, String> {
        // A decimal zero can carry a sign, which no integer reads.
        if shares.is_zero() {
            return Ok(vec![]);
        }
        let mut taken = vec![0; self.offers.len()];
        taken[self.at[place]] = shares.to_u64().ok_or(TOO_LARGE)?;
        let sold = choice::units_sold(&self.offers, SHARE_UNIT, &taken);
        self.note(sold.ok_or(TOO_LARGE)?)
    }

    /// Sell down the walk to its first point worth `wanted` dollars, or all of
    /// it (`choice::sell_down`), and return the sales in the walk's order; with
    /// `one_lot`, no further than the nearest lot with a whole share.
    ///
    /// The proved function answers whenever the offers are in order and all
    /// that is left is worth less than 2^128: the references of the lots are
    /// distinct, so their order is strict, and [`Sleeve::new`] held every lot's
    /// worth to a tenth of that. So a refusal needs many lots of about 10^14
    /// dollars each.
    pub(super) fn sell_down(&mut self, wanted: Decimal, one_lot: bool) -> Result<Sales, String> {
        // Every worth is a whole number of units, so it covers `wanted` when it
        // covers the next whole number of them. `wanted` can be finer than a
        // unit: it can be what sales of the other sleeve left.
        let mut need = units_up(wanted, choice::MONEY).ok_or(TOO_LARGE)?;
        let nearest = self.offers.iter().find(|offer| offer.left >= SHARE_UNIT);
        if let Some(nearest) = nearest.filter(|_| one_lot) {
            let shares = nearest.left - nearest.left % SHARE_UNIT;
            need = need.min(nearest.price * u128::from(shares));
        }
        let sold = choice::sell_down(&self.offers, SHARE_UNIT, need);
        self.note(sold.ok_or(TOO_LARGE)?)
    }

    /// Sell down the walk, share by share, to its first point whose booked
    /// cents, after the charges of every order, cover the cash to keep, or all
    /// of it (`choice::raise`). Returns the sales in the walk's order, and the
    /// cents still missing when that is all.
    pub(super) fn raise(&mut self, need: &CashNeed) -> Result<(Sales, u64), String> {
        let (orders, charges) = (&need.orders, &need.charges);
        let found = choice::raise(
            &self.offers,
            SHARE_UNIT,
            orders,
            need.cash,
            need.keep,
            charges,
        );
        let raised = found.ok_or(TOO_LARGE)?;
        Ok((self.note(raised.sold)?, raised.short))
    }

    /// Take `sold` units off each offer, and name them by place in shares.
    fn note(&mut self, sold: Vec<u64>) -> Result<Sales, String> {
        let mut sales = vec![];
        for ((offer, place), units) in self.offers.iter_mut().zip(&self.places).zip(sold) {
            if units == 0 {
                continue;
            }
            offer.left = offer.left.checked_sub(units).ok_or(TOO_LARGE)?;
            let shares = Decimal::from_i128_with_scale(units.into(), UNIT_DIGITS);
            sales.push((*place, shares.normalize()));
        }
        Ok(sales)
    }
}
