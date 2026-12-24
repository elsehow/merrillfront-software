//! A sleeve's lots as the proved rule reads them (`books::choice`, proved in
//! `OneBasket.lean`, `OneBasketBand.lean` and `OneBasketCash.lean` of
//! `shared/spec/Merrillfront/Household`) and the company steps
//! (`books::companies`, proved in `OneBasketCompanies.lean`).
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
use super::{Lot, Reason};
use crate::cash_rows::{PRICE_DIGITS, SHARE_UNIT, Securities};
use crate::gate::day;
use books::broker_cash::Charges;
use books::choice::{self, Offer, reached_before};
use books::companies::{self, Companies, Terms, WHOLE};
use chrono::NaiveDate;
use portfolio::units::shares;
use rust_decimal::Decimal;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use tax::us::cap_gains::long_term_anniversary;

/// The decimal places of a share unit.
const UNIT_DIGITS: u32 = SHARE_UNIT.ilog10();

/// `v` in the nearest units of ten to minus `places`.
fn units(v: Decimal, places: u32) -> Option<u128> {
    let magnitude = u128::try_from(v.mantissa()).ok()?;
    books::rounding::units(magnitude, v.scale(), places, false)
}

/// `v` in the parts of a dollar the company steps count in, to the nearest.
pub(super) fn parts(v: Decimal) -> Result<u64, String> {
    (units(v, WHOLE.ilog10()).and_then(|v| u64::try_from(v).ok())).ok_or(TOO_LARGE.into())
}

/// `v` dollars in cents times those parts, to the nearest; nothing when a
/// rounded conversion left it below zero.
pub(super) fn cent_parts(v: Decimal) -> Result<u128, String> {
    units(v.max(Decimal::ZERO), WHOLE.ilog10() + 2).ok_or(TOO_LARGE.into())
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
    /// The place of each offer among the lots the sleeve was made of.
    places: Vec<usize>,
}

/// What a review sells of its stock lots.
pub(super) struct Trim {
    pub sold: Sales,
    /// The step that first sold of each lot, by its place.
    pub reasons: BTreeMap<usize, Reason>,
    /// The lots of which some was chosen and left out, its order too small.
    pub small: Vec<usize>,
    /// The companies no sale brings back to the limit.
    pub beyond: Vec<usize>,
    /// The dollars the band wanted beyond all the lots of the securities that
    /// stay in the basket, before it sells of another.
    pub short: Decimal,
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
        let mut found = vec![];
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
        Ok(Sleeve {
            offers: places.iter().map(|place| found[*place]).collect(),
            places,
        })
    }

    /// Sell down the walk to its first point worth `wanted` cents, or all of
    /// it (`choice::sell_down`). Returns the sales in the walk's order, and the
    /// dollars still wanted when that is all.
    ///
    /// The proved function answers whenever the offers are in order and all
    /// that is left is worth less than 2^128: the references of the lots are
    /// distinct, so their order is strict, and [`Sleeve::new`] held every lot's
    /// worth to a tenth of that. So a refusal needs many lots of about 10^14
    /// dollars each.
    pub(super) fn sell_down(&mut self, wanted: u64) -> Result<(Sales, Decimal), String> {
        let need = u128::from(wanted).checked_mul(choice::CENT);
        let need = need.ok_or(TOO_LARGE)?;
        let sold = choice::sell_down(&self.offers, SHARE_UNIT, need).ok_or(TOO_LARGE)?;
        let short = self.missing(wanted, &sold)?;
        Ok((self.note(sold)?, short))
    }

    /// What a review sells of a sleeve of stock, `wanted` cents of it for the
    /// band (`companies::trim`), in the walk's order.
    pub(super) fn trim(
        &mut self,
        companies: &Companies,
        terms: &Terms,
        wanted: u64,
    ) -> Result<Trim, String> {
        let found = companies::trim(companies, terms, &self.offers, SHARE_UNIT, wanted);
        let found = found.ok_or(TOO_LARGE)?;
        let offers = || self.offers.iter().zip(&found.excess);
        let stay: BTreeSet<usize> = (offers().filter(|(_, units)| **units > 0))
            .map(|(offer, _)| offer.security)
            .collect();
        let of_basket: Vec<u64> = (self.offers.iter().zip(&found.enough))
            .map(|(offer, units)| units * u64::from(stay.contains(&offer.security)))
            .collect();
        let short = self.missing(wanted, &of_basket)?;
        let (mut reasons, mut small) = (BTreeMap::new(), vec![]);
        for (offer, place) in self.places.iter().enumerate() {
            let reason = if found.excess[offer] > 0 && found.band[offer] == 0 {
                Reason::Excess
            } else if found.enough[offer] > 0 {
                Reason::Band
            } else {
                Reason::CompanyLimit
            };
            reasons.insert(*place, reason);
            if found.chosen[offer] > found.excess[offer] {
                small.push(*place);
            }
        }
        let beyond = (0..found.beyond.len()).filter(|at| found.beyond[*at]);
        Ok(Trim {
            beyond: beyond.collect(),
            sold: self.note(found.sold)?,
            reasons,
            small,
            short,
        })
    }

    /// The dollars by which `sold` units of each offer fall short of `wanted`
    /// cents.
    fn missing(&self, wanted: u64, sold: &[u64]) -> Result<Decimal, String> {
        let need = u128::from(wanted).checked_mul(choice::CENT);
        let mut need = need.ok_or(TOO_LARGE)?;
        for (offer, units) in self.offers.iter().zip(sold) {
            need = need.saturating_sub(offer.price * u128::from(*units));
        }
        // To the next hundred-millionth of a dollar, for a decimal to hold it.
        let short =
            i128::try_from(need.div_ceil(choice::CENT / 1_000_000)).map_err(|_| TOO_LARGE)?;
        Ok(Decimal::from_i128_with_scale(short, 8).normalize())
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
