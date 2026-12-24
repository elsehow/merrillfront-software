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
use super::Lot;
use crate::cash_rows::{PRICE_DIGITS, SHARE_UNIT, Securities};
use crate::gate::day;
use books::choice::{self, Offer, reached_before};
use books::companies::WHOLE;
use chrono::NaiveDate;
use portfolio::units::shares;
use rust_decimal::Decimal;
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

/// The share units of `lot`, and what one is worth.
pub(super) fn figures(lot: &Lot) -> Option<(u64, u128)> {
    Some((
        shares(lot.quantity.trunc_with_scale(UNIT_DIGITS)).ok()?,
        units(lot.price_usd, PRICE_DIGITS)?,
    ))
}

/// `lot` in integers.
fn read(lot: &Lot, security: usize, as_of: NaiveDate) -> Option<choice::Lot> {
    let (held, price) = figures(lot)?;
    Some(choice::Lot {
        security,
        bond: lot.bond,
        units: held,
        price,
        cost: units(lot.basis_usd, choice::MONEY)?,
        short: as_of <= long_term_anniversary(lot.holding_started),
        acquired: day(lot.acquired),
    })
}

const TOO_LARGE: &str = "the dollars a walk over the lots counts do not fit";

/// `units` of a lot in shares.
pub(super) fn shares_of(units: u64) -> Decimal {
    Decimal::from_i128_with_scale(units.into(), UNIT_DIGITS).normalize()
}

/// The lots of `offered`, none of them worthless, in the order a walk reaches
/// them, and each as the proved rule reads it. A lot of a security in `kept`
/// may not be sold to its last part of a share.
pub(super) fn offers<'l>(
    offered: impl Iterator<Item = &'l Lot>,
    securities: &Securities,
    kept: &BTreeSet<String>,
    as_of: NaiveDate,
) -> Result<(Vec<&'l Lot>, Vec<Offer>), String> {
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
        found.push((lot, offer));
    }
    found.sort_by(|(_, a), (_, b)| {
        if reached_before(a.rank, b.rank) {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    });
    Ok(found.into_iter().unzip())
}

/// The dollars by which `sold` units of each of `offers` fall short of `wanted`
/// cents.
pub(super) fn missing(offers: &[Offer], sold: &[u64], wanted: u64) -> Result<Decimal, String> {
    let need = u128::from(wanted).checked_mul(choice::CENT);
    let mut need = need.ok_or(TOO_LARGE)?;
    for (offer, units) in offers.iter().zip(sold) {
        need = need.saturating_sub(offer.price * u128::from(*units));
    }
    // To the next hundred-millionth of a dollar, for a decimal to hold it.
    let short = i128::try_from(need.div_ceil(choice::CENT / 1_000_000)).map_err(|_| TOO_LARGE)?;
    Ok(Decimal::from_i128_with_scale(short, 8).normalize())
}
