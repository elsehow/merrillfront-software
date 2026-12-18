//! The whole-cent cash rows of a basket, defined once. The rule sizes its
//! purchases and the verifier books the basket from the same rows, so the
//! cents the rule counts are the cents the books post.
use std::collections::BTreeMap;

use books::broker_cash as cash;
use portfolio::units::{common_weights, exact_units, from_cents, round_cents, to_cents};
use rust_decimal::Decimal;

/// Book share units in one share: source brokers report nine decimal places.
pub(crate) const SHARE_UNIT: u64 = 1_000_000_000;

pub(crate) fn cents(v: Decimal) -> Result<u64, &'static str> {
    to_cents(round_cents(v)).ok_or("USD/CAD value exceeds the cent book")
}

/// A share count in book share units, exact.
pub(crate) fn shares(v: Decimal) -> Result<u64, &'static str> {
    exact_units(v, 9).ok_or("Share count exceeds the share book or its precision")
}

/// The broker's charges as the decimals the request states them.
#[derive(Clone, Copy)]
pub(crate) struct Schedule {
    pub min_commission: Decimal,
    pub commission_per_share: Decimal,
    pub spread_rate: Decimal,
}

fn magnitude(v: Decimal) -> Result<(u128, u32), &'static str> {
    let units = u128::try_from(v.mantissa()).map_err(|_| "A price, fee or rate is negative")?;
    Ok((units, v.scale()))
}

impl Schedule {
    /// The charges for the proved purchase arithmetic: both fees at one scale.
    pub(crate) fn charges(&self) -> Result<cash::Charges, &'static str> {
        let (minimum, min_scale) = magnitude(self.min_commission)?;
        let (per_share, share_scale) = magnitude(self.commission_per_share)?;
        let (spread, spread_scale) = magnitude(self.spread_rate)?;
        let fee_scale = min_scale.max(share_scale);
        let widen = |units, scale| {
            books::rounding::units(units, scale, fee_scale, true).ok_or("A fee exceeds the book")
        };
        Ok(cash::Charges {
            minimum: widen(minimum, min_scale)?,
            per_share: widen(per_share, share_scale)?,
            fee_scale,
            spread,
            spread_scale,
            unit: SHARE_UNIT,
        })
    }
}

/// A purchase quote: the mark, the limit price in cents and the most shares.
pub(crate) fn quote(
    security: usize,
    mark: Decimal,
    limit: u64,
    most: u64,
) -> Result<cash::Quote, &'static str> {
    let (mark, mark_scale) = magnitude(mark)?;
    Ok(cash::Quote {
        security,
        mark,
        mark_scale,
        limit,
        most,
    })
}

/// A purchase's limit price in cents: its mark with the buffer, to the
/// nearest cent. The same figure as `order_terms::order_limit`.
pub(crate) fn limit_cents(mark: Decimal, buffer: Decimal) -> Result<u64, &'static str> {
    let (mark, mark_scale) = magnitude(mark)?;
    let (factor, factor_scale) = magnitude(Decimal::ONE + buffer)?;
    cash::limit_price(mark, mark_scale, factor, factor_scale)
        .ok_or("A purchase limit price is zero or exceeds the cent book")
}

/// A lot offered for sale.
pub(crate) struct Sold<'a> {
    /// The lot's slot in the books.
    pub slot: usize,
    pub symbol: &'a str,
    /// What the lot holds, and how much of it is sold, in shares.
    pub held: Decimal,
    pub quantity: Decimal,
    pub price: Decimal,
}

/// Sale rows in the order the sales were given, and the sales' spread
/// allowance and unrounded cost.
pub(crate) struct SaleBook {
    pub rows: Vec<cash::SaleRow>,
    /// The sum of each symbol's spread rounded to the cent.
    pub spread: Decimal,
    /// Commissions and spreads before rounding.
    pub cost: Decimal,
}

/// Whole-cent sale rows: each lot's gross at its mark, and one commission
/// for each symbol's order shared across its lots in proportion to their marks.
pub(crate) fn sale_rows(sold: &[Sold], fees: &Schedule) -> Result<SaleBook, &'static str> {
    let mut groups = BTreeMap::<&str, Vec<usize>>::new();
    let mut by_position = Vec::with_capacity(sold.len());
    let mut marks = Vec::with_capacity(sold.len());
    for (i, s) in sold.iter().enumerate() {
        let mark = s.price * s.quantity;
        let offer = cash::Offered {
            slot: s.slot,
            held: shares(s.held)?,
            shares: shares(s.quantity)?,
            gross: cents(mark)?,
        };
        groups.entry(s.symbol).or_default().push(i);
        by_position.push((offer, None));
        marks.push(mark);
    }
    let mut spread_allowance = Decimal::ZERO;
    let mut cost = Decimal::ZERO;
    for indices in groups.values() {
        let weights: Vec<_> = indices.iter().map(|&i| marks[i]).collect();
        let quantity: Decimal = indices.iter().map(|&i| sold[i].quantity).sum();
        let commission =
            crate::costs::commission(fees.min_commission, fees.commission_per_share, quantity);
        let spread = crate::costs::spread(fees.spread_rate, weights.iter().sum());
        spread_allowance += round_cents(spread);
        cost += commission + spread;
        let offers: Vec<_> = indices.iter().map(|&i| by_position[i].0).collect();
        let weights = common_weights(&weights).ok_or("Sale weights exceed the book's capacity")?;
        let rows = cash::price_group(&offers, &weights, cents(commission)?)
            .ok_or("Sale fee cannot be attributed to source lots")?;
        for (&idx, row) in indices.iter().zip(rows) {
            by_position[idx].1 = Some(row);
        }
    }
    let rows = cash::assemble_sales(&by_position)
        .ok_or("Missing or mismatched sale row for a source lot")?;
    Ok(SaleBook {
        rows,
        spread: spread_allowance,
        cost,
    })
}

/// The opening cash in whole cents and the two thresholds, each rounded up
/// because the closing balance is in whole cents.
pub(crate) struct Opening {
    pub opening: u64,
    pub cash_ceiling: u64,
    pub reserve_ceiling: u64,
}

impl Opening {
    pub(crate) fn new(cash: Decimal, reserve: Decimal) -> Result<Self, &'static str> {
        let ceiling = |v: Decimal| {
            to_cents(
                v.round_dp_with_strategy(2, rust_decimal::RoundingStrategy::ToPositiveInfinity),
            )
            .ok_or("Cash threshold exceeds the cent book")
        };
        Ok(Self {
            opening: cents(cash)?,
            cash_ceiling: ceiling(cash)?,
            reserve_ceiling: ceiling(reserve)?,
        })
    }

    /// The cash that must remain: the verifier accepts a closing balance at
    /// either threshold, so the lower one is enough.
    pub(crate) fn protected(&self) -> u64 {
        self.cash_ceiling.min(self.reserve_ceiling)
    }
}

/// Cents as a decimal with two places.
pub(crate) fn dollars(amount: u64) -> Decimal {
    let mut d = from_cents(amount);
    d.rescale(2);
    d
}
