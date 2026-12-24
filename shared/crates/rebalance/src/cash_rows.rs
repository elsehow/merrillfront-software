//! The whole-cent cash rows of a basket, defined once. The rule sizes its
//! purchases and the verifier books the basket from the same rows, so the
//! cents the rule counts are the cents the books post.
use std::collections::BTreeMap;

use books::broker_cash as cash;
use books::choice;
use portfolio::units::{cents, common_weights, from_cents, shares, to_cents};
use rust_decimal::Decimal;

/// Book share units in one share: source brokers report nine decimal places.
pub(crate) const SHARE_UNIT: u64 = 1_000_000_000;

/// The broker's charges as the decimals the request states them.
#[derive(Clone, Copy)]
pub(crate) struct Schedule {
    pub min_commission: Decimal,
    pub commission_per_share: Decimal,
    pub spread_rate: Decimal,
}

/// The most decimals the proved arithmetic reads of a fee, of the spread rate
/// and of a price. A figure stated more finely, as one divided by a price level
/// or converted at an exchange rate is, is rounded to the nearest of them.
const FEE_DIGITS: u32 = 18;
const RATE_DIGITS: u32 = 10;
pub(crate) const PRICE_DIGITS: u32 = 14;

fn magnitude(v: Decimal) -> Result<(u128, u32), &'static str> {
    let units = u128::try_from(v.mantissa()).map_err(|_| "A price, fee or rate is negative")?;
    Ok((units, v.scale()))
}

/// `v` in the nearest units of ten to minus `places`, ties to even.
fn units(v: Decimal, places: u32) -> Result<u128, &'static str> {
    let (units, scale) = magnitude(v)?;
    books::rounding::units(units, scale, places, false).ok_or("An amount exceeds the book")
}

/// `v` dollars in the unit of money of the proved rule, `books::choice::MONEY`
/// decimals of a dollar, to the nearest.
pub(crate) fn money(v: Decimal) -> Result<u128, &'static str> {
    units(v, choice::MONEY)
}

impl Schedule {
    /// The charges for the proved purchase arithmetic: both fees at one scale.
    pub(crate) fn charges(&self) -> Result<cash::Charges, &'static str> {
        let fee_scale = self.min_commission.scale();
        let fee_scale = fee_scale.max(self.commission_per_share.scale());
        let fee_scale = fee_scale.min(FEE_DIGITS);
        let spread_scale = self.spread_rate.scale().min(RATE_DIGITS);
        Ok(cash::Charges {
            minimum: units(self.min_commission, fee_scale)?,
            per_share: units(self.commission_per_share, fee_scale)?,
            fee_scale,
            spread: units(self.spread_rate, spread_scale)?,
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

/// What `quantity` shares are worth at `price`, in the unit of money of the
/// proved rule.
fn worth(quantity: Decimal, price: Decimal) -> Result<u128, &'static str> {
    units(price, PRICE_DIGITS)?
        .checked_mul(shares(quantity)?.into())
        .ok_or("USD/CAD value exceeds the cent book")
}

/// `order` with `quantity` shares more, worth `worth`.
fn join(order: choice::Sold, quantity: Decimal, worth: u128) -> Result<choice::Sold, &'static str> {
    Ok(choice::Sold {
        units: order.units.checked_add(shares(quantity)?).ok_or(ORDER)?,
        worth: order.worth.checked_add(worth).ok_or(ORDER)?,
    })
}

/// The number of each symbol for the proved rule.
pub(crate) type Securities<'a> = BTreeMap<&'a str, usize>;

/// What `sales` sell of each of `securities`, by its number: the share units
/// and their worth.
pub(crate) fn orders<'s>(
    sales: impl Iterator<Item = &'s crate::rule::Sale>,
    securities: &Securities,
) -> Result<Vec<choice::Sold>, &'static str> {
    let mut orders = vec![choice::Sold { units: 0, worth: 0 }; securities.len()];
    for sale in sales {
        let order = &mut orders[securities[sale.symbol.as_str()]];
        *order = join(*order, sale.shares, money(sale.value_usd)?)?;
    }
    Ok(orders)
}

const ORDER: &str = "An order exceeds the book";

/// Each lot's gross: a symbol's lots are one order, valued once. In the
/// order of their slots, each lot is paid what the order's shares through it
/// are worth at their marks, rounded to the nearest cent, less what those
/// before it were (`rounding::part_cents`, the function the ledger's sale
/// uses), so a symbol's lots are paid the worth of all its shares sold,
/// rounded once.
fn grosses(sold: &[Sold]) -> Result<Vec<u64>, &'static str> {
    let mut groups = BTreeMap::<&str, Vec<usize>>::new();
    for (i, s) in sold.iter().enumerate() {
        groups.entry(s.symbol).or_default().push(i);
    }
    let mut gross = vec![0; sold.len()];
    for mut indices in groups.into_values() {
        indices.sort_by_key(|&i| sold[i].slot);
        let mut before = 0u128;
        for i in indices {
            let take = worth(sold[i].quantity, sold[i].price)?;
            let cents = books::rounding::part_cents(before, take, choice::CENT)
                .and_then(|c| u64::try_from(c).ok())
                .ok_or("USD/CAD value exceeds the cent book")?;
            gross[i] = cents;
            before = before
                .checked_add(take)
                .ok_or("USD/CAD value exceeds the cent book")?;
        }
    }
    Ok(gross)
}

/// Whole-cent sale rows: each lot's gross (`grosses`), and one commission
/// for each symbol's order shared across its lots, in slot order, by the
/// running total of their gross, rounded down once.
pub(crate) fn sale_rows(sold: &[Sold], fees: &Schedule) -> Result<SaleBook, &'static str> {
    let gross = grosses(sold)?;
    let charges = fees.charges()?;
    let mut groups = BTreeMap::<&str, Vec<usize>>::new();
    let mut by_position = Vec::with_capacity(sold.len());
    let mut marks = Vec::with_capacity(sold.len());
    for (i, s) in sold.iter().enumerate() {
        let mark = s.price * s.quantity;
        let offer = cash::Offered {
            slot: s.slot,
            held: shares(s.held)?,
            shares: shares(s.quantity)?,
            gross: gross[i],
        };
        groups.entry(s.symbol).or_default().push(i);
        by_position.push((offer, None));
        marks.push(mark);
    }
    let mut spread_allowance = Decimal::ZERO;
    let mut cost = Decimal::ZERO;
    for indices in groups.values_mut() {
        // The ledger's order: the lots of one symbol by slot.
        indices.sort_by_key(|&i| sold[i].slot);
        let marked: Vec<_> = indices.iter().map(|&i| marks[i]).collect();
        let quantity: Decimal = indices.iter().map(|&i| sold[i].quantity).sum();
        let commission =
            crate::costs::commission(fees.min_commission, fees.commission_per_share, quantity);
        cost += commission + crate::costs::spread(fees.spread_rate, marked.iter().sum());
        let mut order = choice::Sold { units: 0, worth: 0 };
        for &i in indices.iter() {
            order = join(
                order,
                sold[i].quantity,
                worth(sold[i].quantity, sold[i].price)?,
            )?;
        }
        let (_, commission, spread) = choice::order(order, &charges).ok_or(ORDER)?;
        spread_allowance += from_cents(spread);
        let offers: Vec<_> = indices.iter().map(|&i| by_position[i].0).collect();
        // The commission is spread by the running total of what the lots are
        // paid, rounded down once, as the ledger spreads an order's charge
        // (`lots::charge_part`); by their marks when they are paid nothing.
        let paid: Vec<u128> = indices.iter().map(|&i| u128::from(gross[i])).collect();
        let weights = if paid.iter().any(|&p| p > 0) {
            paid
        } else {
            common_weights(&marked).ok_or("Sale weights exceed the book's capacity")?
        };
        let rows = cash::price_group(&offers, &weights, commission)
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

/// The charge in cents on one order selling `quantity` shares worth `value`
/// at the marks: the broker's commission and the spread allowance, each to
/// the cent as `sale_rows` counts them (`choice::order`).
pub(crate) fn order_charge(
    fees: &Schedule,
    quantity: Decimal,
    value: Decimal,
) -> Result<u64, &'static str> {
    let order = choice::Sold {
        units: shares(quantity)?,
        worth: money(value)?,
    };
    let (_, commission, spread) = choice::order(order, &fees.charges()?).ok_or(ORDER)?;
    commission.checked_add(spread).ok_or(ORDER)
}

/// The smallest sale of a lot of `quantity` shares: one share, or all of it when
/// it holds less.
pub(crate) fn smallest(quantity: Decimal) -> Decimal {
    quantity.min(Decimal::ONE)
}

/// The cents the smallest sale of a lot of `quantity` shares must bring after
/// its charges for no sale of it to be booked at a loss against `cost`, the
/// cost of the whole lot in money of which `rate` (in `books::postings::RATE`)
/// US dollars buy one, averaged over `lots` lots: the proved `choice::needs`,
/// and more than any sale brings when no cents are enough or a figure does not
/// fit the cent book.
pub(crate) fn needs([quantity, cost]: [Decimal; 2], rate: u64, lots: u64) -> u64 {
    let up = rust_decimal::RoundingStrategy::ToPositiveInfinity;
    let cost = to_cents(cost.round_dp_with_strategy(2, up));
    let (Ok(piece), Ok(units), Some(cost)) = (shares(smallest(quantity)), shares(quantity), cost)
    else {
        return u64::MAX;
    };
    let held = choice::Holding { units, cost, lots };
    choice::needs(rate, piece, held).unwrap_or(u64::MAX)
}

/// Whether a sale out of a lot of `quantity` shares at `price` could be booked
/// at a loss, in US dollars and in Canadian: the proved `choice::could_lose` of
/// its smallest sale, in an order of `pieces` such, against what the lot
/// `needs` in each. One whose figures the cent book does not hold could.
pub(crate) fn could_lose(
    charges: &cash::Charges,
    [quantity, price]: [Decimal; 2],
    pieces: Option<u64>,
    needs: [u64; 2],
) -> [bool; 2] {
    let least = smallest(quantity);
    let sale = join(
        choice::Sold { units: 0, worth: 0 },
        least,
        worth(least, price).unwrap_or(0),
    );
    let Ok(sale) = sale else {
        return [true; 2];
    };
    choice::could_lose(sale, pieces, charges, needs.into()).into()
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_symbols_lots_are_one_order_valued_once_in_the_order_of_their_slots() {
        // Two lots of one symbol and one of another, one share each at
        // $10.004: the symbol's two shares are worth $20.008, $20.01 once
        // rounded, paid $10.00 to the lower slot and $10.01 to the higher,
        // whatever order the sales are given in.
        let sale = |slot, symbol| Sold {
            slot,
            symbol,
            held: Decimal::ONE,
            quantity: Decimal::ONE,
            price: Decimal::new(10_004, 3),
        };
        let fees = Schedule {
            min_commission: Decimal::ZERO,
            commission_per_share: Decimal::ZERO,
            spread_rate: Decimal::ZERO,
        };
        let sold = [sale(7, "A"), sale(5, "B"), sale(2, "A")];
        let rows = sale_rows(&sold, &fees).unwrap().rows;
        let gross: Vec<(usize, u64)> = rows.iter().map(|r| (r.slot, r.gross)).collect();
        assert_eq!(gross, [(7, 1001), (5, 1000), (2, 1000)]);
    }
}
