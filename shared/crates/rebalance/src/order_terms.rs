//! The limit price of an order.
use portfolio::units::round_cents;
use rust_decimal::Decimal;

pub(crate) fn order_limit(mark: Decimal, buffer: Decimal) -> Decimal {
    let mut limit = round_cents(mark * (Decimal::ONE + buffer));
    limit.rescale(2);
    limit
}
