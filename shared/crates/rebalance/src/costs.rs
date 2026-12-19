//! Commission and spread arithmetic shared by the rebalancing rule and its verification.
use rust_decimal::Decimal;

pub(crate) fn commission(minimum: Decimal, per_share: Decimal, shares: Decimal) -> Decimal {
    minimum.max(per_share * shares)
}

pub(crate) fn spread(rate: Decimal, value: Decimal) -> Decimal {
    rate * value
}
