//! Units and rounding the account ledger shares with the proved books.

pub(crate) use portfolio::units::book_day as day;

/// Hundred-millionths of a share in one share, as `portfolio::units` counts.
pub(crate) const SHARE_UNITS: f64 = 1e8;
/// The US books' index.
pub(crate) const US: usize = 0;
/// The Canadian books' index.
#[cfg(test)]
pub(crate) use books::lots::CANADA;

/// Whole hundred-millionths of a share, rounded to the nearest.
pub(crate) fn to_units(quantity: f64) -> u64 {
    if quantity.is_finite() && quantity > 0. {
        (quantity * SHARE_UNITS).round() as u64
    } else {
        0
    }
}

/// Whole cents, rounded to the nearest; nothing below zero.
pub(crate) fn to_cents(dollars: f64) -> u64 {
    if dollars.is_finite() && dollars > 0. {
        (dollars * 100.).round() as u64
    } else {
        0
    }
}
