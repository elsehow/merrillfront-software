//! Cash reconciliation for one execution view, in whole USD cents.

pub(crate) fn reconciles(
    opening: u64,
    proceeds: u64,
    purchases: u64,
    commissions: u64,
    spread: u64,
    closing: u64,
) -> bool {
    // At most four u64 values enter either total.
    opening as u128 + proceeds as u128
        == purchases as u128 + commissions as u128 + spread as u128 + closing as u128
}

/// Only protect cash that was available before trading. The two thresholds
/// are rounded up because the closing balance is in whole cents.
pub(crate) fn keeps_reserve(opening_ceiling: u64, requested_ceiling: u64, closing: u64) -> bool {
    closing >= opening_ceiling || closing >= requested_ceiling
}
