//! What the year's payments must come to (`Law/US/Paying.lean`): §6654.

/// The year before's part of the required annual payment
/// (`US.priorYear`).
pub fn prior_year(tax: u128, agi: u128) -> u128 {
    if 15000000 < agi {
        tax * 110 / 100
    } else {
        tax
    }
}
