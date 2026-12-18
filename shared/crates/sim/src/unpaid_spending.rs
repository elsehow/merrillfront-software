//! What a month's spending left unpaid, logged after the consumption fold.
//!
//! `shared/spec` (`Merrillfront/Simulator/Funding/Spec.lean`, `fund_consumed`): a need
//! the accounts cannot pay is spent less, and what is left unpaid is
//! reported. The fold works it out ([`crate::PortfolioState::unpaid_spending_usd`]);
//! the runner logs it here, only when it is not zero, so a funded path's log is
//! unchanged. The month's `Action::Withdrawal` stays the decision; scoring reads
//! it less this amount ([`crate::action::WithdrawalDecision::less_unpaid`]).
//!
//! The amount is whole cents, as every other amount is. Netting pay and
//! splitting spending in floating point can leave a fraction of a cent over
//! when the household spends exactly what it holds; less than half a cent is
//! nothing, and no receipt is logged for it.

/// `usd` rounded to whole cents: less than half a cent is nothing.
pub(crate) fn whole_cents(usd: f64) -> f64 {
    (usd * 100.0).round() / 100.0
}

/// The part of `draw` an attribution naming `named` of it names no account
/// for, which no account may pay, so it is unpaid. A sequencer that ranks
/// none of the accounts it is offered names them with nothing. Less than half
/// a cent is the rounding of the amounts named, and nothing.
pub(crate) fn unnamed(draw: f64, named: f64) -> f64 {
    let gap = draw - named;
    if gap >= 0.005 { gap } else { 0.0 }
}

#[cfg(test)]
mod tests {}
