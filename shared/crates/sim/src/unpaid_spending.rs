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
use domain::{
    currency::{Currency, USD},
    id::EventId,
    time::Timestamp,
};
use events::{Actor, EventEnvelope};
use serde::{Deserialize, Serialize};

pub const VARIANT: &str = "Funding::SpendingUnpaid";

/// The part of a month's withdrawal no account could pay, in USD.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnpaidSpending {
    pub amount: Currency<USD>,
}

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

impl UnpaidSpending {
    /// A receipt for `usd` of unpaid spending, in whole cents. `None` for less
    /// than half a cent.
    pub fn new(usd: f64) -> Option<Self> {
        let cents = (usd * 100.0).round();
        (cents >= 1.0).then(|| Self {
            amount: Currency::new(rust_decimal::Decimal::new(cents as i64, 2)),
        })
    }
    pub fn encode(&self, id: EventId, at: Timestamp, actor: Actor) -> EventEnvelope {
        events::encode_payload(self, VARIANT.into(), 1, id, at, at, actor)
    }
    pub fn decode(env: &EventEnvelope) -> Result<Self, events::CodecError> {
        events::decode_payload(env, VARIANT, 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    #[test]
    fn a_receipt_is_whole_cents() {
        assert_eq!(UnpaidSpending::new(0.0), None);
        assert_eq!(UnpaidSpending::new(3.5e-15), None);
        assert_eq!(UnpaidSpending::new(0.004), None);
        let cents = |c| Some(Currency::new(Decimal::new(c, 2)));
        assert_eq!(UnpaidSpending::new(0.006).map(|r| r.amount), cents(1));
        assert_eq!(
            UnpaidSpending::new(1_000.0 + 3.5e-12).map(|r| r.amount),
            cents(100_000)
        );
    }
}
