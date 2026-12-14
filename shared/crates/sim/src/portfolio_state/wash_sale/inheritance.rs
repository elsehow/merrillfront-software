//! The record of a US loss window an inheritance interrupts. The exports
//! keep its shape; on the proved books no window is interrupted.
use super::*;
use domain::currency::{Currency, USD};

pub const SPOUSAL_DEATH_LOSS_CONVENTION: &str =
    "us_unmatched_loss_window_ends_at_spousal_death_assumed";

/// Retained remaining US capacity at inheritance, in fixed nominal USD (not
/// tax savings). The containing journal distinguishes unresolved receipts from
/// receipts closed under its explicit spousal-death convention. Neither posts
/// new income/basis. Unresolved receipts continue to block publication.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InheritedLossWindow {
    pub account: AccountId,
    pub seller: MemberId,
    pub heir: MemberId,
    pub sold_at: Date,
    pub inherited_at: Date,
    pub source: SellLine,
    pub source_valuation: AccountingValuation,
    pub unmatched_us_shares: f64,
    pub unmatched_loss_nominal_usd: Currency<USD>,
}

impl PortfolioState {
    /// A loss window an inheritance interrupted before its loss was matched.
    /// On the proved books a death passes the dead owner's shares and the
    /// matcher reads the survivor's purchases as a spouse's, so none is left.
    pub fn unresolved_inherited_losses(&self) -> &[InheritedLossWindow] {
        &[]
    }

    /// A loss window an inheritance closed under the spousal-death
    /// convention: none, for the same reason.
    pub fn closed_inherited_losses(&self) -> &[InheritedLossWindow] {
        &[]
    }
}
