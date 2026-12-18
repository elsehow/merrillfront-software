//! Explicit within-security liquidation policy. Account/sleeve sourcing and
//! security exposure remain upstream decisions. This module chooses quantities;
//! realization and both jurisdictions' gain accounting stay in `realization`.
//! Highest US basis is a declared heuristic, not a claim to minimize household
//! tax (holding periods, Canadian tax, credits and replacement rules can matter).
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum LotSelection {
    #[default]
    Proportional,
    /// Sell the highest USD basis per dollar of proceeds within EACH security.
    /// Ties sell the oldest adjusted holding period, then oldest purchase,
    /// then book order. This is not an account-wide sale of selected stocks.
    UsHighestBasisWithinSecurity,
}
