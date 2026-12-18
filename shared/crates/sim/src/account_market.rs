//! Account routes into an already joined historical deck. No draws, forecasts,
//! tax brackets or cash ledger are implemented here. Every observation must be
//! from this turn; absence must not fall back to a generic stock/bond return.
use domain::id::AccountId;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IncomeKind {
    Interest,
    OrdinaryDividendUs,
    CapitalGainDistributionUs,
}

/// The accounts whose synthetic sleeves stand for their own named fund or
/// credited contract rather than for the model's, as a plan routes them: a
/// credited contract or a whole-account fund stands for the whole account, a
/// bond fund for the bond sleeve. Matching without a pooled book reads them
/// from the opening (`PortfolioState::bind_fund_routes`); each month's growth
/// binds them again.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FundRoutes(BTreeMap<AccountId, crate::portfolio_state::wash_sale::OwnMarket>);

impl FundRoutes {
    /// The accounts `credited`, and those `routed` to a fund, each with
    /// whether the fund is the whole account.
    pub(crate) fn new(
        credited: impl IntoIterator<Item = AccountId>,
        routed: impl IntoIterator<Item = (AccountId, bool)>,
    ) -> Self {
        use crate::portfolio_state::wash_sale::OwnMarket;
        Self(
            credited
                .into_iter()
                .map(|id| (id, OwnMarket::Account))
                .chain(routed.into_iter().map(|(id, whole)| {
                    (
                        id,
                        if whole {
                            OwnMarket::Account
                        } else {
                            OwnMarket::Bonds
                        },
                    )
                }))
                .collect(),
        )
    }

    pub(crate) fn own_markets(
        &self,
    ) -> impl Iterator<Item = (AccountId, crate::portfolio_state::wash_sale::OwnMarket)> + '_ {
        self.0.iter().map(|(id, own)| (*id, *own))
    }
}

#[cfg(test)]
mod tests {}
