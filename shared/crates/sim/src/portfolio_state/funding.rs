//! Explicit household funding boundary. Reserved assets continue to grow and
//! enter the estate, but cannot fund consumption/tax or receive saved pay.
use super::PortfolioState;

#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum FundingPolicy {
    /// Existing strategy contracts retain their historical account access.
    #[default]
    Legacy,
    /// Shared Plan policy: no implicit retirement or qualified-use access.
    UnrestrictedOnly,
    /// Approved dated access; these accounts keep their existing allocation and
    /// cannot receive saved pay. Their actual distributions retain native tax treatment.
    Continuation {
        dates:
            std::sync::Arc<std::collections::BTreeMap<domain::id::AccountId, domain::time::Date>>,
        as_of: domain::time::Date,
    },
}

impl PortfolioState {
    /// The allocation mandate and saved-pay destination cover unrestricted
    /// investment accounts, independently of retirement withdrawal eligibility.
    pub fn can_rebalance(&self, id: &domain::id::AccountId) -> bool {
        self.can_fund(id)
            && self.cash_growth(*id) != Some(super::cash::CashGrowth::ConstantNominal)
            && !self.independent_market_accounts.contains(id)
            && (self.funding_policy == FundingPolicy::Legacy
                || self
                    .account(id)
                    .is_some_and(|a| a.account_type.is_unrestricted_funding()))
    }
    pub fn can_fund(&self, id: &domain::id::AccountId) -> bool {
        self.account(id).is_some_and(|a| {
            self.funding_policy == FundingPolicy::Legacy
                || ((a.account_type.is_unrestricted_funding()
                    || matches!(&self.funding_policy, FundingPolicy::Continuation {dates, as_of}
                        if dates.get(id).is_some_and(|date| date <= as_of)))
                    && (!a.overlay_managed
                        || self.cash_buffer.is_some_and(|b| b.account_id == *id)))
        })
    }
    pub fn spendable_balance(&self) -> f64 {
        self.accounts()
            .filter(|(id, _)| self.can_fund(id))
            .map(|(_, a)| a.balance_in_numeraire(self.cad_to_usd()))
            .sum()
    }
}
