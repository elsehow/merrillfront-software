//! Explicit household funding boundary. Reserved assets continue to grow and
//! enter the estate, but cannot fund consumption/tax or receive saved pay.
use super::PortfolioState;

#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum FundingPolicy {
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
    pub(crate) fn can_fund(&self, id: &domain::id::AccountId) -> bool {
        self.account(id).is_some_and(|a| {
            self.funding_policy == FundingPolicy::Legacy
                || a.account_type.is_unrestricted_funding()
                || matches!(&self.funding_policy, FundingPolicy::Continuation {dates, as_of}
                    if dates.get(id).is_some_and(|date| date <= as_of))
        })
    }
}
