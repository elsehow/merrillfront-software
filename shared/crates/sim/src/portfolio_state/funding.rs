//! Explicit household funding boundary. Reserved assets continue to grow and
//! enter the estate, but cannot fund consumption/tax or receive saved pay.
use super::PortfolioState;
use domain::AccountType;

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

/// One tax-aware drainage hierarchy, shared by sequencing and actual payment.
/// A rank is an ordering, not permission to access an account.
pub fn tax_drain_tier(kind: Option<&AccountType>) -> u8 {
    match kind {
        Some(AccountType::Cash) => 0,
        Some(AccountType::Taxable | AccountType::CaNonRegistered) => 1,
        Some(AccountType::Tfsa) => 2,
        Some(
            AccountType::TraditionalIra
            | AccountType::Plan401k
            | AccountType::Plan457b
            | AccountType::Rrsp
            | AccountType::Ucrp
            | AccountType::Hsa
            | AccountType::InsuranceCashValue,
        ) => 3,
        Some(AccountType::RothIra) => 4,
        Some(AccountType::Plan529 { .. }) | None => 5,
    }
}

impl PortfolioState {
    pub fn set_funding_policy(&mut self, policy: FundingPolicy) {
        self.funding_policy = policy;
    }
    pub fn advance_funding_date(&mut self, date: domain::time::Date) {
        if let FundingPolicy::Continuation { as_of, .. } = &mut self.funding_policy {
            assert!(date >= *as_of, "funding clock moved backwards");
            *as_of = date;
        }
    }
    /// The native engine models a spousal rollover. Apply the new owner's age
    /// to the approved Roth assumption; other inherited retirement access is
    /// unresolved and remains reserved rather than borrowing the old owner's facts.
    pub(crate) fn retitle_funding(
        &mut self,
        id: domain::id::AccountId,
        dob: Option<domain::time::Date>,
    ) {
        let roth = self
            .account(&id)
            .is_some_and(|a| a.account_type == AccountType::RothIra);
        if let FundingPolicy::Continuation { dates, as_of } = &mut self.funding_policy
            && dates.contains_key(&id)
        {
            let dates = std::sync::Arc::make_mut(dates);
            dates.remove(&id);
            if roth && let Some(birth) = dob {
                // Native household birthdays use actual stored dates (the YAML
                // birth-year loader currently chooses January 1).
                if let Ok(age60) =
                    domain::time::Date::from_ymd(birth.year() + 60, birth.month(), birth.day())
                {
                    dates.insert(id, age60.max(*as_of));
                }
            }
        }
    }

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
    /// Overlay cash is never an ordinary tax source; the runner-owned cash
    /// buffer is the explicit exception. Applies to legacy strategies too.
    pub fn can_pay_tax(&self, id: &domain::id::AccountId) -> bool {
        self.can_fund(id)
            && self.account(id).is_some_and(|a| {
                !a.overlay_managed || self.cash_buffer.is_some_and(|b| b.account_id == *id)
            })
    }
    /// May this account pay a premium, an annuity purchase or a down payment?
    /// Those are USD amounts taken from an account's face, so the account must
    /// be one the funding policy lets fund, the household's own (not an
    /// overlay's sleeve) and held in USD.
    pub fn can_pay_premium(&self, id: &domain::id::AccountId) -> bool {
        self.can_fund(id)
            && self.account(id).is_some_and(|a| {
                !a.overlay_managed && a.currency == domain::currency::CurrencyFacet::Usd
            })
    }
    pub fn spendable_balance(&self) -> f64 {
        self.accounts()
            .filter(|(id, _)| self.can_fund(id))
            .map(|(_, a)| a.balance_in_numeraire(self.cad_to_usd()))
            .sum()
    }
}
