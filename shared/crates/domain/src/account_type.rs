//! `AccountType` — enumerates account tax-treatment categories.
//!
//! Per arch doc § Portfolio + Accounts. Variants cover US + CA registered
//! account types relevant to the household demographic; additive when new
//! jurisdictions / account types are needed.

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AccountType {
    /// Standard non-registered taxable brokerage account.
    Taxable,
    /// US Traditional IRA.
    TraditionalIra,
    /// US Roth IRA.
    RothIra,
    /// US 401(k), employer-sponsored.
    Plan401k,
    /// US 457(b), governmental / non-profit employer-sponsored deferred compensation. Tax treatment mirrors 401(k) (pre-tax contributions, taxable on withdrawal) but lacks the 10% early-withdrawal penalty.
    Plan457b,
    /// UC Retirement Plan (UCRP) — University of California defined-benefit plan with a member-accumulation balance. Modeled as a pre-tax retirement account for portfolio accounting; benefit-stream semantics not yet captured.
    Ucrp,
    /// US Health Savings Account.
    Hsa,
    /// US 529 college savings; carries the named beneficiary.
    Plan529 { beneficiary: crate::id::MemberId },
    /// CA Registered Retirement Savings Plan.
    Rrsp,
    /// CA Tax-Free Savings Account.
    Tfsa,
    /// Whole-/permanent-life-insurance cash value (merrillfront-7iky spike).
    /// Non-market: the balance is driven solely by the life-insurance overlay
    /// (premiums + the policy's declared accumulation), never by the market
    /// sleeve returns — so it is never rebalanced. Tax-deferred: draws are
    /// tax-free in this spike (like Roth/TFSA/HSA), no taxable event on
    /// withdrawal. Non-market growth, draw-order, and accumulation logic land
    /// in later 7iky tasks.
    InsuranceCashValue,
    /// CA non-registered (taxable) account.
    CaNonRegistered,
    /// Bank checking / savings / money-market cash account. No tax-deferral;
    /// distinct from `Taxable` brokerage so consumers can recognize "this is
    /// cash, not securities" without inspecting holdings.
    Cash,
}

impl AccountType {
    /// Ordinary household funding without a retirement/qualified-use access
    /// assumption. Other assets remain reserved until an explicit policy exists.
    pub fn is_unrestricted_funding(self) -> bool {
        matches!(self, Self::Cash | Self::Taxable | Self::CaNonRegistered)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::id::MemberId;

    #[test]
    fn account_type_serde_roundtrip_taxable() {
        let a = AccountType::Taxable;
        let json = serde_json::to_string(&a).unwrap();
        let back: AccountType = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn account_type_serde_roundtrip_529_carries_beneficiary() {
        let b = MemberId::new();
        let a = AccountType::Plan529 { beneficiary: b };
        let json = serde_json::to_string(&a).unwrap();
        let back: AccountType = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn account_type_serde_roundtrip_plan457b() {
        let a = AccountType::Plan457b;
        let json = serde_json::to_string(&a).unwrap();
        let back: AccountType = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn account_type_serde_roundtrip_ucrp() {
        let a = AccountType::Ucrp;
        let json = serde_json::to_string(&a).unwrap();
        let back: AccountType = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn account_type_serde_roundtrip_cash() {
        let a = AccountType::Cash;
        let json = serde_json::to_string(&a).unwrap();
        let back: AccountType = serde_json::from_str(&json).unwrap();
        assert_eq!(a, back);
    }

    #[test]
    fn account_type_variants_are_distinct() {
        assert_ne!(AccountType::Taxable, AccountType::Rrsp);
        assert_ne!(AccountType::TraditionalIra, AccountType::RothIra);
        assert_ne!(AccountType::Plan401k, AccountType::Plan457b);
        assert_ne!(AccountType::Plan457b, AccountType::Ucrp);
        assert_ne!(AccountType::Cash, AccountType::Taxable);
        assert_ne!(AccountType::Cash, AccountType::CaNonRegistered);
    }
}
