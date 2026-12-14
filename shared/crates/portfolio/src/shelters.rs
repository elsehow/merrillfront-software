//! Which accounts each country shelters, in our reading, not the law's text:
//! the one table both `tax::treatment` and [`crate::HoldingsProjection`] read.
//! A country that shelters an account taxes nothing in it as it happens, and
//! one that pools identical properties pools them in every account it does
//! not shelter (`Law/Canada/IdenticalProperties.lean`, `pools`), which the
//! projection reads it for. It lives here, below `tax`, because the
//! projection folds the log in this crate, and `tax` depends on it. The
//! reasons for each entry are on `tax::treatment::US` and
//! `tax::treatment::CANADA`.

use domain::account_type::AccountType;

/// The US shelters an IRA and a Roth IRA, the other US retirement plans (a
/// 401(k), a 457(b), the UC plan), a 529 plan, an HSA, a life-insurance cash
/// value, and an RRSP under the treaty; not a TFSA, nor a taxable or cash
/// account.
pub fn us(account: AccountType) -> bool {
    match account {
        AccountType::Taxable
        | AccountType::CaNonRegistered
        | AccountType::Cash
        | AccountType::Tfsa => false,
        AccountType::TraditionalIra
        | AccountType::RothIra
        | AccountType::Plan401k
        | AccountType::Plan457b
        | AccountType::Ucrp
        | AccountType::Hsa
        | AccountType::Plan529 { .. }
        | AccountType::Rrsp
        | AccountType::InsuranceCashValue => true,
    }
}

/// Canada shelters an RRSP, a TFSA, a US IRA and Roth IRA and the other US
/// retirement plans, and a life-insurance cash value; not a 529 plan, an
/// HSA, nor a taxable or cash account.
pub fn canada(account: AccountType) -> bool {
    match account {
        AccountType::Taxable
        | AccountType::CaNonRegistered
        | AccountType::Cash
        | AccountType::Hsa
        | AccountType::Plan529 { .. } => false,
        AccountType::Rrsp
        | AccountType::Tfsa
        | AccountType::TraditionalIra
        | AccountType::RothIra
        | AccountType::Plan401k
        | AccountType::Plan457b
        | AccountType::Ucrp
        | AccountType::InsuranceCashValue => true,
    }
}
