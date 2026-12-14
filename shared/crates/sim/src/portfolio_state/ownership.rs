//! A death's passing of the dead person's currency cash, with its cost: a
//! currency book holds each account for one owner.
use super::PortfolioState;
use domain::{
    AccountType,
    id::{AccountId, MemberId},
    tax_attribution::TaxAttribution,
};
use portfolio::Account;
use std::collections::{BTreeMap, BTreeSet};
use tax::treatment::Passing;

impl PortfolioState {
    /// The currency books' side of `from`'s accounts passing to `to` at
    /// `from`'s death, under Canada's rule `canada`: each of `from`'s USD
    /// cash accounts carries its cost to `to` (ITA 70(6)), deemed disposed of
    /// at its value first if Canada deems a sale (70(5)); each CAD one takes
    /// its value as its US cost (IRC §1014). `structure`: the accounts as
    /// they were before the death retitles them. Nothing changes if refused.
    pub(crate) fn pass_currency_cash(
        &mut self,
        from: MemberId,
        to: MemberId,
        structure: &BTreeMap<AccountId, Account>,
        canada: Passing,
    ) -> Result<(), &'static str> {
        let valuation = self.accounting_valuation();
        let affected: Vec<_> = structure
            .iter()
            .filter_map(|(id, account)| {
                (account.tax_attribution == TaxAttribution::SoleOwner(from)).then_some(*id)
            })
            .collect();
        let mut usd = self.usd_cash_book.clone();
        let mut cad = self.cad_cash_book.clone();
        if let Some(currency) = &mut usd {
            for (id, held) in currency.accounts() {
                let account = structure
                    .get(&id)
                    .ok_or("currency inheritance account structure is missing")?;
                if account.id != id
                    || account.tax_attribution != TaxAttribution::SoleOwner(held.owner)
                    || account.account_type != AccountType::Cash
                    || account.currency != domain::currency::CurrencyFacet::Usd
                {
                    return Err("currency inheritance ownership differs from custody");
                }
            }
            if currency.accounts().any(|(_, held)| held.owner == from) {
                if canada == Passing::DeemSale {
                    currency.deem_owner_disposed(from, valuation.cad_to_usd())?;
                }
                let carried: BTreeSet<_> =
                    currency.carry_owner_cost(from, to)?.into_iter().collect();
                let expected: BTreeSet<_> = affected
                    .iter()
                    .copied()
                    .filter(|id| {
                        structure[id].account_type == AccountType::Cash
                            && structure[id].currency == domain::currency::CurrencyFacet::Usd
                    })
                    .collect();
                if carried != expected {
                    return Err("currency inheritance omits source cash accounts");
                }
            }
        }
        // Same shared eligible-inheritance convention as securities. CAD is
        // Canada's functional currency; its US historical currency cost resets
        // to nominal date-of-death FMV, including a downward adjustment. The
        // surviving spouse's own accounts retain their existing USD costs.
        if let Some(currency) = &mut cad {
            for (id, held) in currency.book().accounts() {
                let account = structure
                    .get(&id)
                    .ok_or("CAD inheritance account structure is missing")?;
                if account.id != id
                    || account.tax_attribution != TaxAttribution::SoleOwner(held.owner)
                    || account.account_type != AccountType::Cash
                    || account.currency != domain::currency::CurrencyFacet::Cad
                {
                    return Err("CAD inheritance ownership differs from custody");
                }
            }
            if currency
                .book()
                .accounts()
                .any(|(_, held)| held.owner == from)
            {
                let inherited: BTreeSet<_> = currency
                    .inherit_owner_at_fmv(from, to, valuation)?
                    .into_iter()
                    .collect();
                let expected: BTreeSet<_> = affected
                    .iter()
                    .copied()
                    .filter(|id| {
                        structure[id].account_type == AccountType::Cash
                            && structure[id].currency == domain::currency::CurrencyFacet::Cad
                    })
                    .collect();
                if inherited != expected {
                    return Err("CAD inheritance omits source cash accounts");
                }
            }
        }
        self.usd_cash_book = usd;
        self.cad_cash_book = cad;
        Ok(())
    }
}
