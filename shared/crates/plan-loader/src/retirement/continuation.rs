//! Bind saved account facts to the compiler's account identities once, for
//! preview preparation and native continuation. This does not grant access to
//! an unresolved account or turn nominal credited growth into a bond return.
use super::{ContinuationAccess, RetirementFactsError, continuation_access, validate};
use crate::schema::Plan;
use domain::{
    AccountType,
    id::{AccountId, MemberId},
    tax_attribution::TaxAttribution,
};
use events::EventLog;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct AccountContinuation {
    pub name: String,
    pub account_type: AccountType,
    pub owner: String,
    /// None for unrestricted accounts. A reserved account always has an
    /// explicit continuation result, including an unresolved date.
    pub access: Option<ContinuationAccess>,
    /// Nominal annual contract; the evaluator must supply observed inflation.
    pub annual_nominal_credit: Option<f64>,
}

/// Stable named inputs; compiled account IDs are deliberately absent because
/// independently compiled plans mint different IDs for the same saved account.
pub fn continuation_accounts(
    plan: &Plan,
) -> Result<Vec<AccountContinuation>, RetirementFactsError> {
    validate(plan)?;
    let mut names = BTreeSet::new();
    plan.accounts
        .iter()
        .flatten()
        .map(|spec| {
            let fail = |message| RetirementFactsError {
                account: spec.name.clone(),
                message,
            };
            if !names.insert(&spec.name) {
                return Err(fail("duplicate continuation account name"));
            }
            // Native continuation binds each account to one owner, as the
            // pooled cost book does: an account held by several is refused.
            let owner = spec
                .sole_owner()
                .ok_or_else(|| fail("continuation requires an account held by one owner"))?;
            if !plan.members.iter().any(|m| m.name == owner) {
                return Err(fail("unknown continuation account owner"));
            }
            let kind = AccountType::from(spec.account_type);
            let annual_nominal_credit = if kind == AccountType::Ucrp {
                Some(
                    spec.retirement_facts
                        .as_ref()
                        .and_then(|f| f.ucrp.as_ref())
                        .ok_or_else(|| {
                            fail("conditional UCRP requires saved nominal credited-interest terms")
                        })?
                        .annual_nominal_interest,
                )
            } else {
                spec.retirement_facts
                    .as_ref()
                    .and_then(|f| f.annual_nominal_credit)
            };
            Ok(AccountContinuation {
                name: spec.name.clone(),
                owner: owner.to_string(),
                access: (!kind.is_unrestricted_funding()).then(|| continuation_access(plan, spec)),
                account_type: kind,
                annual_nominal_credit,
            })
        })
        .collect()
}

/// Compatibility/display projection of the single stable account contract.
pub fn named_access(accounts: &[AccountContinuation]) -> BTreeMap<String, ContinuationAccess> {
    accounts
        .iter()
        .filter_map(|a| a.access.clone().map(|v| (a.name.clone(), v)))
        .collect()
}

/// Runtime bindings stay local to the compiled log; serialize named contracts
/// instead of treating these minted IDs as portable input identities.
#[derive(Debug)]
pub struct BoundContinuation {
    pub id: AccountId,
    pub contract: AccountContinuation,
}

pub fn bind_continuation(
    plan: &Plan,
    log: &EventLog,
    members: &HashMap<String, MemberId>,
) -> Result<Vec<BoundContinuation>, RetirementFactsError> {
    let contracts = continuation_accounts(plan)?;
    let mut openings: Vec<_> = log
        .iter()
        .filter(|e| e.variant == "AccountEvent::Opened")
        .map(|e| match portfolio::codec::account::decode(e) {
            Ok(portfolio::AccountEvent::Opened {
                id,
                account_type,
                tax_attribution,
                currency,
                ..
            }) => Ok((id, account_type, tax_attribution, currency)),
            _ => Err(RetirementFactsError {
                account: "household".into(),
                message: "invalid compiled account opening",
            }),
        })
        .collect::<Result<_, _>>()?;
    // A sourced broker's cash is separate currency custody, not another
    // authored investment/retirement contract. Validate that derivation before
    // excluding it from the compiler's positional named-account binding.
    let cash_sources =
        portfolio::broker_cash::openings(log).map_err(|message| RetirementFactsError {
            account: "household".into(),
            message,
        })?;
    let mut opening_ids = BTreeSet::new();
    if openings.iter().any(|(id, ..)| !opening_ids.insert(*id)) {
        return Err(RetirementFactsError {
            account: "household".into(),
            message: "duplicate compiled continuation account identity",
        });
    }
    for source in &cash_sources {
        let investment = openings
            .iter()
            .find(|(id, ..)| *id == source.investment_account);
        let cash = openings.iter().find(|(id, ..)| *id == source.cash_account);
        if !investment.is_some_and(|(_, kind, owner, currency)| {
            matches!(kind, AccountType::Taxable | AccountType::CaNonRegistered)
                && *owner == TaxAttribution::SoleOwner(source.owner)
                && *currency == domain::currency::CurrencyFacet::Usd
        }) || !cash.is_some_and(|(_, kind, owner, currency)| {
            *kind == AccountType::Cash
                && *owner == TaxAttribution::SoleOwner(source.owner)
                && *currency == domain::currency::CurrencyFacet::Usd
        }) {
            return Err(RetirementFactsError {
                account: "household".into(),
                message: "derived broker cash differs from its source account or owner",
            });
        }
        if let Some(cad) = &source.cad {
            if !openings.iter().any(|(id, kind, owner, currency)| {
                *id == cad.account
                    && *kind == AccountType::Cash
                    && *owner == TaxAttribution::SoleOwner(source.owner)
                    && *currency == domain::currency::CurrencyFacet::Cad
            }) {
                return Err(RetirementFactsError {
                    account: "household".into(),
                    message: "derived CAD broker cash differs from its source owner or currency",
                });
            }
        }
    }
    let derived_cash: BTreeSet<_> = cash_sources
        .iter()
        .flat_map(|s| std::iter::once(s.cash_account).chain(s.cad.iter().map(|c| c.account)))
        .collect();
    openings.retain(|(id, ..)| !derived_cash.contains(id));
    // Preserve the loader's legacy scalar-wealth taxable account. It carries
    // no retirement rule or nominal contract; all named plans bind below.
    if plan.accounts.is_none() && plan.initial_wealth > 0.0 && openings.len() == 1 {
        let primary = plan.members.first().and_then(|m| members.get(&m.name));
        if openings[0].1 == AccountType::Taxable
            && primary.is_some_and(|id| openings[0].2 == TaxAttribution::SoleOwner(*id))
        {
            return Ok(Vec::new());
        }
    }
    if contracts.len() != openings.len() {
        return Err(RetirementFactsError {
            account: "household".into(),
            message: "conditional account bindings differ from compiled plan",
        });
    }
    let mut ids = BTreeSet::new();
    contracts
        .into_iter()
        .zip(openings)
        .map(|(contract, (id, kind, owner, _))| {
            let fail = |message| RetirementFactsError {
                account: contract.name.clone(),
                message,
            };
            let member = *members
                .get(&contract.owner)
                .ok_or_else(|| fail("unknown compiled continuation owner"))?;
            if kind != contract.account_type || owner != TaxAttribution::SoleOwner(member) {
                return Err(fail(
                    "conditional account binding does not match saved account type/owner",
                ));
            }
            if !ids.insert(id) {
                return Err(fail("duplicate compiled continuation account identity"));
            }
            Ok(BoundContinuation { id, contract })
        })
        .collect()
}

pub fn access_dates(accounts: &[BoundContinuation]) -> BTreeMap<AccountId, domain::time::Date> {
    accounts
        .iter()
        .filter_map(|a| {
            a.contract
                .access
                .as_ref()?
                .available_from
                .map(|d| (a.id, d))
        })
        .collect()
}

pub fn nominal_credits(accounts: &[BoundContinuation]) -> BTreeMap<AccountId, f64> {
    accounts
        .iter()
        .filter_map(|a| a.contract.annual_nominal_credit.map(|r| (a.id, r)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture() -> Plan {
        serde_yaml::from_str(r#"
evaluation_date: 2026-10-01
members:
  - { name: example_primary, birth_year: 1980, sex: male }
expenses: { essential: [], flexible: [] }
accounts:
  - { name: cash, owner: example_primary, type: taxable, balance: 2000 }
  - name: roth
    owner: example_primary
    type: roth_ira
    balance: 1000
    retirement_facts: { confirmed_on: 2026-09-08, provenance: household_attestation, canadian_roth_election_filed: true }
  - name: refund
    owner: example_primary
    type: ucrp
    balance: 3000
    retirement_facts:
      confirmed_on: 2026-09-08
      provenance: household_attestation
      employment_ended: true
      ucrp: { pension_vested: false, benefit: refund_of_accumulations, annual_nominal_interest: 0.06, withdrawal_policy: when_needed, withdrawal_tax: ordinary_income }
"#).unwrap()
    }
    #[test]
    fn attested_credit_does_not_resolve_account_access() {
        let mut plan = fixture();
        let spec = &mut plan.accounts.as_mut().unwrap()[1];
        spec.name = "unresolved retirement".into();
        spec.account_type = crate::schema::AccountTypeYaml::Plan457b;
        let facts = spec.retirement_facts.as_mut().unwrap();
        facts.canadian_roth_election_filed = None;
        facts.account_type_confirmed = Some(false);
        facts.employment_ended = Some(true);
        facts.annual_nominal_credit = Some(0.06);
        let compiled = crate::compile::compile(plan.clone()).unwrap();
        let bound = bind_continuation(&plan, &compiled.log, &compiled.members).unwrap();
        assert_eq!(nominal_credits(&bound).get(&bound[1].id), Some(&0.06));
        assert!(!access_dates(&bound).contains_key(&bound[1].id));
        assert!(
            bound[1]
                .contract
                .access
                .as_ref()
                .unwrap()
                .assumption
                .contains("unresolved")
        );
        let facts = plan.accounts.as_ref().unwrap()[1]
            .retirement_facts
            .as_ref()
            .unwrap();
        let saved = serde_yaml::to_string(facts).unwrap();
        let reloaded: crate::retirement::RetirementFacts = serde_yaml::from_str(&saved).unwrap();
        assert_eq!(&reloaded, facts);
        for rate in [f64::NAN, f64::INFINITY, -1.0, -2.0] {
            plan.accounts.as_mut().unwrap()[1]
                .retirement_facts
                .as_mut()
                .unwrap()
                .annual_nominal_credit = Some(rate);
            assert!(continuation_accounts(&plan).is_err());
        }
        plan = fixture();
        plan.accounts.as_mut().unwrap()[2]
            .retirement_facts
            .as_mut()
            .unwrap()
            .annual_nominal_credit = Some(0.06);
        assert!(continuation_accounts(&plan).is_err());
    }

    #[test]
    fn native_and_prepared_inputs_use_same_bound_dates_and_growth() {
        let plan = fixture();
        let compiled = crate::compile::compile(plan.clone()).unwrap();
        let accounts = bind_continuation(&plan, &compiled.log, &compiled.members).unwrap();
        assert_eq!(accounts.len(), 3);
        assert!(accounts[0].contract.access.is_none());
        let age60 = domain::time::Date::from_ymd(2040, 1, 1).unwrap();
        assert_eq!(
            access_dates(&accounts),
            BTreeMap::from([(accounts[1].id, age60)])
        );
        assert_eq!(
            nominal_credits(&accounts),
            BTreeMap::from([(accounts[2].id, 0.06)])
        );
        assert_eq!(
            accounts[2].contract.access.as_ref().unwrap().available_from,
            None
        );
        let named = continuation_accounts(&plan).unwrap();
        assert_eq!(
            named,
            accounts
                .iter()
                .map(|a| a.contract.clone())
                .collect::<Vec<_>>()
        );
        let serialized = serde_json::to_vec(&named).unwrap();
        assert_eq!(
            named,
            serde_json::from_slice::<Vec<AccountContinuation>>(&serialized).unwrap()
        );
        let other = crate::compile::compile(plan.clone()).unwrap();
        let independently_bound = bind_continuation(&plan, &other.log, &other.members).unwrap();
        assert_ne!(accounts[0].id, independently_bound[0].id);
        assert_eq!(
            named,
            independently_bound
                .into_iter()
                .map(|a| a.contract)
                .collect::<Vec<_>>()
        );
    }
    #[test]
    fn changed_type_owner_or_missing_contract_cannot_rebind_the_ledger() {
        let plan = fixture();
        let compiled = crate::compile::compile(plan.clone()).unwrap();
        let mut changed = plan.clone();
        changed.accounts.as_mut().unwrap()[0].account_type =
            crate::schema::AccountTypeYaml::RothIra;
        assert!(bind_continuation(&changed, &compiled.log, &compiled.members).is_err());
        changed = plan.clone();
        changed.accounts.as_mut().unwrap()[0].owner = Some("unknown".into());
        assert!(bind_continuation(&changed, &compiled.log, &compiled.members).is_err());
        changed = plan.clone();
        changed.accounts.as_mut().unwrap()[2]
            .retirement_facts
            .as_mut()
            .unwrap()
            .ucrp = None;
        assert!(bind_continuation(&changed, &compiled.log, &compiled.members).is_err());
        changed = plan;
        changed.accounts = None;
        assert!(bind_continuation(&changed, &compiled.log, &compiled.members).is_err());
    }
}
