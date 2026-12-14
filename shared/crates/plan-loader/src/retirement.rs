//! Retirement facts, distinct from a withdrawal strategy (tk vererr).
//!
//! A filed Canadian election is not a claim that every US Roth distribution
//! is qualified. Likewise, separation establishes a fact about employment,
//! not a universal exemption from early-distribution taxes. Keep these inputs
//! explicit rather than inferring either property from an account's label.
use chrono::NaiveDate;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::schema::{AccountTypeYaml, Plan};

mod continuation;
pub use continuation::{
    AccountContinuation, BoundContinuation, access_dates, bind_continuation, continuation_accounts,
    named_access, nominal_credits,
};

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct RetirementFacts {
    /// Date of the household's confirmation, NOT the election/termination date.
    pub confirmed_on: NaiveDate,
    pub provenance: Provenance,
    /// Explicitly unresolved saved classification suppresses continuation
    /// withdrawals. Absence preserves the saved-type assumption; it is not a
    /// claim that a statement verified the type. Never infer this from a name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub account_type_confirmed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub employment_ended: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub canadian_roth_election_filed: Option<bool>,
    /// Attested annual effective nominal growth contract, independent of the
    /// account's withdrawal eligibility. Replaces all sampled market returns.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub annual_nominal_credit: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ucrp: Option<UcrpRefund>,
}

#[derive(Debug, Clone, Copy, Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum Provenance {
    HouseholdAttestation,
}

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct UcrpRefund {
    pub pension_vested: bool,
    pub benefit: UcrpBenefit,
    /// Nominal credited interest. Never add this to a sampled bond return or
    /// use it as a real return: real growth is (1 + nominal)/(1 + inflation).
    pub annual_nominal_interest: f64,
    pub withdrawal_policy: WithdrawalPolicy,
    /// Describes ordinary income, separately from any early-distribution tax.
    pub withdrawal_tax: WithdrawalTax,
}

#[derive(Debug, Clone, Copy, Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum UcrpBenefit {
    RefundOfAccumulations,
}

#[derive(Debug, Clone, Copy, Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum WithdrawalPolicy {
    WhenNeeded,
}

#[derive(Debug, Clone, Copy, Deserialize, Serialize, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum WithdrawalTax {
    OrdinaryIncome,
}

#[derive(Debug, Error)]
#[error("{account}: {message}")]
pub struct RetirementFactsError {
    account: String,
    message: &'static str,
}

pub fn validate(plan: &Plan) -> Result<(), RetirementFactsError> {
    for account in plan.accounts.iter().flatten() {
        let Some(facts) = &account.retirement_facts else {
            continue;
        };
        let fail = |message| RetirementFactsError {
            account: account.name.clone(),
            message,
        };
        if facts.account_type_confirmed == Some(false)
            && domain::AccountType::from(account.account_type).is_unrestricted_funding()
        {
            return Err(fail(
                "unresolved classification cannot use an unrestricted funding type",
            ));
        }
        if facts.canadian_roth_election_filed.is_some()
            && account.account_type != AccountTypeYaml::RothIra
        {
            return Err(fail("a Canadian Roth election requires a Roth IRA"));
        }
        if facts.employment_ended.is_some()
            && !matches!(
                account.account_type,
                AccountTypeYaml::Plan457b | AccountTypeYaml::Plan401k | AccountTypeYaml::Ucrp
            )
        {
            return Err(fail(
                "employment separation requires an employer retirement plan",
            ));
        }
        if let Some(ucrp) = &facts.ucrp {
            if facts.annual_nominal_credit.is_some() {
                return Err(fail(
                    "specify credited growth once, not alongside UCRP refund terms",
                ));
            }
            if account.account_type != AccountTypeYaml::Ucrp {
                return Err(fail("UCRP refund terms require a UCRP account"));
            }
            if !ucrp.annual_nominal_interest.is_finite() || ucrp.annual_nominal_interest <= -1.0 {
                return Err(fail(
                    "nominal interest must be finite and greater than -100%",
                ));
            }
            if ucrp.pension_vested {
                return Err(fail(
                    "vested pension alternatives are not represented by refund-only terms",
                ));
            }
        }
        if let Some(rate) = facts.annual_nominal_credit {
            if !rate.is_finite() || rate <= -1.0 {
                return Err(fail("nominal credit must be finite and greater than -100%"));
            }
            if !matches!(
                account.account_type,
                AccountTypeYaml::Plan457b | AccountTypeYaml::Plan401k | AccountTypeYaml::RothIra
            ) {
                return Err(fail(
                    "credited retirement growth requires a retirement account",
                ));
            }
        }
    }
    Ok(())
}

/// Explicit continuation assumptions, not additional attested account facts.
/// Calendar-year ages match the loader's January-1 birth-date convention.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct ContinuationAccess {
    pub available_from: Option<domain::time::Date>,
    pub assumption: String,
}

pub fn continuation_access(
    plan: &Plan,
    account: &crate::schema::AccountSpec,
) -> ContinuationAccess {
    use domain::time::Date;
    if account
        .retirement_facts
        .as_ref()
        .and_then(|f| f.account_type_confirmed)
        == Some(false)
    {
        return ContinuationAccess {
            available_from: None,
            assumption: "Reserved: saved account classification is explicitly unresolved; employment separation alone grants no withdrawal rule.".into(),
        };
    }
    let age_60 = plan
        .members
        .iter()
        .find(|m| Some(m.name.as_str()) == account.sole_owner())
        .and_then(|m| Date::from_ymd(m.birth_year + 60, 1, 1).ok());
    let facts = account.retirement_facts.as_ref();
    let separated = facts.and_then(|f| f.employment_ended) == Some(true);
    let confirmed = facts.and_then(|f| {
        Date::from_ymd(
            chrono::Datelike::year(&f.confirmed_on),
            chrono::Datelike::month(&f.confirmed_on),
            chrono::Datelike::day(&f.confirmed_on),
        )
        .ok()
    });
    let (available_from, assumption) = match account.account_type {
        AccountTypeYaml::RothIra
            if facts.and_then(|f| f.canadian_roth_election_filed) == Some(true) =>
        {
            (
                age_60,
                "Reserved until modeled age 60; later Roth withdrawals assumed qualified, with the saved Canadian election.",
            )
        }
        AccountTypeYaml::Plan457b if separated => (
            confirmed,
            "Saved 457(b) type and employment ended; assumes ordinary withdrawals are permitted and no rollover assets carry an early-distribution tax.",
        ),
        AccountTypeYaml::Plan401k if separated => (
            age_60.zip(confirmed).map(|(age, fact)| age.max(fact)),
            "Employment ended; reserved until modeled age 60, then ordinary-income withdrawals when needed.",
        ),
        // A UCRP refund's growth, refund eligibility and early-distribution tax
        // require a separate modeled contract. A plan name alone grants no access.
        _ => (None, "Reserved; no supported continuation withdrawal rule."),
    };
    ContinuationAccess {
        available_from,
        assumption: assumption.into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn plan(account_type: &str, facts: &str) -> Plan {
        serde_yaml::from_str(&format!(
            "members: []\nexpenses: {{essential: [], flexible: []}}\naccounts:\n  - name: retirement\n    owner: example_primary\n    type: {account_type}\n    balance: 100\n    retirement_facts:\n      confirmed_on: 2026-09-08\n      provenance: household_attestation\n{facts}"
        )).unwrap()
    }

    #[test]
    fn continuation_access_requires_saved_type_and_explicit_facts() {
        fn access(kind: &str, facts: &str) -> ContinuationAccess {
            let p = plan(kind, facts);
            let mut p = p;
            p.members =
                serde_yaml::from_str("- {name: example_primary, birth_year: 1980, sex: male}")
                    .unwrap();
            continuation_access(&p, &p.accounts.as_ref().unwrap()[0])
        }
        let age60 = domain::time::Date::from_ymd(2040, 1, 1).unwrap();
        assert_eq!(
            access("roth_ira", "      canadian_roth_election_filed: true\n").available_from,
            Some(age60)
        );
        assert_eq!(access("roth_ira", "").available_from, None);
        assert_eq!(
            access("457b", "      employment_ended: true\n").available_from,
            Some(domain::time::Date::from_ymd(2026, 9, 8).unwrap())
        );
        assert_eq!(
            access("401k", "      employment_ended: true\n").available_from,
            Some(age60)
        );
        assert_eq!(
            access("457b", "      employment_ended: false\n").available_from,
            None
        );
        assert_eq!(
            access("ucrp", "      employment_ended: true\n").available_from,
            None
        );
    }

    #[test]
    fn unresolved_classification_cannot_inherit_the_saved_types_withdrawal_rule() {
        let mut p = plan(
            "457b",
            "      employment_ended: true\n      account_type_confirmed: false\n",
        );
        p.evaluation_date = NaiveDate::from_ymd_opt(2026, 10, 1);
        p.members =
            serde_yaml::from_str("- {name: example_primary, birth_year: 1980, sex: male}").unwrap();
        validate(&p).unwrap();
        assert_eq!(
            continuation_access(&p, &p.accounts.as_ref().unwrap()[0]).available_from,
            None
        );
        let contracts = continuation_accounts(&p).unwrap();
        assert!(
            contracts[0]
                .access
                .as_ref()
                .unwrap()
                .assumption
                .contains("unresolved")
        );
        let compiled = crate::compile::compile(p.clone()).unwrap();
        let bound = bind_continuation(&p, &compiled.log, &compiled.members).unwrap();
        assert!(access_dates(&bound).is_empty());
        let a = &mut p.accounts.as_mut().unwrap()[0];
        a.retirement_facts.as_mut().unwrap().account_type_confirmed = Some(true);
        assert!(
            continuation_access(&p, &p.accounts.as_ref().unwrap()[0])
                .available_from
                .is_some()
        );
        let p = plan("taxable", "      account_type_confirmed: false\n");
        assert!(validate(&p).is_err());
    }

    #[test]
    fn election_does_not_assert_us_qualification_or_employer_separation() {
        let p = plan("roth_ira", "      canadian_roth_election_filed: true\n");
        validate(&p).unwrap();
        let facts = p.accounts.unwrap().remove(0).retirement_facts.unwrap();
        assert_eq!(facts.canadian_roth_election_filed, Some(true));
        assert_eq!(facts.employment_ended, None);
        assert!(validate(&plan("457b", "      canadian_roth_election_filed: true\n")).is_err());
        assert!(validate(&plan("roth_ira", "      employment_ended: true\n")).is_err());
    }

    #[test]
    fn refund_requires_correct_account_and_finite_nominal_rate() {
        let terms = "      employment_ended: true\n      ucrp:\n        pension_vested: false\n        benefit: refund_of_accumulations\n        annual_nominal_interest: 0.06\n        withdrawal_policy: when_needed\n        withdrawal_tax: ordinary_income\n";
        validate(&plan("ucrp", terms)).unwrap();
        assert!(validate(&plan("457b", terms)).is_err());
        for invalid in [".nan", ".inf", "-1"] {
            assert!(validate(&plan("ucrp", &terms.replace("0.06", invalid))).is_err());
        }
        assert!(
            validate(&plan(
                "ucrp",
                &terms.replace("vested: false", "vested: true")
            ))
            .is_err()
        );
    }

    #[test]
    fn misspelled_facts_and_implicit_real_interest_fail_to_parse() {
        let facts = "confirmed_on: 2026-09-08\nprovenance: household_attestation\ncanadian_roth_election_file: true";
        assert!(serde_yaml::from_str::<RetirementFacts>(facts).is_err());
        let terms = "pension_vested: false\nbenefit: refund_of_accumulations\nannual_real_interest: 0.06\nwithdrawal_policy: when_needed\nwithdrawal_tax: ordinary_income";
        assert!(serde_yaml::from_str::<UcrpRefund>(terms).is_err());
    }
}
