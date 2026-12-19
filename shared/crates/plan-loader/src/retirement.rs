//! Retirement facts, distinct from a withdrawal strategy.
//!
//! A filed Canadian election is not a claim that every US Roth distribution
//! is qualified. Likewise, separation establishes a fact about employment,
//! not a universal exemption from early-distribution taxes. Keep these inputs
//! explicit rather than inferring either property from an account's label.
use chrono::NaiveDate;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::schema::{AccountTypeYaml, Plan};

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

#[cfg(test)]
mod tests {
    use super::*;

    fn plan(account_type: &str, facts: &str) -> Plan {
        serde_yaml::from_str(&format!(
            "members: []\nexpenses: {{essential: [], flexible: []}}\naccounts:\n  - name: retirement\n    owner: example_primary\n    type: {account_type}\n    balance: 100\n    retirement_facts:\n      confirmed_on: 2026-09-08\n      provenance: household_attestation\n{facts}"
        )).unwrap()
    }

    #[test]
    fn unresolved_classification_must_name_a_retirement_account() {
        let mut p = plan(
            "457b",
            "      employment_ended: true\n      account_type_confirmed: false\n",
        );
        p.evaluation_date = NaiveDate::from_ymd_opt(2026, 10, 1);
        p.members =
            serde_yaml::from_str("- {name: example_primary, birth_year: 1980, sex: male}").unwrap();
        validate(&p).unwrap();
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
