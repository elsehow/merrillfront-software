//! Canadian assessments from already established evidence, in nominal CAD cents.

use crate::engine::{EngineError, figures};
use crate::numeraire::TableIndices;
use chrono::{Datelike, Days, NaiveDate};
use domain::time::Date;
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use taxes::canada::{self, Income, Rates, Return};
use taxes::canadian_claims;

const BOUND: u128 = 1 << 50;

#[derive(Debug, thiserror::Error)]
pub enum EvidenceError {
    #[error("Canadian assessment tables are available for {0} only", figures::YEAR)]
    Year,
    #[error("assessment amounts exceed the supported whole-cent bound")]
    Amount,
    #[error("estate accounting period is reversed")]
    EstatePeriod,
    #[error("the domestic assessment requires income within the minimum tax exemption")]
    MinimumTax,
    #[error("the matured partner interest exceeds the RRSP value at death")]
    RrspInterest,
    #[error("qualifying RRSP amounts exceed total payouts")]
    RrspClaim,
    #[error("each RRSP must have a unique nonempty plan identifier")]
    RrspIdentity,
    #[error("the preceding and final loss claims exceed their unclaimed allowable loss pool")]
    CapitalLossClaim,
    #[error("the preceding return must be for the immediately preceding year")]
    PrecedingYear,
    #[error("foreign tax evidence requires one row per non-Canadian country code")]
    ForeignCountry,
    #[error("foreign qualifying income exceeds worldwide taxable income")]
    ForeignIncome,
    #[error(transparent)]
    Engine(#[from] EngineError),
}

fn rates(year: i32) -> Result<Rates, EvidenceError> {
    if year != figures::YEAR {
        return Err(EvidenceError::Year);
    }
    Ok(figures::canada_rates(TableIndices::BASE, Decimal::ONE)?)
}

fn check_amounts(amounts: &[u128]) -> Result<(), EvidenceError> {
    if amounts
        .iter()
        .try_fold(0u128, |total, amount| total.checked_add(*amount))
        .is_none_or(|total| total > BOUND)
    {
        return Err(EvidenceError::Amount);
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EstateRate {
    Graduated,
    Highest,
}

/// One recognized amount of the estate in its ordinary accounts.
#[derive(Debug, Clone, Copy, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum EstateReceipt {
    Interest { date: Date, cents: u64 },
    Disposition { date: Date, gain_cents: i64 },
}

/// The established classification and accounting period of a Canadian
/// resident estate requiring a return. Receipts belong to this estate alone.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EstateYear {
    pub first: Date,
    pub last: Date,
    pub rate: EstateRate,
    pub retained_ordinary_receipts: Vec<EstateReceipt>,
}

#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct AssessedEstate {
    pub filing_date: Date,
    pub interest_cents: u128,
    pub taxable_cents: u128,
    pub federal_before_credits_cents: u128,
}

/// Separate federal estate assessment under ITA § 104, § 117, § 122 and § 150.
pub fn assess_estate(year: &EstateYear) -> Result<AssessedEstate, EvidenceError> {
    if year.first > year.last {
        return Err(EvidenceError::EstatePeriod);
    }
    let rates = rates(year.last.year())?;
    let date = NaiveDate::from_ymd_opt(year.last.year(), year.last.month(), year.last.day())
        .expect("validated accounting date");
    let due = date
        .checked_add_days(Days::new(90))
        .expect("2026 period end");
    let filing_date =
        Date::from_ymd(due.year(), due.month(), due.day()).expect("validated due date");
    let includes = |date| year.first <= date && date <= year.last;
    let mut income = empty_income();
    for receipt in &year.retained_ordinary_receipts {
        let (subtotal, amount) = match *receipt {
            EstateReceipt::Interest { date, cents } if includes(date) => {
                (&mut income.interest, u128::from(cents))
            }
            EstateReceipt::Disposition { date, gain_cents } if includes(date) => {
                let subtotal = if gain_cents >= 0 {
                    &mut income.gains
                } else {
                    &mut income.losses
                };
                (subtotal, u128::from(gain_cents.unsigned_abs()))
            }
            _ => continue,
        };
        *subtotal = subtotal.checked_add(amount).ok_or(EvidenceError::Amount)?;
    }
    check_amounts(&[income.interest, income.gains, income.losses])?;
    let (taxable_cents, federal_before_credits_cents) = canadian_claims::estate_tax(
        &rates.federal,
        &income,
        matches!(year.rate, EstateRate::Graduated),
    );
    Ok(AssessedEstate {
        filing_date,
        interest_cents: income.interest,
        taxable_cents,
        federal_before_credits_cents,
    })
}

fn empty_income() -> Income {
    Income {
        parental_ei: 0,
        top_up: 0,
        employment: 0,
        pension: 0,
        arrangement: 0,
        cpp: 0,
        oas: 0,
        social_security: 0,
        rrsp: 0,
        rrif: 0,
        interest: 0,
        eligible: 0,
        other: 0,
        gains: 0,
        losses: 0,
    }
}

fn domestic_return(income: Income, aged: bool) -> Return {
    Return {
        income,
        aged,
        rrsp_deduction: 0,
        foreign: 0,
        foreign_tax: 0,
        carried: 0,
        net_capital_losses: 0,
        gifts: 0,
        donated: 0,
        death_year: false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DomesticRegularTax {
    pub net_income_cents: u128,
    pub taxable_cents: u128,
    pub federal_cents: u128,
    pub bc_cents: u128,
}

fn domestic_tax(
    rates: &Rates,
    filed: &Return,
    taxable: u128,
    cpp_credit_base: u128,
) -> DomesticRegularTax {
    DomesticRegularTax {
        net_income_cents: canada::net(rates, filed),
        taxable_cents: taxable,
        federal_cents: canadian_claims::domestic_regular(
            rates,
            filed,
            &rates.federal,
            taxable,
            cpp_credit_base,
        ),
        bc_cents: canadian_claims::domestic_regular(
            rates,
            filed,
            &rates.province,
            taxable,
            cpp_credit_base,
        ),
    }
}

/// Full-year BC resident whose only income is domestic self-employment,
/// covered by CPP for the full contribution period. Earnings are net of
/// business expenses, before the CPP deduction. No other claims apply.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SelfEmployedYear {
    pub year: i32,
    pub net_contributory_earnings_cents: u128,
    pub aged: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AssessedSelfEmployed {
    pub cpp_contribution_cents: u128,
    pub cpp_deduction_cents: u128,
    pub cpp_credit_base_cents: u128,
    pub tax: DomesticRegularTax,
}

/// CPP s. 10 contributions, with the ITA § 60(e) deduction and § 118.7(c) credit base.
pub fn assess_self_employed(
    year: &SelfEmployedYear,
) -> Result<AssessedSelfEmployed, EvidenceError> {
    let rates = rates(year.year)?;
    let earnings = year.net_contributory_earnings_cents;
    check_amounts(&[earnings])?;
    if earnings > rates.minimum_exemption {
        return Err(EvidenceError::MinimumTax);
    }
    let (original, additional) = canadian_claims::self_employed_cpp(&rates.payroll, earnings);
    let (contribution, deduction, credit) =
        canadian_claims::self_employed_cpp_split(original, additional);
    let after_deduction = earnings.saturating_sub(deduction);
    // The existing ordinary income field feeds the schedule and net-income
    // credits. The business earnings earn no employee credit or EI coverage.
    let filed = domestic_return(
        Income {
            interest: after_deduction,
            ..empty_income()
        },
        year.aged,
    );
    Ok(AssessedSelfEmployed {
        cpp_contribution_cents: contribution,
        cpp_deduction_cents: deduction,
        cpp_credit_base_cents: credit,
        tax: domestic_tax(&rates, &filed, after_deduction, credit),
    })
}

/// Net qualifying foreign investment interest and creditable non-business
/// income tax after all applicable deductions and source-country relief.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CountryTax {
    pub country: String,
    pub net_qualifying_income_cents: u128,
    pub creditable_paid_cents: u128,
}

/// Full-year BC resident with interest as their only income, after any
/// source-related deductions. The foreign rows are included in worldwide
/// interest. No minimum tax carryover, gifts or other claims apply.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForeignInterestYear {
    pub year: i32,
    pub aged: bool,
    pub worldwide_interest_cents: u128,
    pub foreign: Vec<CountryTax>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CountryCredit {
    pub country: String,
    pub federal_cents: u128,
    pub bc_cents: u128,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AssessedForeignInterest {
    pub country_credits: Vec<CountryCredit>,
    pub before_credits: DomesticRegularTax,
    pub tax: DomesticRegularTax,
}

/// Per-country non-business foreign tax credits under ITA § 126(1) and BC ITA § 4.71.
pub fn assess_foreign_interest(
    year: &ForeignInterestYear,
) -> Result<AssessedForeignInterest, EvidenceError> {
    let rates = rates(year.year)?;
    let interest = year.worldwide_interest_cents;
    check_amounts(&[interest])?;
    if interest > rates.minimum_exemption {
        return Err(EvidenceError::MinimumTax);
    }
    let filed = domestic_return(
        Income {
            interest,
            ..empty_income()
        },
        year.aged,
    );
    let federal = canada::otherwise(&rates, &filed, &rates.federal);
    let provincial = canada::otherwise(&rates, &filed, &rates.province);
    let before_credits = domestic_tax(&rates, &filed, interest, 0);
    let mut tax = before_credits;
    let mut remaining = interest;
    let mut names = BTreeSet::new();
    let mut country_credits = Vec::with_capacity(year.foreign.len());
    for row in &year.foreign {
        if row.country.len() != 2
            || !row.country.bytes().all(|c| c.is_ascii_uppercase())
            || row.country == "CA"
            || !names.insert(row.country.as_str())
        {
            return Err(EvidenceError::ForeignCountry);
        }
        check_amounts(&[row.net_qualifying_income_cents, row.creditable_paid_cents])?;
        remaining = remaining
            .checked_sub(row.net_qualifying_income_cents)
            .ok_or(EvidenceError::ForeignIncome)?;
        let (federal_cents, bc_cents) = canadian_claims::country_credit(
            federal,
            provincial,
            interest,
            row.net_qualifying_income_cents,
            row.creditable_paid_cents,
        );
        tax.federal_cents = tax.federal_cents.saturating_sub(federal_cents);
        tax.bc_cents = tax.bc_cents.saturating_sub(bc_cents);
        country_credits.push(CountryCredit {
            country: row.country.clone(),
            federal_cents,
            bc_cents,
        });
    }
    Ok(AssessedForeignInterest {
        country_credits,
        before_credits,
        tax,
    })
}

/// Evidence for one qualifying RRSP of the deceased. A missing partner
/// interest describes an unmatured plan or a matured plan with no qualifying
/// partner interest. Zero payouts and a zero request claim no deduction.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RrspDeathClaim {
    pub plan_id: String,
    pub value_at_death_cents: u128,
    pub matured_partner_interest_cents: Option<u128>,
    pub qualifying_cents: u128,
    pub remaining_cents: u128,
    pub paid_cents: u128,
    pub requested_cents: u128,
}

/// The allowable loss pool and election, with the established preceding
/// return's taxable income and taxable capital gains before these claims.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeathLossClaims {
    pub available_cents: u128,
    pub preceding_year: i32,
    pub preceding_taxable_before_claim_cents: u128,
    pub preceding_net_taxable_capital_gain_cents: u128,
    pub preceding_claim_cents: u128,
    pub final_claim_cents: u128,
    pub lifetime_capital_gains_deductions_cents: u128,
}

/// Final return of a BC resident with domestic interest, ordinary securities
/// gains and losses and deemed RRSP benefits. The supplied claims meet the
/// statutory eligibility and all capital inclusion rates are one-half.
/// The ordinary income and gains exclude everything listed as an RRSP claim.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeathYear {
    pub death: Date,
    pub aged: bool,
    pub interest_cents: u128,
    pub gains_cents: u128,
    pub losses_cents: u128,
    pub rrsp: Vec<RrspDeathClaim>,
    pub loss_claims: Option<DeathLossClaims>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct LossDeduction {
    pub capital_cents: u128,
    pub other_cents: u128,
}

impl LossDeduction {
    fn taxable(&self, before: u128) -> u128 {
        before
            .saturating_sub(self.capital_cents)
            .saturating_sub(self.other_cents)
    }
}

impl From<(u128, u128)> for LossDeduction {
    fn from((capital_cents, other_cents): (u128, u128)) -> Self {
        Self {
            capital_cents,
            other_cents,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PrecedingTaxable {
    pub year: i32,
    pub deduction: LossDeduction,
    pub taxable_cents: u128,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AssessedDeath {
    pub rrsp_included_cents: u128,
    pub rrsp_deduction_cents: u128,
    pub capital_before_loss_cents: u128,
    pub final_loss_deduction: LossDeduction,
    pub final_tax: DomesticRegularTax,
    pub preceding_taxable: Option<PrecedingTaxable>,
}

/// Final regular tax with the ITA § 146(8.8)–(8.9) RRSP and § 111(2) loss claims.
pub fn assess_death_year(year: &DeathYear) -> Result<AssessedDeath, EvidenceError> {
    let rates = rates(year.death.year())?;
    let mut income = Income {
        interest: year.interest_cents,
        gains: year.gains_cents,
        losses: year.losses_cents,
        ..empty_income()
    };
    let mut rrsp_deduction = 0u128;
    let mut plans = BTreeSet::new();
    for claim in &year.rrsp {
        if claim.plan_id.trim().is_empty() || !plans.insert(claim.plan_id.as_str()) {
            return Err(EvidenceError::RrspIdentity);
        }
        let interest = claim.matured_partner_interest_cents.unwrap_or(0);
        check_amounts(&[
            claim.value_at_death_cents,
            interest,
            claim.qualifying_cents,
            claim.remaining_cents,
            claim.paid_cents,
            claim.requested_cents,
        ])?;
        if interest > claim.value_at_death_cents {
            return Err(EvidenceError::RrspInterest);
        }
        if claim.qualifying_cents > claim.paid_cents {
            return Err(EvidenceError::RrspClaim);
        }
        let (included, deduction) = canadian_claims::rrsp_death(
            claim.value_at_death_cents,
            interest,
            claim.qualifying_cents,
            claim.remaining_cents,
            claim.paid_cents,
            claim.requested_cents,
        );
        income.rrsp = income
            .rrsp
            .checked_add(included)
            .ok_or(EvidenceError::Amount)?;
        rrsp_deduction = rrsp_deduction
            .checked_add(deduction)
            .ok_or(EvidenceError::Amount)?;
    }
    check_amounts(&[
        income.interest,
        income.gains,
        income.losses,
        income.rrsp,
        rrsp_deduction,
    ])?;
    if income.interest + income.rrsp + income.gains > rates.minimum_exemption {
        return Err(EvidenceError::MinimumTax);
    }
    let (preceding_taxable, final_loss_deduction) = match &year.loss_claims {
        None => (None, LossDeduction::default()),
        Some(claims) => death_loss_claims(year.death.year(), &income, claims)?,
    };
    let filed = domestic_return(income, year.aged);
    let taxable = final_loss_deduction.taxable(canada::taxable(&rates, &filed));
    let final_tax = domestic_tax(&rates, &filed, taxable, 0);
    Ok(AssessedDeath {
        rrsp_included_cents: income.rrsp,
        rrsp_deduction_cents: rrsp_deduction,
        capital_before_loss_cents: canada::capital(&income),
        final_loss_deduction,
        final_tax,
        preceding_taxable,
    })
}

fn death_loss_claims(
    year: i32,
    final_income: &Income,
    claims: &DeathLossClaims,
) -> Result<(Option<PrecedingTaxable>, LossDeduction), EvidenceError> {
    if claims.preceding_year != year - 1 {
        return Err(EvidenceError::PrecedingYear);
    }
    check_amounts(&[
        claims.available_cents,
        claims.preceding_taxable_before_claim_cents,
        claims.preceding_net_taxable_capital_gain_cents,
        claims.preceding_claim_cents,
        claims.final_claim_cents,
        claims.lifetime_capital_gains_deductions_cents,
    ])?;
    if claims.preceding_claim_cents + claims.final_claim_cents > claims.available_cents {
        return Err(EvidenceError::CapitalLossClaim);
    }
    let (preceding, final_deduction) = canadian_claims::death_loss_deductions(
        claims.preceding_claim_cents,
        claims.final_claim_cents,
        claims.preceding_net_taxable_capital_gain_cents,
        canada::capital(final_income),
        claims.lifetime_capital_gains_deductions_cents,
    );
    let deduction = LossDeduction::from(preceding);
    let preceding = PrecedingTaxable {
        year: claims.preceding_year,
        taxable_cents: deduction.taxable(claims.preceding_taxable_before_claim_cents),
        deduction,
    };
    Ok((Some(preceding), final_deduction.into()))
}
