//! Evidence for the independent filing units of a household's annual trial.
//! Other returns still go through the ordinary annual assembler.

use super::{Sale, Sources, Trial, TrialError, TrialYear, assess_household, bracket_rate, member};
use crate::ca::annual_evidence as ca;
use crate::engine::{Household, Person, figures};
use crate::numeraire::TableIndices;
use crate::us::{annual_elections as election, classified_credit as credit};
use cashflow::TaxFacet;
use domain::time::Date;
use rust_decimal::{Decimal, prelude::ToPrimitive};
use serde::{Deserialize, Serialize};
use taxes::{schedule, us};

const BOUND: i128 = 1 << 50;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HouseholdEvidence {
    pub married: bool,
    /// Facts in the same order as the trial's people.
    pub members: Vec<MemberFacts>,
    /// The one US return in this assessment, either single, separate or joint.
    pub us: Option<UsTreatment>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MemberFacts {
    pub us_citizen: bool,
    pub resident_in_bc: bool,
    pub canada: Option<CanadaTreatment>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum CanadaTreatment {
    /// The filer establishes full-year CPP coverage on the business earnings.
    SelfEmployedCpp,
    ForeignInterest {
        foreign: Vec<ca::CountryTax>,
    },
    FinalReturn {
        death: Date,
        rrsp: Vec<ca::RrspDeathClaim>,
        loss_claims: Option<ca::DeathLossClaims>,
    },
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum UsTreatment {
    Elections {
        itemized: Option<election::Itemized>,
        foreign_earnings: Option<election::ForeignEarnings>,
    },
    RegularForeignCredit {
        elect_out: bool,
        groups: Vec<credit::CreditGroup>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CanadianAssessment {
    SelfEmployedCpp(ca::AssessedSelfEmployed),
    ForeignInterest(ca::AssessedForeignInterest),
    FinalReturn(ca::AssessedDeath),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum UsAssessment {
    Elections(election::AssessedElection),
    RegularForeignCredit(credit::RegularCreditLimit),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EvidenceReport {
    pub canada: Vec<Option<CanadianAssessment>>,
    pub us: Option<UsAssessment>,
}

fn evidence_error(error: impl ToString) -> TrialError {
    TrialError::Evidence(error.to_string())
}

fn applies(entries: &[(TaxFacet, Decimal)]) -> bool {
    entries.iter().any(|(_, amount)| !amount.is_zero())
}

/// Read recognized amounts once and keep signed gains through netting.
fn amounts<const N: usize>(
    entries: &[(TaxFacet, Decimal)],
    allowed: [TaxFacet; N],
) -> Result<[i128; N], TrialError> {
    let mut totals = [0; N];
    let mut volume = 0u128;
    for (facet, amount) in entries {
        if amount.is_zero() {
            continue;
        }
        let index = allowed.iter().position(|f| f == facet).ok_or_else(|| {
            evidence_error(format!(
                "{facet:?} is outside this treatment's income scope"
            ))
        })?;
        let cents = amount
            .checked_mul(Decimal::ONE_HUNDRED)
            .filter(|value| value.fract().is_zero())
            .and_then(|value| value.to_i128())
            .filter(|value| value.unsigned_abs() <= BOUND as u128)
            .ok_or(TrialError::Amount)?;
        volume += cents.unsigned_abs();
        if volume > BOUND as u128 {
            return Err(TrialError::Amount);
        }
        totals[index] += cents;
    }
    Ok(totals)
}

fn nonnegative(amount: i128) -> Result<u64, TrialError> {
    u64::try_from(amount).map_err(|_| evidence_error("ordinary income cannot be negative"))
}

fn canada_assessment(
    year: i32,
    born: Date,
    entries: &[(TaxFacet, Decimal)],
    claims: &CanadaTreatment,
) -> Result<CanadianAssessment, TrialError> {
    let aged = year - born.year() >= 65;
    let result = match claims {
        CanadaTreatment::SelfEmployedCpp => {
            let [earnings] = amounts(entries, [TaxFacet::SelfEmploymentNet])?;
            CanadianAssessment::SelfEmployedCpp(
                ca::assess_self_employed(&ca::SelfEmployedYear {
                    year,
                    net_contributory_earnings_cents: nonnegative(earnings)?.into(),
                    aged,
                })
                .map_err(evidence_error)?,
            )
        }
        CanadaTreatment::ForeignInterest { foreign } => {
            let [interest] = amounts(entries, [TaxFacet::OrdinaryInterest])?;
            CanadianAssessment::ForeignInterest(
                ca::assess_foreign_interest(&ca::ForeignInterestYear {
                    year,
                    aged,
                    worldwide_interest_cents: nonnegative(interest)?.into(),
                    foreign: foreign.clone(),
                })
                .map_err(evidence_error)?,
            )
        }
        CanadaTreatment::FinalReturn {
            death,
            rrsp,
            loss_claims,
        } => {
            let [interest, gains, deemed] = amounts(
                entries,
                [
                    TaxFacet::OrdinaryInterest,
                    TaxFacet::RealizedGainCA,
                    TaxFacet::DeemedDispositionGain,
                ],
            )?;
            let gains = gains + deemed;
            let age = year
                - born.year()
                - i32::from((death.month(), death.day()) < (born.month(), born.day()));
            let assessment = ca::assess_death_year(&ca::DeathYear {
                death: *death,
                aged: age >= 65,
                interest_cents: nonnegative(interest)?.into(),
                gains_cents: gains.max(0) as u128,
                losses_cents: (-gains).max(0) as u128,
                rrsp: rrsp.clone(),
                loss_claims: loss_claims.clone(),
            })
            .map_err(evidence_error)?;
            CanadianAssessment::FinalReturn(assessment)
        }
    };
    Ok(result)
}

fn apply_canada(
    result: &mut TrialYear,
    person: usize,
    assessment: &CanadianAssessment,
    rates: &taxes::canada::Rates,
    usd_per_cad: Decimal,
) {
    let report = &mut result.canada[person];
    let (before, tax, contributions) = match assessment {
        CanadianAssessment::SelfEmployedCpp(a) => (a.tax, a.tax, a.cpp_contribution_cents),
        CanadianAssessment::ForeignInterest(a) => (a.before_credits, a.tax, 0),
        CanadianAssessment::FinalReturn(a) => {
            report.taxable_gain = figures::dollars(
                a.capital_before_loss_cents - a.final_loss_deduction.capital_cents,
            );
            report.loss_applied =
                figures::dollars(a.final_tax.net_income_cents - a.final_tax.taxable_cents);
            report.losses = Decimal::ZERO;
            (a.final_tax, a.final_tax, 0)
        }
    };
    report.before_credits = figures::dollars(before.federal_cents + before.bc_cents);
    report.regular_tax = report.before_credits;
    report.federal_tax = figures::dollars(before.federal_cents);
    report.bc_tax = figures::dollars(before.bc_cents);
    report.minimum_tax = Decimal::ZERO;
    report.taxable_income = figures::dollars(tax.taxable_cents);
    report.marginal_rate = bracket_rate(&rates.federal.schedule, tax.taxable_cents)
        + bracket_rate(&rates.province.schedule, tax.taxable_cents);
    report.tax = figures::dollars(tax.federal_cents + tax.bc_cents);
    report.contributions = figures::dollars(contributions);
    result.tax += ((report.tax + report.contributions) * usd_per_cad).round_dp(2);
}

struct UsReturn {
    input: election::ElectedYear,
    assessed: election::AssessedElection,
    credit: Option<credit::RegularCreditLimit>,
}

fn us_assessment(
    t: &Trial,
    facts: &HouseholdEvidence,
    treatment: &UsTreatment,
) -> Result<UsReturn, TrialError> {
    let mut filers = t
        .people
        .iter()
        .zip(&facts.members)
        .filter(|(_, f)| f.us_citizen)
        .peekable();
    if filers.peek().is_none()
        || facts
            .members
            .iter()
            .any(|f| f.us_citizen && f.resident_in_bc)
        || (!t.joint && facts.members.iter().filter(|f| f.us_citizen).count() != 1)
        || t.us_losses != (Decimal::ZERO, Decimal::ZERO)
    {
        return Err(evidence_error(
            "US treatment requires one US-only filing unit without opening capital losses",
        ));
    }
    let mut entries = Vec::new();
    let mut aged = 0;
    for (person, _) in filers {
        entries.extend_from_slice(&person.us);
        aged += u8::from(t.year - person.born.year() >= 65);
    }
    let [wages, interest, dividends, gains] = amounts(
        &entries,
        [
            TaxFacet::EmploymentSalary,
            TaxFacet::OrdinaryInterest,
            TaxFacet::QualifiedDividendUS,
            TaxFacet::RealizedLTCGUS,
        ],
    )?;
    let filing = if t.joint {
        election::Filing::Joint
    } else if facts.married {
        election::Filing::Separate
    } else {
        election::Filing::Single
    };
    let (itemized, foreign_earnings) = match treatment {
        UsTreatment::Elections {
            itemized,
            foreign_earnings,
        } => (itemized.clone(), foreign_earnings.clone()),
        UsTreatment::RegularForeignCredit { .. } => (None, None),
    };
    let input = election::ElectedYear {
        year: t.year,
        filing,
        aged_filers: aged,
        wages_cents: nonnegative(wages)?,
        interest_cents: nonnegative(interest)?,
        qualified_dividends_cents: nonnegative(dividends)?,
        long_term_gains_cents: nonnegative(gains)?,
        qualifying_cash_gifts_cents: 0,
        itemized,
        foreign_earnings,
    };
    let assessed = election::assess(&input).map_err(evidence_error)?;
    let limit = match treatment {
        UsTreatment::RegularForeignCredit { groups, elect_out } => {
            let gain = preferred(&input, &assessed);
            let canadian_gain = groups
                .iter()
                .filter(|group| matches!(group.source, credit::Source::Canada))
                .map(|group| u128::from(group.preferred_cents))
                .sum::<u128>();
            if canadian_gain > u128::from(input.long_term_gains_cents).min(gain) {
                return Err(evidence_error(
                    "US-payer dividends require treaty resourcing to enter a foreign preferred group",
                ));
            }
            let limit = credit::assess(&credit::ClassifiedYear {
                year: t.year,
                filing,
                worldwide_ordinary_cents: (assessed.taxable_cents - gain) as u64,
                worldwide_preferred_cents: gain as u64,
                elect_out: *elect_out,
                groups: groups.clone(),
            })
            .map_err(evidence_error)?;
            if assessed.tentative_minimum_tax_cents
                > assessed.regular_cents - limit.current_year_credit_cents
            {
                return Err(evidence_error(
                    "the US foreign credit requires a separate AMT credit limit",
                ));
            }
            Some(limit)
        }
        UsTreatment::Elections { .. } => None,
    };
    Ok(UsReturn {
        input,
        assessed,
        credit: limit,
    })
}

fn preferred(input: &election::ElectedYear, assessed: &election::AssessedElection) -> u128 {
    u128::from(input.qualified_dividends_cents + input.long_term_gains_cents)
        .min(assessed.taxable_cents)
}

fn apply_us(result: &mut TrialYear, r: UsReturn) -> Result<UsAssessment, TrialError> {
    let a = r.assessed;
    let credited = r.credit.as_ref().map_or(0, |c| c.current_year_credit_cents);
    let regular_after_credit = a.regular_cents - credited;
    let minimum = a
        .tentative_minimum_tax_cents
        .saturating_sub(regular_after_credit);
    let figures = figures::us_figures(r.input.year, Decimal::ONE)?;
    let filing = r.input.filing.into();
    let capital_schedule = us::filed(&figures.capital_gains, filing);
    let ordinary_schedule = us::filed(&figures.ordinary, filing);
    let gain = preferred(&r.input, &a);
    let ordinary = a.taxable_cents - gain;
    let ordinary_tax = schedule::tax(ordinary_schedule, ordinary + a.excluded_cents)
        - schedule::tax(ordinary_schedule, a.excluded_cents);
    let d = figures::dollars;
    result.us_before_credits = d(a.tax_before_foreign_credits_cents);
    result.us = d(regular_after_credit + minimum + a.niit_cents);
    result.us_regular = d(a.regular_cents);
    result.us_credit = d(credited);
    result.us_minimum = d(minimum);
    result.us_niit = d(a.niit_cents);
    result.us_agi = d(a.adjusted_gross_income_cents);
    result.us_ordinary_tax = d(ordinary_tax);
    result.us_lt_tax = d(a.regular_cents - ordinary_tax);
    result.us_ordinary_income = d(ordinary);
    result.us_lt_income = d(gain);
    result.us_nii = d(u128::from(
        r.input.interest_cents + r.input.qualified_dividends_cents + r.input.long_term_gains_cents,
    ));
    result.us_taxable_lt = d(u128::from(r.input.long_term_gains_cents));
    result.us_ordinary_rate = bracket_rate(ordinary_schedule, ordinary + a.excluded_cents);
    result.us_lt_rate = bracket_rate(capital_schedule, a.taxable_cents + a.excluded_cents);
    result.tax += result.us;
    Ok(r.credit.map_or(
        UsAssessment::Elections(a),
        UsAssessment::RegularForeignCredit,
    ))
}

/// Assess the existing trial's tallies under supplied filing facts and
/// evidence. An evidence-supported return may share a household with other
/// returns when its tax cannot affect them through a joint return or treaty.
pub fn trial_with_evidence(t: &Trial, facts: &HouseholdEvidence) -> Result<TrialYear, TrialError> {
    trial_with_evidence_and_sales(t, facts, &[]).map(|r| r.0)
}

/// As in [super::trial_with_sales], with explicit filing and household facts.
pub fn trial_with_evidence_and_sales(
    t: &Trial,
    facts: &HouseholdEvidence,
    sales: &[Vec<Sale>],
) -> Result<(TrialYear, Vec<Sources>), TrialError> {
    if t.people.is_empty()
        || t.people.len() > 2
        || t.people.len() != facts.members.len()
        || (facts.married && t.people.len() != 2)
        || (t.joint && (!facts.married || facts.members.iter().any(|f| !f.us_citizen)))
    {
        return Err(TrialError::People);
    }
    if t.usd_per_cad <= Decimal::ZERO {
        return Err(TrialError::Rate);
    }
    if t.us_losses != (Decimal::ZERO, Decimal::ZERO) && !facts.members[0].us_citizen {
        return Err(evidence_error(
            "opening US losses must belong to the first, US-filing household member",
        ));
    }
    let mut trial = t.clone();
    let mut household = Household {
        people: Vec::new(),
        spouses: facts.married.then_some((0, 1)),
    };
    let mut canadian = Vec::new();
    for (p, (person, evidence)) in t.people.iter().zip(&facts.members).enumerate() {
        let death = match &evidence.canada {
            Some(CanadaTreatment::FinalReturn { death, .. }) => Some(*death),
            _ => None,
        };
        if !(1..=t.year).contains(&person.born.year())
            || death.is_some_and(|d| d < person.born || d.year() != t.year)
            || (!evidence.us_citizen && applies(&person.us))
            || (!evidence.resident_in_bc && applies(&person.canada))
            || (!evidence.us_citizen && !evidence.resident_in_bc)
        {
            return Err(evidence_error(
                "the member's filed amounts require consistent filing and lifetime facts",
            ));
        }
        household.people.push(Person {
            member: member(p),
            born: person.born,
            died: death,
            us_citizen: evidence.us_citizen,
            resident_in_canada: evidence.resident_in_bc,
        });
        if let Some(claims) = &evidence.canada {
            if evidence.us_citizen
                || !evidence.resident_in_bc
                || (death.is_some() && !person.canada_losses.is_zero())
                || (facts.married
                    && t.people.iter().any(|q| {
                        q.canada
                            .iter()
                            .any(|(f, a)| *f == TaxFacet::CharitableContribution && !a.is_zero())
                    }))
            {
                return Err(evidence_error(
                    "Canadian treatment requires a BC-only filer, one loss-pool record at death, and no spousal gift claims",
                ));
            }
            canadian.push(Some(canada_assessment(
                t.year,
                person.born,
                &person.canada,
                claims,
            )?));
            trial.people[p].canada.clear();
        } else {
            if person
                .canada
                .iter()
                .chain(&person.us)
                .any(|(facet, amount)| *facet == TaxFacet::SelfEmploymentNet && !amount.is_zero())
            {
                return Err(evidence_error(
                    "self-employment income requires its supported CPP coverage",
                ));
            }
            canadian.push(None);
        }
    }
    let us = facts
        .us
        .as_ref()
        .map(|treatment| us_assessment(t, facts, treatment))
        .transpose()?;
    if us.is_some() {
        for person in &mut trial.people {
            person.us.clear();
        }
    }
    if !sales.iter().all(Vec::is_empty) && us.is_some() {
        return Err(evidence_error(
            "explicit US credit elections require separate sale evidence",
        ));
    }
    let (mut result, sources) = assess_household(&trial, &household, sales)?;
    let rates = figures::canada_rates(TableIndices::BASE, Decimal::ONE)?;
    for (p, assessment) in canadian.iter().enumerate() {
        if let Some(assessment) = assessment {
            apply_canada(&mut result, p, assessment, &rates, t.usd_per_cad);
        }
    }
    let us = us.map(|r| apply_us(&mut result, r)).transpose()?;
    result.evidence = Some(EvidenceReport {
        canada: canadian,
        us,
    });
    Ok((result, sources))
}
