//! A dry run of a year: what the proved engine assesses when a planner tries
//! a candidate's trades. An optimizer, a sequencer or the rebalancer that
//! prices trades gives what each country would read of the year with them,
//! person by person and facet by facet, and reads back the engine's tax, the
//! same law the simulator settles by ([`super::assess`]). Nothing here
//! computes tax: the year is tallied on returns as a run tallies it, and
//! [`super::input`] reads the tallies as it reads a run's.
//!
//! Short- and long-term gains retain their declared character. A year's
//! payments are dated its last day ([`super`]). The brokerage expatriation
//! scenario uses an explicit exclusion-allocation assumption before the
//! proved engine assesses the resulting annual return; §877A itself is not
//! part of the proved return.

use super::{Carried, EngineError, Household, Sale, Sources, Year, assess_sales, facet_key};
use crate::annual::{AnnualReturn, Jurisdiction, TaxYear};
use crate::numeraire::TableIndices;
use cashflow::TaxFacet;
use domain::currency::{CAD, Currency, CurrencyTag, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::{Decimal, RoundingStrategy};
use std::collections::BTreeMap;
use taxes::{canada, schedule, us};

mod evidence;
pub use evidence::{
    CanadaTreatment, CanadianAssessment, EvidenceReport, HouseholdEvidence, MemberFacts,
    UsAssessment, UsTreatment, trial_with_evidence, trial_with_evidence_and_sales,
};

/// One person of a trial: their date of birth, and what each country reads
/// of their year.
#[derive(Debug, Clone, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct TrialPerson {
    pub born: Date,
    /// What the US reads of their year, facet by facet, in US dollars; a gain
    /// is signed.
    #[serde(default)]
    pub us: Vec<(TaxFacet, Decimal)>,
    /// What Canada reads of it, in Canadian dollars.
    #[serde(default)]
    pub canada: Vec<(TaxFacet, Decimal)>,
    /// Their net capital loss carried into the year, in Canadian dollars at
    /// the inclusion rate (s. 111(1)(b)).
    #[serde(default)]
    pub canada_losses: Decimal,
}

/// A year to assess: its people, US citizens resident in Canada, the first
/// two married to each other, and what the household carries into it.
#[derive(Debug, Clone, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct Trial {
    pub year: i32,
    /// US dollars to the Canadian dollar for the year.
    pub usd_per_cad: Decimal,
    /// Whether the household files a joint US return (§6013(a)).
    pub joint: bool,
    pub people: Vec<TrialPerson>,
    /// The household's US capital losses carried in, short-term and
    /// long-term (§1212(b)), in US dollars.
    #[serde(default)]
    pub us_losses: (Decimal, Decimal),
}

/// Brokerage-book §877A scenario inputs, pre-aggregated by US character.
/// The existing exclusion-allocation assumption is shared with the bridge;
/// it is not a proved treatment of expatriation or its elections and assets.
#[derive(Debug, Clone, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct Expatriation {
    pub st_gains: Decimal,
    pub lt_gains: Decimal,
    pub st_losses: Decimal,
    pub lt_losses: Decimal,
    pub exclusion: Decimal,
}

/// The exclusion applied to gain properties before losses, and the signed
/// gains by character that the annual return will read of the scenario.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct ExpatriationAllocation {
    pub exclusion: Decimal,
    pub st: Decimal,
    pub lt: Decimal,
}

impl Expatriation {
    pub fn allocate(&self) -> Result<ExpatriationAllocation, &'static str> {
        if [
            self.st_gains,
            self.lt_gains,
            self.st_losses,
            self.lt_losses,
            self.exclusion,
        ]
        .iter()
        .any(|x| *x < Decimal::ZERO)
        {
            return Err("negative expatriation magnitude");
        }
        let overflow = "expatriation magnitudes exceed supported decimal arithmetic";
        let gains = self.st_gains.checked_add(self.lt_gains).ok_or(overflow)?;
        let excluded = self.exclusion.min(gains);
        let exc_st = if gains > Decimal::ZERO {
            excluded
                .checked_mul(self.st_gains)
                .and_then(|amount| amount.checked_div(gains))
                .ok_or(overflow)?
        } else {
            Decimal::ZERO
        };
        Ok(ExpatriationAllocation {
            exclusion: excluded,
            st: self
                .st_gains
                .checked_sub(exc_st)
                .and_then(|amount| amount.checked_sub(self.st_losses))
                .ok_or(overflow)?,
            lt: excluded
                .checked_sub(exc_st)
                .and_then(|amount| self.lt_gains.checked_sub(amount))
                .and_then(|amount| amount.checked_sub(self.lt_losses))
                .ok_or(overflow)?,
        })
    }
}

/// A dry run of the year after a brokerage-only expatriation scenario.
/// `trial` is the year without that deemed disposition; only the first
/// person's US return receives the allocated gains. Canada sees no sale.
#[derive(Debug, Clone, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct ExpatriationTrial {
    pub trial: Trial,
    pub disposition: Expatriation,
}

pub fn expatriation_trial(
    t: &ExpatriationTrial,
) -> Result<(TrialYear, ExpatriationAllocation), TrialError> {
    // The engine's existing signed amount/proof domain is 2^50 cents.
    let bound = super::figures::dollars(1 << 50);
    if [
        t.disposition.st_gains,
        t.disposition.lt_gains,
        t.disposition.st_losses,
        t.disposition.lt_losses,
        t.disposition.exclusion,
    ]
    .iter()
    .any(|amount| amount.abs() > bound)
    {
        return Err(TrialError::Expatriation(
            "expatriation magnitude exceeds the engine amount bound",
        ));
    }
    let allocation = t.disposition.allocate().map_err(TrialError::Expatriation)?;
    let mut year = t.trial.clone();
    let owner = year.people.first_mut().ok_or(TrialError::People)?;
    owner.us.push((TaxFacet::RealizedSTCGUS, allocation.st));
    owner.us.push((TaxFacet::RealizedLTCGUS, allocation.lt));
    for facet in [TaxFacet::RealizedSTCGUS, TaxFacet::RealizedLTCGUS] {
        let mut merged = Decimal::ZERO;
        for (_, amount) in owner.us.iter().filter(|(kind, _)| *kind == facet) {
            merged = merged.checked_add(*amount).ok_or(TrialError::Amount)?;
        }
        if merged.abs() > bound {
            return Err(TrialError::Expatriation(
                "merged expatriation gain exceeds the engine amount bound",
            ));
        }
    }
    Ok((trial(&year)?, allocation))
}

/// One person's Canadian return, in Canadian dollars.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct CanadaYear {
    /// Federal and BC tax and the OAS recovery tax before the foreign tax
    /// credit.
    pub before_credits: Decimal,
    /// Before-credit regular federal and BC tax, and minimum-tax excess.
    pub regular_tax: Decimal,
    pub federal_tax: Decimal,
    pub bc_tax: Decimal,
    pub minimum_tax: Decimal,
    pub taxable_income: Decimal,
    pub taxable_gain: Decimal,
    pub loss_applied: Decimal,
    /// Federal plus BC statutory bracket rate, before credit phaseouts.
    pub marginal_rate: Decimal,
    /// Federal and BC tax and the OAS recovery tax.
    pub tax: Decimal,
    /// CPP, CPP2 and EI on wages.
    pub contributions: Decimal,
    /// The net capital loss carried out.
    pub losses: Decimal,
}

/// What the engine assessed of a trial.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct TrialYear {
    /// Every US return's tax before its foreign tax credits, in US dollars.
    pub us_before_credits: Decimal,
    /// Every US return's tax, less what the year refunds of the year before's.
    pub us: Decimal,
    /// The US returns' parts, added up: §1 with §1(h), the foreign tax
    /// credit, the minimum tax, the NIIT and §72(t)'s additional tax, and
    /// adjusted gross income.
    pub us_regular: Decimal,
    pub us_credit: Decimal,
    pub us_minimum: Decimal,
    pub us_niit: Decimal,
    pub us_additional: Decimal,
    pub us_agi: Decimal,
    /// The assessed return's regular-tax components and taxable income.
    pub us_ordinary_tax: Decimal,
    pub us_lt_tax: Decimal,
    pub us_ordinary_income: Decimal,
    pub us_lt_income: Decimal,
    pub us_nii: Decimal,
    pub us_taxable_st: Decimal,
    pub us_taxable_lt: Decimal,
    /// Statutory bracket rates of the first person's US return or the
    /// evidenced US filing unit at its assessed taxable income.
    pub us_ordinary_rate: Decimal,
    pub us_lt_rate: Decimal,
    /// The household's US capital losses carried out, short-term and
    /// long-term.
    pub us_losses: (Decimal, Decimal),
    /// Each person's Canadian return, in the order of the trial's people.
    pub canada: Vec<CanadaYear>,
    /// The household's tax in both countries, in US dollars: what it pays
    /// once each country has credited the other's.
    pub tax: Decimal,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub evidence: Option<EvidenceReport>,
}

/// Why a trial cannot be assessed.
#[derive(Debug, thiserror::Error)]
pub enum TrialError {
    #[error(transparent)]
    Engine(#[from] EngineError),
    #[error("a trial has one or two people, the first two married if the return is joint")]
    People,
    #[error("a trial's exchange rate must be positive")]
    Rate,
    #[error("{0}")]
    Expatriation(&'static str),
    #[error("trial facet amounts exceed supported decimal arithmetic")]
    Amount,
    #[error("household tax evidence: {0}")]
    Evidence(String),
}

fn member(p: usize) -> MemberId {
    MemberId::from_uuid(uuid::Uuid::from_u128(p as u128 + 1))
}

fn tallied<C: CurrencyTag>(
    r: &mut AnnualReturn<C>,
    p: usize,
    entries: &[(TaxFacet, Decimal)],
) -> Result<(), TrialError> {
    for &(facet, amount) in entries {
        let slot = r
            .line_items
            .entry(facet_key(member(p), facet))
            .or_insert_with(Currency::<C>::zero);
        *slot = Currency::<C>::new(
            slot.amount()
                .checked_add(amount)
                .ok_or(TrialError::Amount)?,
        );
    }
    Ok(())
}

fn bracket_rate(s: &schedule::Schedule, income: u128) -> Decimal {
    Decimal::from_i128_with_scale(
        (schedule::owed_all(s, income + 1) - schedule::owed_all(s, income)) as i128,
        6,
    )
}

fn cad(usd: Decimal, usd_per_cad: Decimal) -> Decimal {
    (usd / usd_per_cad).round_dp_with_strategy(2, RoundingStrategy::MidpointNearestEven)
}

/// The year the trial describes, assessed by the proved engine.
pub fn trial(t: &Trial) -> Result<TrialYear, TrialError> {
    trial_with_sales(t, &[]).map(|r| r.0)
}

/// Linked dispositions already included in the trial, by owner in USD cents.
/// A remaining annual balance is treated as an estimated opening position.
pub fn trial_with_sales(
    t: &Trial,
    sales: &[Vec<Sale>],
) -> Result<(TrialYear, Vec<Sources>), TrialError> {
    if t.people.is_empty() || t.people.len() > 2 || (t.joint && t.people.len() != 2) {
        return Err(TrialError::People);
    }
    if t.usd_per_cad <= Decimal::ZERO {
        return Err(TrialError::Rate);
    }
    let household = Household::citizens_in_canada(
        &t.people
            .iter()
            .enumerate()
            .map(|(p, person)| (member(p), person.born, None))
            .collect::<Vec<_>>(),
    );
    assess_household(t, &household, sales)
}

fn assess_household(
    t: &Trial,
    household: &Household,
    sales: &[Vec<Sale>],
) -> Result<(TrialYear, Vec<Sources>), TrialError> {
    let year = TaxYear(t.year);
    let mut us = AnnualReturn::<USD>::empty(year, Jurisdiction::Us);
    let mut ca = BTreeMap::new();
    for (p, person) in t.people.iter().enumerate() {
        tallied(&mut us, p, &person.us)?;
        let mut r = AnnualReturn::<CAD>::empty(year, Jurisdiction::Ca);
        tallied(&mut r, p, &person.canada)?;
        ca.insert(member(p), r);
    }
    let losses: BTreeMap<MemberId, Decimal> = t
        .people
        .iter()
        .enumerate()
        .map(|(p, person)| (member(p), person.canada_losses))
        .collect();
    let carried = Carried::opening(household, &losses, t.us_losses.0, t.us_losses.1);
    let (settled, sources) = assess_sales(
        household,
        &Year {
            year: t.year,
            us: &us,
            ca: &ca,
            joint: t.joint,
            joint_before: t.joint,
            usd_per_cad: t.usd_per_cad,
            indices: TableIndices::BASE,
        },
        &carried,
        sales,
    )?;
    let d = super::figures::dollars;
    let a = &settled.assessed;
    let (figures, rates) = super::figures::figures(t.year, TableIndices::BASE, t.usd_per_cad)?;
    let mut out = TrialYear {
        us_before_credits: settled.us_before_credits,
        us: settled.us,
        us_regular: Decimal::ZERO,
        us_credit: Decimal::ZERO,
        us_minimum: Decimal::ZERO,
        us_niit: Decimal::ZERO,
        us_additional: Decimal::ZERO,
        us_agi: Decimal::ZERO,
        us_ordinary_tax: Decimal::ZERO,
        us_lt_tax: Decimal::ZERO,
        us_ordinary_income: Decimal::ZERO,
        us_lt_income: Decimal::ZERO,
        us_nii: Decimal::ZERO,
        us_taxable_st: Decimal::ZERO,
        us_taxable_lt: Decimal::ZERO,
        us_ordinary_rate: Decimal::ZERO,
        us_lt_rate: Decimal::ZERO,
        us_losses: (Decimal::ZERO, Decimal::ZERO),
        canada: Vec::new(),
        tax: settled.us + settled.canada,
        evidence: None,
    };
    for r in &a.year.us {
        out.us_regular += d(r.owed.regular);
        out.us_credit += d(r.owed.credit);
        out.us_minimum += d(r.owed.minimum);
        out.us_niit += d(r.owed.niit);
        out.us_additional += d(r.owed.additional);
        out.us_agi += d(r.agi);
        let totals = r.years.iter().fold(us::zero(), |sum, (_, member)| {
            us::add(&sum, &us::member_totals(&figures.limits, member))
        });
        let ordinary = us::regular_base(&figures, r.filing, &totals);
        let taxable = us::taxable_income(&figures, r.filing, &totals);
        let ordinary_tax = schedule::tax(us::filed(&figures.ordinary, r.filing), ordinary);
        out.us_taxable_st += d(us::short_taxable(&totals.capital));
        out.us_taxable_lt += d(us::long_taxable(&totals.capital));
        out.us_ordinary_income += d(ordinary);
        out.us_lt_income += d(taxable - ordinary);
        out.us_ordinary_tax += d(ordinary_tax);
        out.us_lt_tax += d(r.owed.regular - ordinary_tax);
        out.us_nii += d(taxes::sub(
            taxes::sub(
                taxes::sub(totals.investment, us::absorbed(&totals.capital)),
                us::capital_allowed(r.filing, &totals.capital),
            ),
            totals.currency_loss,
        ));
        if r.members.contains(&0) {
            out.us_ordinary_rate = bracket_rate(us::filed(&figures.ordinary, r.filing), ordinary);
            out.us_lt_rate = bracket_rate(us::filed(&figures.capital_gains, r.filing), taxable);
        }
    }
    for c in &a.carried {
        out.us_losses.0 += d(c.us_losses.short);
        out.us_losses.1 += d(c.us_losses.long);
    }
    for p in 0..t.people.len() {
        let mut year = CanadaYear {
            before_credits: Decimal::ZERO,
            regular_tax: Decimal::ZERO,
            federal_tax: Decimal::ZERO,
            bc_tax: Decimal::ZERO,
            minimum_tax: Decimal::ZERO,
            taxable_income: Decimal::ZERO,
            taxable_gain: Decimal::ZERO,
            loss_applied: Decimal::ZERO,
            marginal_rate: Decimal::ZERO,
            tax: Decimal::ZERO,
            contributions: Decimal::ZERO,
            losses: settled
                .carried
                .0
                .get(p)
                .map_or(Decimal::ZERO, |c| d(c.canada_losses)),
        };
        if let Some(c) = a.year.canada.iter().find(|c| c.person == p) {
            let before = settled
                .canada_uncredited
                .iter()
                .find(|(q, _)| *q == p)
                .map_or(0, |(_, b)| *b);
            year.before_credits = cad(d(before), t.usd_per_cad);
            let filed = canada::Return {
                foreign_tax: 0,
                ..c.filed
            };
            let federal = taxes::sub(
                canada::federal_regular(&rates, &filed),
                canada::reduction(&rates, &filed, &rates.federal),
            );
            let provincial = taxes::sub(
                canada::regular(&rates, &filed, &rates.province, 0),
                canada::reduction(&rates, &filed, &rates.province),
            );
            year.federal_tax = cad(d(federal), t.usd_per_cad);
            year.bc_tax = cad(d(provincial), t.usd_per_cad);
            year.regular_tax = cad(d(federal + provincial + c.recovery), t.usd_per_cad);
            year.minimum_tax = year.before_credits - year.regular_tax;
            let taxable = canada::taxable(&rates, &filed);
            year.taxable_income = cad(d(taxable), t.usd_per_cad);
            year.loss_applied = cad(d(canada::loss_deduction(&filed)), t.usd_per_cad);
            year.taxable_gain = cad(
                d(taxes::sub(
                    canada::capital(&filed.income),
                    canada::loss_deduction(&filed),
                )),
                t.usd_per_cad,
            );
            year.marginal_rate = bracket_rate(&rates.federal.schedule, taxable)
                + bracket_rate(&rates.province.schedule, taxable);
            year.tax = cad(d(c.federal + c.provincial + c.recovery), t.usd_per_cad);
            year.contributions = cad(d(c.contributions), t.usd_per_cad);
        }
        out.canada.push(year);
    }
    Ok((out, sources))
}
