//! A dry run of a year: what the proved engine assesses when a planner tries
//! a candidate's trades. An optimizer, a sequencer or the rebalancer that
//! prices trades gives what each country would read of the year with them,
//! person by person and facet by facet, and reads back the engine's tax, the
//! same law the simulator settles by ([`super::assess`]). Nothing here
//! computes tax: the year is tallied on returns as a run tallies it, and
//! [`super::input`] reads the tallies as it reads a run's.
//!
//! Short- and long-term gains retain their declared character. A year's
//! payments are dated its last day ([`super`]).

use super::{Carried, EngineError, Household, Sale, Sources, Year, assess_sales, facet_key};
use crate::annual::{AnnualReturn, Jurisdiction, TaxYear};
use crate::numeraire::TableIndices;
use cashflow::TaxFacet;
use domain::currency::{CAD, Currency, CurrencyTag, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::{Decimal, RoundingStrategy};
use std::collections::BTreeMap;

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

/// One person's Canadian return, in Canadian dollars.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct CanadaYear {
    /// Federal and BC tax and the OAS recovery tax before the foreign tax
    /// credit.
    pub before_credits: Decimal,
    /// The net capital loss carried out.
    pub losses: Decimal,
}

/// What the engine assessed of a trial.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct TrialYear {
    /// Every US return's tax before its foreign tax credits, in US dollars.
    pub us_before_credits: Decimal,
    /// The US returns' parts, added up: §1 with §1(h), the foreign tax
    /// credit, the minimum tax and the NIIT.
    pub us_regular: Decimal,
    pub us_credit: Decimal,
    pub us_minimum: Decimal,
    pub us_niit: Decimal,
    /// The household's US capital losses carried out, short-term and
    /// long-term.
    pub us_losses: (Decimal, Decimal),
    /// Each person's Canadian return, in the order of the trial's people.
    pub canada: Vec<CanadaYear>,
    /// The household's tax in both countries, in US dollars: what it pays
    /// once each country has credited the other's.
    pub tax: Decimal,
}

/// Why a trial cannot be assessed.
#[derive(Debug, thiserror::Error)]
pub enum TrialError {
    #[error(transparent)]
    Engine(#[from] EngineError),
    #[error("a trial names no person and date of birth; the engine reads each person's age")]
    NoPeople,
    #[error("a trial has one or two people, the first two married if the return is joint")]
    People,
    #[error("a joint return needs the spouse's date of birth")]
    JointNeedsSpouse,
    #[error("a trial's carried losses and dividends cannot be negative")]
    Negative,
    #[error("a trial's exchange rate must be positive")]
    Rate,
    #[error("trial facet amounts exceed supported decimal arithmetic")]
    Amount,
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

fn cad(usd: Decimal, usd_per_cad: Decimal) -> Decimal {
    (usd / usd_per_cad).round_dp_with_strategy(2, RoundingStrategy::MidpointNearestEven)
}

/// Linked dispositions already included in the trial, by owner in USD cents.
/// A remaining annual balance is treated as an estimated opening position.
pub fn trial_with_sales(
    t: &Trial,
    sales: &[Vec<Sale>],
) -> Result<(TrialYear, Vec<Sources>), TrialError> {
    if t.people.is_empty() {
        return Err(TrialError::NoPeople);
    }
    if t.joint && t.people.len() == 1 {
        return Err(TrialError::JointNeedsSpouse);
    }
    if t.people.len() > 2 {
        return Err(TrialError::People);
    }
    if t.usd_per_cad <= Decimal::ZERO {
        return Err(TrialError::Rate);
    }
    let dividend = |&(facet, _): &(TaxFacet, Decimal)| {
        matches!(
            facet,
            TaxFacet::OrdinaryDividendUS | TaxFacet::QualifiedDividendUS
        )
    };
    if t.us_losses.0 < Decimal::ZERO
        || t.us_losses.1 < Decimal::ZERO
        || t.people.iter().any(|p| {
            p.canada_losses < Decimal::ZERO
                || p.us
                    .iter()
                    .chain(&p.canada)
                    .any(|e| dividend(e) && e.1 < Decimal::ZERO)
        })
    {
        return Err(TrialError::Negative);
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
    let mut out = TrialYear {
        us_before_credits: settled.us_before_credits,
        us_regular: Decimal::ZERO,
        us_credit: Decimal::ZERO,
        us_minimum: Decimal::ZERO,
        us_niit: Decimal::ZERO,
        us_losses: (Decimal::ZERO, Decimal::ZERO),
        canada: Vec::new(),
        tax: settled.us + settled.canada,
    };
    for r in &a.year.us {
        out.us_regular += d(r.owed.regular);
        out.us_credit += d(r.owed.credit);
        out.us_minimum += d(r.owed.minimum);
        out.us_niit += d(r.owed.niit);
    }
    for c in &a.carried {
        out.us_losses.0 += d(c.us_losses.short);
        out.us_losses.1 += d(c.us_losses.long);
    }
    for p in 0..t.people.len() {
        let mut year = CanadaYear {
            before_credits: Decimal::ZERO,
            losses: settled
                .carried
                .0
                .get(p)
                .map_or(Decimal::ZERO, |c| d(c.canada_losses)),
        };
        if a.year.canada.iter().any(|c| c.person == p) {
            let before = settled
                .canada_uncredited
                .iter()
                .find(|(q, _)| *q == p)
                .map_or(0, |(_, b)| *b);
            year.before_credits = cad(d(before), t.usd_per_cad);
        }
        out.canada.push(year);
    }
    Ok((out, sources))
}
