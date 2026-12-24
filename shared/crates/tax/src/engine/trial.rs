//! A year as a planner tries it: what the proved engine assesses when an
//! optimizer, a sequencer or the rebalancer gives what each country would read
//! of the year, person by person and facet by facet. It is the law the
//! simulator settles by (`taxes::returns::assess`). Short- and long-term gains
//! keep their declared character.

use super::facet::TaxFacet;
use super::figures::dollars;
use super::{EngineError, Sale, Sources, Tally, input, validate_sales};
use domain::time::Date;
use rust_decimal::{Decimal, RoundingStrategy};
use taxes::{canada, currency::half_up, returns::CanadaReturn, us};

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
    let tallies = t.people.iter().map(tally).collect::<Result<Vec<_>, _>>()?;
    validate_sales(sales, t.people.len())?;
    let rate = t.usd_per_cad.normalize();
    let (num, den) = (rate.mantissa().unsigned_abs(), 10_u128.pow(rate.scale()));
    let input = input(t, &tallies, sales, (num, den))?;
    let assessed = taxes::returns::assess(&input);
    let returns = assessed.year;
    let sum = |part: fn(&us::Owed) -> u128| -> Decimal {
        returns.us.iter().map(|r| dollars(part(&r.owed))).sum()
    };
    let carried = assessed.carried.iter();
    // Someone with nothing to report files no Canadian return.
    let filed = |p: usize| returns.canada.iter().find(|c| c.person == p);
    let before_credits = |c: &CanadaReturn| {
        let filed = canada::Return {
            foreign_tax: 0,
            ..c.filed
        };
        let rates = &input.canada_rates;
        let tax = canada::federal(rates, &filed) + canada::provincial(rates, &filed) + c.recovery;
        (dollars(tax) / t.usd_per_cad)
            .round_dp_with_strategy(2, RoundingStrategy::MidpointNearestEven)
    };
    let canada = carried.clone().enumerate().map(|(p, c)| CanadaYear {
        before_credits: filed(p).map_or(Decimal::ZERO, before_credits),
        losses: dollars(half_up(c.canada_losses, den, num)),
    });
    let canada_tax = |c: &CanadaReturn| c.federal + c.provincial + c.recovery + c.contributions;
    let result = TrialYear {
        us_regular: sum(|owed| owed.regular),
        us_credit: sum(|owed| owed.credit),
        us_minimum: sum(|owed| owed.minimum),
        us_niit: sum(|owed| owed.niit),
        us_losses: (
            carried.clone().map(|c| dollars(c.us_losses.short)).sum(),
            carried.clone().map(|c| dollars(c.us_losses.long)).sum(),
        ),
        canada: canada.collect(),
        // Less what the year refunds of the year before's (a carryback of
        // unused foreign tax).
        tax: dollars(returns.us.iter().map(|r| us::owed_total(&r.owed)).sum())
            - dollars(assessed.refund)
            + dollars(returns.canada.iter().map(canada_tax).sum()),
    };
    Ok((result, returns.sources))
}

/// Each facet's sum in each country.
fn tally(person: &TrialPerson) -> Result<Tally, TrialError> {
    let mut sums = Tally::new();
    for (country, entries) in [&person.us, &person.canada].into_iter().enumerate() {
        for &(facet, amount) in entries {
            let sum = &mut sums.entry(facet).or_default()[country];
            *sum = sum.checked_add(amount).ok_or(TrialError::Amount)?;
        }
    }
    Ok(sums)
}
