//! Production's one tax engine: the proved `taxes` crate (`spec/taxes`,
//! `Engine.Input.assess`), given what each country reads of a year
//! ([`trial::Trial`]): a payment for each person and facet, each country's
//! record of the person's gains, and what each person carries in.
//!
//! * **Dates.** A trial has each year's sums, not each payment's day. Every
//!   payment and gain is dated the last day of its year. Only §72(t)'s 59½
//!   reads a payment's day, so a person who turns 59½ during a year is read as
//!   past it for the whole year.
//! * **Accounts.** A facet says which kind of plan a withdrawal came from, so
//!   each person is given one account of each kind ([`Kind`]). Income one
//!   country reads and the other does not (a TFSA's income, which only the
//!   US taxes; a US fund's capital gain distribution, which Canada reads as
//!   income) is paid into an account only the reading country does not
//!   shelter. Every plan's investment in the contract is nothing.
//! * **One unit of account.** The engine has one currency; amounts are US
//!   cents, Canada's converted at the year's rate.

pub use taxes::returns::sales::{LossRule, Sale, Sources};
pub mod facet;
pub mod figures;
pub mod trial;

pub use taxes;

use facet::TaxFacet;
use figures::{cents, dollars, signed_cents};
use rust_decimal::Decimal;
use std::collections::BTreeMap;
use taxes::returns::{GiftClaim, Input, Person, carry_none};
use taxes::{
    CANADA_SHELTERS, Facts, Flow, Gift, Item, Legal, Payment, Realized, Status, US_SHELTERS,
    Wrapper,
};
use trial::Trial;

/// Why the engine's input could not be built.
#[derive(Debug, thiserror::Error)]
pub enum EngineError {
    #[error("invalid sale projection, supply payment evidence through the native return")]
    SaleProjection,
    #[error("short-term net exceeds the engine amount bound")]
    ShortTerm,
    #[error("currency conversion needs a positive quote and a representable amount")]
    Currency,
    /// No such table, or one later than the year.
    #[error("no vendored {0} tables to assess {1} on")]
    NoTable(i32, i32),
    /// A year before the first vendored table (`figures::YEARS`).
    #[error("no tax tables for {0}: the earliest vendored year is 2025")]
    NoTables(i32),
    /// A figure the year's supplied sources do not state (`figures::Stated`).
    #[error("{0}'s tax tables do not state {1}")]
    Unstated(i32, String),
}

/// Each person's accounts, in order.
const WRAPPERS: [Wrapper; 7] = [
    Wrapper::Ordinary,
    Wrapper::Rrsp,
    Wrapper::Tfsa,
    Wrapper::Ira,
    Wrapper::Elective,
    Wrapper::Governmental,
    Wrapper::Hsa,
];

/// The account each person has of each kind, in the order of [`WRAPPERS`].
#[derive(Clone, Copy)]
enum Kind {
    Ordinary,
    Rrsp,
    /// Income only the US reads: Canada shelters a TFSA, the US does not.
    Tfsa,
    Ira,
    Elective,
    Governmental,
    /// Income only Canada reads: the US shelters an HSA, Canada does not.
    Hsa,
}

/// How a facet enters the engine.
enum Reads {
    /// A payment from outside or from a holding, read by each country that
    /// reads it.
    Income(Item),
    /// A withdrawal from a plan of this kind.
    Withdrawn(Kind),
    /// Net §988 investment income, separate from capital gains and losses.
    CurrencyInvestment,
    /// US short-term gain or loss. Canada has no holding-period distinction.
    ShortTerm,
    /// A gain or loss in the country's own record.
    Gain,
    /// A US fund's capital gain distribution: the US reads a long-term gain,
    /// Canada foreign income.
    Distribution,
    /// A gift of securities.
    Given,
    /// Neither country taxes it, or the engine has no reading of it.
    Nothing,
}

/// The engine's reading of each facet.
fn reads(f: TaxFacet) -> Reads {
    use Reads::*;
    match f {
        TaxFacet::EmploymentSalary => Income(Item::Wages(false, false)),
        // No self-employment in the engine: read as wages (spec gap).
        TaxFacet::SelfEmploymentNet => Income(Item::Wages(false, false)),
        TaxFacet::OrdinaryInterest | TaxFacet::OIDAccrual => Income(Item::Interest(false)),
        TaxFacet::QualifiedDividendUS => Income(Item::Dividends(true, false, true)),
        TaxFacet::OrdinaryDividendUS => Income(Item::Dividends(true, false, false)),
        // A third country's dividends reach the household through a US
        // fund: a US payer's (no third-country credit; spec gap).
        TaxFacet::ForeignDividendQualified => Income(Item::Dividends(true, false, true)),
        TaxFacet::ForeignDividendWithheld => Income(Item::Dividends(true, false, false)),
        // A Canadian corporation's dividend is qualified for the US under
        // §1(h)(11)(C)(i)(II), the treaty being comprehensive.
        TaxFacet::EligibleDividendCanadian => Income(Item::Dividends(false, true, true)),
        TaxFacet::NonEligibleDividendCA => Income(Item::Dividends(false, false, true)),
        TaxFacet::CapitalGainDistributionUS => Distribution,
        TaxFacet::TfsaGrowth => Income(Item::Interest(false)),
        TaxFacet::UcrpPension | TaxFacet::Plan457bDistribution => Withdrawn(Kind::Governmental),
        TaxFacet::Plan401kDistribution | TaxFacet::NonQualifiedAnnuityPayout => {
            Withdrawn(Kind::Elective)
        }
        TaxFacet::TraditionalIraDistribution => Withdrawn(Kind::Ira),
        TaxFacet::RrspDistribution => Withdrawn(Kind::Rrsp),
        TaxFacet::LTCG
        | TaxFacet::RealizedLTCGUS
        | TaxFacet::RealizedGainCA
        | TaxFacet::DeemedDispositionGain
        | TaxFacet::PrincipalResidenceGainUS
        | TaxFacet::CurrencyCapitalGainCA => Gain,
        TaxFacet::CurrencyInvestmentGainUS => CurrencyInvestment,
        TaxFacet::STCG | TaxFacet::RealizedSTCGUS => ShortTerm,
        TaxFacet::CharitableContribution => Given,
        TaxFacet::RothIraDistribution
        | TaxFacet::HsaDistribution
        | TaxFacet::TaxFree
        | TaxFacet::ROCDistribution
        | TaxFacet::ForeignWithholdingPaid
        | TaxFacet::InvestmentIncomeUS(_)
        | TaxFacet::InvestmentIncomeCA(_) => Nothing,
    }
}

/// A signed net as the engine's two fields, its gain and its loss; none above
/// 2⁵⁰ dollars either way.
fn split(net: Decimal) -> Option<(u64, u64)> {
    if net.abs() > dollars(1 << 50) {
        return None;
    }
    let cents = signed_cents(net);
    Some((cents.max(0) as u64, (-cents).max(0) as u64))
}

/// What each country reads of a person's year, facet by facet: the US in US
/// dollars and Canada in Canadian dollars.
type Tally = BTreeMap<TaxFacet, [Decimal; 2]>;

/// The engine's input for a trial, whose people are read as `tallies`, with
/// their `sales`; the exchange rate as the fraction `(num, den)`.
fn input(
    t: &Trial,
    tallies: &[Tally],
    sales: &[Vec<Sale>],
    (num, den): (u128, u128),
) -> Result<Input, EngineError> {
    // What a year's tables leave unstated (`figures::Stated`) is held at nil:
    // the retirement limits are read only for contributions and deferrals,
    // which no trial makes; the RRSP limit and instalment threshold only
    // for what a year carries out, which is not reported.
    let stated = figures::stated(t.year, t.usd_per_cad)?;
    let mut paid = Vec::new();
    let mut people = Vec::new();
    for (p, tally) in tallies.iter().enumerate() {
        let mut person = person(t, p, tally, &mut paid)?;
        let losses = cents(t.people[p].canada_losses);
        person.carried.canada_losses = taxes::currency::half_up(losses, num, den);
        people.push(person);
    }
    // The first person carries the household's US losses.
    people[0].carried.us_losses.short = cents(t.us_losses.0);
    people[0].carried.us_losses.long = cents(t.us_losses.1);
    Ok(Input {
        year: t.year.max(0) as u128,
        wrappers: people.iter().flat_map(|_| WRAPPERS).collect(),
        people,
        joint: t.joint,
        joint_before: t.joint,
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures: stated.us,
        canada_rates: stated.canada,
        paid,
        sales: sales.to_vec(),
    })
}

/// Person `p` of a trial with nothing carried in, their payments added to `paid`.
fn person(
    t: &Trial,
    p: usize,
    tally: &Tally,
    paid: &mut Vec<Payment>,
) -> Result<Person, EngineError> {
    let date = taxes::Date {
        year: t.year.max(0) as u128,
        month: 12,
        day: 31,
    };
    let account = |kind: Kind| p * WRAPPERS.len() + kind as usize;
    let mut pay = |kind: Kind, amount: u128, flow: Flow| {
        if amount > 0 {
            paid.push(Payment {
                person: p,
                date,
                account: account(kind),
                amount,
                flow,
            });
        }
    };
    let realize = |gains: &mut Vec<Realized>, amount: Decimal| {
        let gain = signed_cents(amount);
        if gain != 0 {
            gains.push(Realized {
                date,
                account: account(Kind::Ordinary),
                gain,
            });
        }
    };
    let (mut us_gains, mut canada_gains) = (Vec::new(), Vec::new());
    let (mut short, mut currency) = (Decimal::ZERO, (0, 0));
    for (facet, [us, canada]) in tally {
        let (us, canada) = (*us, canada * t.usd_per_cad);
        let most = || cents(us).max(cents(canada));
        match reads(*facet) {
            Reads::Income(item) => {
                let both = cents(us).min(cents(canada));
                pay(Kind::Ordinary, both, Flow::Income(item, None));
                pay(Kind::Tfsa, cents(us) - both, Flow::Earned(item));
                pay(Kind::Hsa, cents(canada) - both, Flow::Earned(item));
            }
            Reads::Withdrawn(kind) => pay(kind, most(), Flow::Withdrawn(most())),
            Reads::Given => pay(Kind::Ordinary, most(), Flow::Given(Gift::Securities(0))),
            Reads::Gain => {
                realize(&mut us_gains, us);
                realize(&mut canada_gains, canada);
            }
            Reads::ShortTerm => {
                short = short.checked_add(us).ok_or(EngineError::ShortTerm)?;
                realize(&mut canada_gains, canada);
            }
            Reads::Distribution => {
                realize(&mut us_gains, us);
                let item = Item::Dividends(true, false, false);
                pay(Kind::Hsa, cents(canada), Flow::Earned(item));
            }
            // Only investment-purpose CAD custody enters this facet, so
            // §988(e)'s personal exclusion never applies.
            Reads::CurrencyInvestment => currency = split(us).ok_or(EngineError::Currency)?,
            Reads::Nothing => {}
        }
    }
    let (us_short_gain, us_short_loss) = split(short).ok_or(EngineError::ShortTerm)?;
    let spouse = (t.people.len() == 2).then(|| 1 - p);
    let view = Legal {
        taxes: true,
        spouse,
    };
    let born = t.people[p].born;
    Ok(Person {
        facts: Facts {
            member: true,
            spouse,
            status: Status {
                us_citizen: true,
                resident_in_canada: true,
                elects_out_of_rollover: false,
                elects_us_residence: false,
                common_law: false,
            },
        },
        born: taxes::Date {
            year: born.year().max(0) as u128,
            month: born.month().into(),
            day: born.day().into(),
        },
        us_view: view,
        canada_view: view,
        us_gains,
        us_short_gain,
        us_short_loss,
        us_currency_gain: currency.0,
        us_currency_loss: currency.1,
        canada_gains,
        carried: carry_none(t.people.len() * WRAPPERS.len()),
        withheld: 0,
        claim: GiftClaim {
            claimed_by: None,
            up_to: None,
        },
    })
}

fn validate_sales(sales: &[Vec<Sale>], people: usize) -> Result<(), EngineError> {
    if sales.len() > people
        || sales
            .iter()
            .flatten()
            .try_fold(0u128, |n, s| {
                if s.loss_rule.highest_rate_ppm > 1_000_000 || s.paid_us.is_some() {
                    return None;
                }
                n.checked_add(s.us.unsigned_abs())?
                    .checked_add(s.canada.unsigned_abs())?
                    .checked_add(s.long.unsigned_abs())
                    .filter(|v| *v <= 1 << 50)
            })
            .is_none()
    {
        return Err(EngineError::SaleProjection);
    }
    Ok(())
}
