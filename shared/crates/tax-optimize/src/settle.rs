//! Tax-year settlement: a year's returns, as the run recorded them, assessed
//! by the one tax engine, the proved `taxes` crate (`spec/taxes`,
//! `Engine.Input.assess`; `tax::engine` builds its input).
//!
//! The return projection tallies each member's income, gains and gifts by
//! tax facet on every return; the engine reads those tallies, the household's
//! facts and what each person carries in, and returns both countries' returns
//! for the year: each US return's tax with its foreign tax credits, each
//! person's Canadian federal and BC tax with Canada's foreign tax credit, the
//! OAS recovery tax and CPP, CPP2 and EI, the credits between the two in the
//! treaty's order (Art. XXIV(4) to (6)), and what each person carries out.
//! Nothing here computes tax.
//!
//! **One unit.** Every [`YearSettlement`] field is US dollars. The engine has
//! one unit of account: Canada's figures are converted at the year's
//! CAD→USD rate, and what Canada carries is kept in Canadian dollars between
//! years (`tax::engine::Carried`).
//!
//! **Projected law.** Each year starts with the 2026 figures and drops the
//! §151(d)(5)(C) senior deduction after 2028.

use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::MemberId;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::AnnualReturn;
use tax::ca::CaLossCarryforward;
pub(crate) use tax::engine::{Carried, Household};
use tax::us::federal::FilingStatus;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// One tax year's settlement by country, before and after the credits each
/// grants, in US dollars.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct YearSettlement {
    /// Every US return's tax before its foreign tax credits: the regular tax,
    /// the minimum tax, the NIIT and §72(t)'s additional tax.
    pub us_tax: Currency<USD>,
    /// Every Canadian return's tax before Canada's foreign tax credit:
    /// federal and BC tax, the OAS recovery tax and CPP, CPP2 and EI.
    pub ca_tax: Currency<USD>,
    /// The credits both countries grant: `us_tax - us_paid + ca_tax - ca_paid`.
    pub ftc: Currency<USD>,
    /// What the US returns owe after their credits, less what the year
    /// refunds of the year before's (foreign tax carried back, §904(c)).
    pub us_paid: Currency<USD>,
    /// What the Canadian returns owe after Canada's credit.
    pub ca_paid: Currency<USD>,
}

impl YearSettlement {
    /// Total household tax for the year: `us_paid + ca_paid` (USD).
    pub fn total(&self) -> Currency<USD> {
        self.us_paid + self.ca_paid
    }
}

/// One tax year's settlement and what each person carries out of it.
pub struct SettleOutcome {
    pub settlement: YearSettlement,
    /// Each member's Canadian net capital loss carried, in Canadian dollars at
    /// the inclusion rate (ITA s. 111(1)(b)), read from `carried`.
    pub ca_banks: BTreeMap<MemberId, CaLossCarryforward>,
    /// The household's US capital losses carried (§1212(b)), read from
    /// `carried`.
    pub us_carryover: UsCapitalLossCarryover,
    /// Everything each person carries into the next year, as the engine
    /// returned it.
    pub(crate) carried: Carried,
}

/// Settle one tax year's US + per-member CA returns into a [`YearSettlement`],
/// at the pinned exchange rate, under a joint US election. The settlement is
/// of the members the returns tally or the banks name, each of whom must be
/// one of `household`'s people, whose dates of birth it gives; any other is
/// refused (`EngineError::NoDateOfBirth`).
pub fn settle_year(
    household: &Household,
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
) -> Result<SettleOutcome, SettleError> {
    settle_year_at_fx(
        household,
        us,
        ca_per_member,
        ca_loss_banks,
        us_carryover,
        &BTreeSet::new(),
        FilingStatus::MarriedJoint,
        tax::fx::pinned_cad_usd(),
    )
}

/// Like [`settle_year`] at an explicit CAD→USD `rate`, with the members who
/// die during the year and the US filing status.
#[allow(clippy::too_many_arguments)]
pub fn settle_year_at_fx(
    household: &Household,
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    dying_members: &BTreeSet<MemberId>,
    filing: FilingStatus,
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
) -> Result<SettleOutcome, SettleError> {
    let members: BTreeSet<MemberId> = ca_per_member
        .keys()
        .chain(ca_loss_banks.keys())
        .copied()
        .chain(tax::engine::tallied_members(us))
        .collect();
    let mut household = household.of_members(members)?;
    household.died_in(dying_members, us.year.0);
    let carried = Carried::opening(
        &household,
        &ca_loss_banks
            .iter()
            .map(|(m, b)| (*m, b.balance().amount()))
            .collect(),
        us_carryover.short_term().amount(),
        us_carryover.long_term().amount(),
    );
    settle_household(
        &household,
        us,
        ca_per_member,
        &carried,
        filing,
        filing == FilingStatus::MarriedJoint,
        fx_cad_to_usd_rate,
        tax::numeraire::TableIndices::BASE,
    )
}

/// Year-of-death settlement: [`settle_year`] with `dying_member` dying in the
/// year.
pub fn settle_year_terminal(
    household: &Household,
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    dying_member: MemberId,
) -> Result<SettleOutcome, SettleError> {
    settle_year_at_fx(
        household,
        us,
        ca_per_member,
        ca_loss_banks,
        us_carryover,
        &BTreeSet::from([dying_member]),
        FilingStatus::MarriedJoint,
        tax::fx::pinned_cad_usd(),
    )
}

/// The one settlement: the proved engine's year for `household`
/// (`tax::engine::assess`), from the returns' tallies by member and facet,
/// what each person carries in, the US filing election this year and last,
/// the CAD→USD rate and each country's table index (the returns' amounts are
/// in the units the indices scale the 2026 figures to).
#[allow(clippy::too_many_arguments)]
pub fn settle_household(
    household: &Household,
    us: &AnnualReturn<USD>,
    ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
    carried: &Carried,
    filing: FilingStatus,
    joint_before: bool,
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
    indices: tax::numeraire::TableIndices,
) -> Result<SettleOutcome, SettleError> {
    let mut household = household.clone();
    household.spouses =
        (filing != FilingStatus::Single && household.people.len() >= 2).then_some((0, 1));
    let settled = tax::engine::assess(
        &household,
        &tax::engine::Year {
            year: us.year.0,
            us,
            ca: ca_per_member,
            joint: filing == FilingStatus::MarriedJoint,
            joint_before,
            usd_per_cad: fx_cad_to_usd_rate.rate(),
            indices,
        },
        carried,
    )?;
    let settlement = YearSettlement {
        us_tax: Currency::new(settled.us_before_credits),
        ca_tax: Currency::new(settled.canada_before_credits),
        ftc: Currency::new(
            settled.us_before_credits - settled.us + settled.canada_before_credits - settled.canada,
        ),
        us_paid: Currency::new(settled.us),
        ca_paid: Currency::new(settled.canada),
    };
    let (short, long) = settled.carried.us_losses();
    Ok(SettleOutcome {
        settlement,
        ca_banks: settled
            .carried
            .canada_losses(&household)
            .into_iter()
            .map(|(m, loss)| (m, CaLossCarryforward::new(Currency::new(loss))))
            .collect(),
        us_carryover: UsCapitalLossCarryover::new(Currency::new(short), Currency::new(long)),
        carried: settled.carried,
    })
}

/// Settlement errors: the engine's input could not be built, from the
/// vendored tax data or the household's facts.
#[derive(Debug, thiserror::Error)]
pub enum SettleError {
    #[error("invalid nominal tax returns: {0}")]
    InvalidNominalReturns(&'static str),
    #[error("tax engine input: {0}")]
    Engine(#[from] tax::engine::EngineError),
    #[error("the household's facts could not be read from the log: {0}")]
    Household(String),
}
