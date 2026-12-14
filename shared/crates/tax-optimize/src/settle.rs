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
//! **Projected law.** Each year starts with the 2026 figures
//! ([`FROZEN_TAX_YEAR`]) and drops the §151(d)(5)(C) senior deduction
//! after 2028. A nominal settlement scales the indexed figures by
//! each country's declared table index (`threader::NominalYearThreader`).

use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::MemberId;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::AnnualReturn;
use tax::ca::CaLossCarryforward;
pub use tax::engine::{Carried, Household};
use tax::us::federal::FilingStatus;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// The frozen statutory tax year (ADR 0042). All bracket lookups normalize
/// to this year regardless of the simulated calendar year.
pub const FROZEN_TAX_YEAR: i32 = 2026;

/// The minimal survivor facts the US filing-status state machine reads
/// (ADR 0097). Plain data assembled at the settlement call site — from the
/// live `sim::household_state::HouseholdSnapshot` on the debit path or a
/// log-replayed snapshot on the report path — never globally mutated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SurvivorFilingState {
    /// Number of household members still alive at the settled year-end.
    pub n_alive: usize,
    /// Calendar year of the first death in the recorded married pair.
    /// Never supply the death of a single filer or another household member.
    /// `None` while both spouses are alive or when no marriage exists.
    pub first_death_year: Option<i32>,
    /// Whether a QSS-qualifying dependent (IRC § 2(a)) exists in the survivor
    /// years. Without one, the QSS window collapses to zero and the survivor
    /// is `Single` from the year after first death.
    /// The branch is kept live (ADR 0097 fork ruling) for a household whose
    /// spouse dies while a child is still a dependent.
    pub has_qualifying_dependent: bool,
}

/// US filing status for `tax_year`, derived from the household's mortality
/// state (ADR 0097). Pure: takes the survivor facts, returns the IRC § 1 / § 2
/// status. No I/O, no clock, no globals.
///
/// Authority: IRC § 1 (rate schedules), § 2(a) (QSS / surviving-spouse
/// schedule), § 6013(a)(3) (MFJ allowed in the year of a spouse's death).
///
/// State machine (in `tax_year` terms):
/// 1. **Both alive** (`first_death_year.is_none()`, two filers ever existed):
///    `MarriedJoint`.
/// 2. **Year of first death** (`tax_year == first_death_year`):
///    `MarriedJoint` (IRC § 6013(a)(3) — the survivor may file jointly for
///    the decedent's final tax year).
/// 3. **QSS window** (`first_death_year < tax_year <= first_death_year + 2`)
///    **and** `has_qualifying_dependent`: `QualifyingSurvivingSpouse`
///    (numerically equal to MFJ, IRC § 2(a)).
/// 4. **Otherwise** (post-window, or no qualifying dependent): `Single`.
///
/// A never-married lone founding household (one member ever, no death) has
/// `first_death_year == None` and `n_alive <= 1`: it falls to `Single`.
pub fn filing_status_for_year(state: &SurvivorFilingState, tax_year: i32) -> FilingStatus {
    match state.first_death_year {
        // Both members alive (no death yet). Two-filer household => MFJ; a
        // lone founding member (never two filers) => Single.
        None => {
            if state.n_alive >= 2 {
                FilingStatus::MarriedJoint
            } else {
                FilingStatus::Single
            }
        }
        Some(first_death) => {
            if tax_year <= first_death {
                // Year of (or before) the first death: MFJ under § 6013(a)(3).
                FilingStatus::MarriedJoint
            } else if state.has_qualifying_dependent && tax_year <= first_death + 2 {
                // QSS window (<=2 years after the death year), dependent present.
                FilingStatus::QualifyingSurvivingSpouse
            } else {
                // Post-window, or no qualifying dependent: Single.
                FilingStatus::Single
            }
        }
    }
}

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
    pub carried: Carried,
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
    #[error(transparent)]
    Cache(#[from] crate::nominal_cache::NominalCacheError),
    #[error("invalid nominal tax returns: {0}")]
    InvalidNominalReturns(&'static str),
    #[error("tax engine input: {0}")]
    Engine(#[from] tax::engine::EngineError),
    #[error("the household's facts could not be read from the log: {0}")]
    Household(String),
}

#[cfg(test)]
mod tests {
    use super::*;

    // ---- ADR 0097: survivor-phase US filing status -------------------------

    /// The state machine: MFJ while both alive (incl. the year of first death,
    /// IRC § 6013(a)(3)); the year after, with no qualifying dependent, the
    /// survivor is Single.
    #[test]
    fn filing_status_state_machine_mfj_until_death_then_single() {
        // Both alive: MFJ.
        let both_alive = SurvivorFilingState {
            n_alive: 2,
            first_death_year: None,
            has_qualifying_dependent: false,
        };
        assert_eq!(
            filing_status_for_year(&both_alive, 2040),
            FilingStatus::MarriedJoint
        );
        // First death in 2050. The death year itself: MFJ (§ 6013(a)(3)).
        let survivor = SurvivorFilingState {
            n_alive: 1,
            first_death_year: Some(2050),
            has_qualifying_dependent: false,
        };
        assert_eq!(
            filing_status_for_year(&survivor, 2050),
            FilingStatus::MarriedJoint
        );
        // The year after, no dependent: Single.
        assert_eq!(
            filing_status_for_year(&survivor, 2051),
            FilingStatus::Single
        );
        // Decades later: still Single.
        assert_eq!(
            filing_status_for_year(&survivor, 2070),
            FilingStatus::Single
        );
    }

    /// With a QSS-qualifying dependent the survivor files QSS (== MFJ) for the
    /// two years after the death, then Single (IRC § 2(a)).
    #[test]
    fn filing_status_qss_window_when_dependent_present() {
        let survivor = SurvivorFilingState {
            n_alive: 1,
            first_death_year: Some(2050),
            has_qualifying_dependent: true,
        };
        // Death year: MFJ.
        assert_eq!(
            filing_status_for_year(&survivor, 2050),
            FilingStatus::MarriedJoint
        );
        // Two QSS years.
        assert_eq!(
            filing_status_for_year(&survivor, 2051),
            FilingStatus::QualifyingSurvivingSpouse
        );
        assert_eq!(
            filing_status_for_year(&survivor, 2052),
            FilingStatus::QualifyingSurvivingSpouse
        );
        // Window expires: Single.
        assert_eq!(
            filing_status_for_year(&survivor, 2053),
            FilingStatus::Single
        );
    }
}
