//! Cross-year settlement threading (axis B of the 9zk.71 settlement
//! unification).
//!
//! Both tax orchestrations — the DEBIT (`settlement_rewriter.rs`, drives
//! scored wealth) and the REPORT (`report::path_tax_totals`, drives JSON
//! output) — settle one tax year at a time while threading two pieces of
//! cross-year accumulator state: the per-member CA net-capital-loss banks
//! (ADR 0044 / ADR 0045 §3) and the single household-level US §1212
//! capital-loss carryover (nqt). The REPORT threaded these as loop locals in
//! `settle_path_years`; the DEBIT threaded them as `&mut self` fields. This
//! struct lifts that threading into one place both callers share.
//!
//! [`YearThreader`] holds the banks + carryover and settles one year via
//! [`YearThreader::settle`], driving the unified [`crate::settle::settle_year_at_fx`]: an
//! empty `terminal_members` set settles every member normally, a non-empty set
//! applies terminal rule B (ITA §111(2)) to each member who died that year. It
//! writes the year's updated banks/carryover back into itself and mutates only
//! its own state — no I/O, no clock, no globals (CLAUDE.md pure-functional
//! core).
//!
//! The dollar accumulation (US/CA/FTC totals) stays in the caller: the
//! threader threads only the bank/carryover state, returning each year's
//! [`YearSettlement`].

use crate::settle::{Carried, Household, SettleError, YearSettlement, settle_household};
use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
pub mod archive;
use tax::annual::AnnualReturn;
use tax::ca::CaLossCarryforward;
use tax::engine::native::{self, Observation, TaxEvidence};
use tax::numeraire::{NominalAnnualReturn, PriceLevel, TableIndices};
use tax::us::federal::FilingStatus;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// Holds what each person carries between years and the household's facts,
/// and settles one tax year at a time through the proved engine
/// ([`crate::settle::settle_household`]), threading what the year carries out.
#[derive(Clone)]
pub struct YearThreader {
    /// The people whose dates of birth [`Self::with_household`] gave, in
    /// the order of `carried`.
    household: Household,
    carried: Carried,
    /// What is carried in by members whose dates of birth have not been
    /// given: each one's Canadian net capital loss, and the US losses until
    /// someone carries them. A year is refused while any remain.
    undated: BTreeMap<MemberId, Decimal>,
    undated_us: Option<(Decimal, Decimal)>,
    /// Whether the household elected to file jointly in the US last year.
    joint_before: bool,
    /// Whether [`Self::with_household`] has given the household's facts.
    facts_given: bool,
}

impl YearThreader {
    /// What the canonical settlement carries: each member's Canadian net
    /// capital loss and the household's US capital losses.
    pub fn loss_state(
        &self,
    ) -> (
        BTreeMap<MemberId, CaLossCarryforward>,
        UsCapitalLossCarryover,
    ) {
        let (short, long) = self.carried.us_losses();
        (
            self.carried
                .canada_losses(&self.household)
                .into_iter()
                .map(|(m, l)| (m, CaLossCarryforward::new(Currency::new(l))))
                .collect(),
            UsCapitalLossCarryover::new(Currency::new(short), Currency::new(long)),
        )
    }

    /// Seed the threader with each member's opening Canadian net capital loss
    /// and the household's US capital losses. No year is settled until
    /// [`Self::with_household`] gives every member's date of birth.
    pub fn new(
        banks: BTreeMap<MemberId, CaLossCarryforward>,
        us_carryover: UsCapitalLossCarryover,
    ) -> Self {
        Self {
            household: Household {
                people: vec![],
                spouses: None,
            },
            carried: Carried::none(0),
            undated: banks
                .iter()
                .map(|(m, b)| (*m, b.balance().amount()))
                .collect(),
            undated_us: Some((
                us_carryover.short_term().amount(),
                us_carryover.long_term().amount(),
            )),
            joint_before: true,
            facts_given: false,
        }
    }

    /// The household's facts: its people's dates of birth, deaths and
    /// citizenship. What each member carries follows them. A member carried
    /// before whom the facts do not name keeps their place.
    pub fn with_household(mut self, mut household: Household) -> Self {
        for p in &self.household.people {
            if household.index_of(p.member).is_none() {
                household.people.push(*p);
            }
        }
        let mut carried = self.carried.reordered(&self.household, &household);
        let opening = Carried::opening(&household, &self.undated, Decimal::ZERO, Decimal::ZERO);
        for (p, person) in household.people.iter().enumerate() {
            if self.undated.remove(&person.member).is_some() {
                carried.0[p].canada_losses = opening.0[p].canada_losses;
            }
        }
        if let (Some((short, long)), Some(first)) = (self.undated_us, carried.0.first_mut()) {
            first.us_losses.short += tax::engine::figures::cents(short);
            first.us_losses.long += tax::engine::figures::cents(long);
            self.undated_us = None;
        }
        self.carried = carried;
        self.household = household;
        self.facts_given = true;
        self
    }

    /// Whether [`Self::with_household`] has given the household's facts.
    pub fn knows_household(&self) -> bool {
        self.facts_given
    }

    /// Settle one tax year at the pinned exchange rate. `terminal_members` are
    /// the members who die during `year`. Refused, with what is carried left
    /// unchanged, if a member it carries for or the returns tally has no date
    /// of birth ([`Self::with_household`]).
    pub fn settle(
        &mut self,
        us: &AnnualReturn<USD>,
        ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
        terminal_members: BTreeSet<MemberId>,
        filing: FilingStatus,
    ) -> Result<YearSettlement, SettleError> {
        self.settle_at_fx(
            us,
            ca_per_member,
            terminal_members,
            filing,
            tax::fx::pinned_cad_usd(),
        )
    }

    /// Like [`Self::settle`] at the path's CAD→USD `rate`.
    pub fn settle_at_fx(
        &mut self,
        us: &AnnualReturn<USD>,
        ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
        terminal_members: BTreeSet<MemberId>,
        filing: FilingStatus,
        fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
    ) -> Result<YearSettlement, SettleError> {
        self.settle_in_units(
            us,
            ca_per_member,
            &terminal_members,
            filing,
            fx_cad_to_usd_rate,
            TableIndices::BASE,
        )
    }

    // A failed calculation leaves what is carried unchanged.
    fn settle_in_units(
        &mut self,
        us: &AnnualReturn<USD>,
        ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
        terminal_members: &BTreeSet<MemberId>,
        filing: FilingStatus,
        fx: ExchangeRate<CAD, USD>,
        indices: TableIndices,
    ) -> Result<YearSettlement, SettleError> {
        let household = self.household_for_year(us.year.0, terminal_members)?;
        let outcome = settle_household(
            &household,
            us,
            ca_per_member,
            &self.carried,
            filing,
            self.joint_before,
            fx,
            indices,
        )?;
        self.record_year(household, outcome.carried, filing);
        Ok(outcome.settlement)
    }

    fn household_for_year(
        &self,
        year: i32,
        terminal_members: &BTreeSet<MemberId>,
    ) -> Result<Household, SettleError> {
        // The engine refuses anyone the returns tally whom the household
        // does not name; a member carried for without a date of birth is
        // refused here.
        if let Some((member, _)) = self.undated.iter().find(|(_, loss)| !loss.is_zero()) {
            return Err(tax::engine::EngineError::NoDateOfBirth(*member).into());
        }
        if self
            .undated_us
            .is_some_and(|(s, l)| !s.is_zero() || !l.is_zero())
        {
            return Err(SettleError::Household(
                "US losses are carried but no member's date of birth is given".into(),
            ));
        }
        let mut household = self.household.clone();
        household.died_in(terminal_members, year);
        Ok(household)
    }

    fn record_year(&mut self, household: Household, carried: Carried, filing: FilingStatus) {
        self.household = household;
        self.carried = carried;
        self.joint_before = filing == FilingStatus::MarriedJoint;
    }

    fn try_native(
        &mut self,
        year: i32,
        terminal_members: &BTreeSet<MemberId>,
        filing: FilingStatus,
        fx: ExchangeRate<CAD, USD>,
        indices: TableIndices,
        payment: NativePayment<'_>,
    ) -> Result<NominalSettlement, tax::engine::EngineError> {
        let mut household = self
            .household_for_year(year, terminal_members)
            .map_err(|error| match error {
                SettleError::Engine(error) => error,
                error => tax::engine::EngineError::Native(error.to_string()),
            })?;
        household.spouses =
            (filing != FilingStatus::Single && household.people.len() >= 2).then_some((0, 1));
        let (assessed, (ca_tax, ca_paid)) = match payment.evidence {
            Some(evidence) => {
                let quote = evidence.settlement_quote(payment.date, fx.rate())?;
                let assessed = native::assess(
                    &household,
                    &native::Year {
                        year,
                        joint: filing == FilingStatus::MarriedJoint,
                        joint_before: self.joint_before,
                        indices,
                        observations: payment.observations,
                        tax: evidence,
                    },
                    &self.carried,
                )?;
                let funding = assessed.canada_funding(quote)?;
                (assessed, funding)
            }
            None => {
                let assessed = native::assess_modeled(
                    &household,
                    &native::Year {
                        year,
                        joint: filing == FilingStatus::MarriedJoint,
                        joint_before: self.joint_before,
                        indices,
                        observations: payment.observations,
                        tax: fx.rate(),
                    },
                    &self.carried,
                )?;
                let funding = assessed.canada_funding_at_spot(fx.rate())?;
                (assessed, funding)
            }
        };
        self.record_year(household, assessed.carried, filing);
        Ok(NominalSettlement(
            YearSettlement {
                us_tax: assessed.us_before_credits,
                ca_tax,
                ftc: assessed.us_before_credits - assessed.us_due + ca_tax - ca_paid,
                us_paid: assessed.us_due,
                ca_paid,
            },
            Some(NativeTaxes {
                us_due: assessed.us_due,
                canada_due: assessed.canada_due,
                canada_before_credits: assessed.canada_before_credits,
            }),
            None,
        ))
    }
}

/// Nominal-dollar adapter over the SAME settlement and carryforward machinery.
/// `indices` declares each country's future tax-table index, independently
/// of payment-date CPI. Choosing these indices (including statutory lags and
/// wage-indexed CPP/EI ceilings) belongs to the path's policy assumptions.
/// No production path opts in until event aggregation/payment units are wired.
#[derive(Clone)]
pub struct NominalYearThreader {
    nominal: YearThreader,
    last_year: Option<i32>,
    archive: Option<std::sync::Arc<archive::Archive>>,
}

/// A nominal assessed liability. Explicit conversion is required before a
/// real-dollar portfolio debit; payment timing may differ from the income year.
#[derive(Debug)]
pub struct NominalSettlement(YearSettlement, Option<NativeTaxes>, Option<String>);

/// The two assessed bills before the Canadian bill is valued for USD funding.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeTaxes {
    pub us_due: Currency<USD>,
    pub canada_due: Currency<CAD>,
    pub canada_before_credits: Currency<CAD>,
}

#[derive(Clone, Copy)]
pub(crate) struct NativePayment<'a> {
    pub date: Date,
    pub observations: &'a [Observation],
    pub evidence: Option<&'a TaxEvidence>,
}

impl NominalSettlement {
    pub fn as_nominal(&self) -> &YearSettlement {
        &self.0
    }
    pub fn native_taxes(&self) -> Option<&NativeTaxes> {
        self.1.as_ref()
    }
    pub fn compatibility_reason(&self) -> Option<&str> {
        self.2.as_deref()
    }
    pub fn at_payment_price(&self, level: PriceLevel) -> YearSettlement {
        scale_settlement(&self.0, Decimal::ONE / level.value())
    }
}

fn scale_settlement(value: &YearSettlement, factor: Decimal) -> YearSettlement {
    let YearSettlement {
        us_tax,
        ca_tax,
        ftc,
        us_paid,
        ca_paid,
    } = value;
    YearSettlement {
        us_tax: *us_tax * factor,
        ca_tax: *ca_tax * factor,
        ftc: *ftc * factor,
        us_paid: *us_paid * factor,
        ca_paid: *ca_paid * factor,
    }
}

impl NominalYearThreader {
    pub fn new(banks: BTreeMap<MemberId, CaLossCarryforward>, us: UsCapitalLossCarryover) -> Self {
        Self {
            nominal: YearThreader::new(banks, us),
            last_year: None,
            archive: None,
        }
    }

    /// The household's facts ([`YearThreader::with_household`]).
    pub fn with_household(mut self, household: Household) -> Self {
        if let Some(saved) = &mut self.archive {
            std::sync::Arc::make_mut(saved).household = Some(household.clone());
        }
        self.nominal = self.nominal.with_household(household);
        self
    }

    /// Whether the household's facts are known ([`YearThreader::knows_household`]).
    pub fn knows_household(&self) -> bool {
        self.nominal.knows_household()
    }

    /// Nominal native-currency balances; neither inflation nor changing FX
    /// revalues these records between years.
    pub fn loss_state(
        &self,
    ) -> (
        BTreeMap<MemberId, CaLossCarryforward>,
        UsCapitalLossCarryover,
    ) {
        self.nominal.loss_state()
    }

    pub fn settle(
        &mut self,
        us: &NominalAnnualReturn<USD>,
        ca: &BTreeMap<MemberId, NominalAnnualReturn<CAD>>,
        terminal_members: &BTreeSet<MemberId>,
        filing: FilingStatus,
        fx: ExchangeRate<CAD, USD>,
        indices: impl Into<TableIndices>,
    ) -> Result<NominalSettlement, SettleError> {
        self.settle_with_payment(us, ca, terminal_members, filing, fx, indices.into(), None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn settle_with_payment(
        &mut self,
        us: &NominalAnnualReturn<USD>,
        ca: &BTreeMap<MemberId, NominalAnnualReturn<CAD>>,
        terminal_members: &BTreeSet<MemberId>,
        filing: FilingStatus,
        fx: ExchangeRate<CAD, USD>,
        indices: TableIndices,
        native_payment: Option<NativePayment<'_>>,
    ) -> Result<NominalSettlement, SettleError> {
        let year = us.as_nominal().year.0;
        if us.as_nominal().jurisdiction != tax::Jurisdiction::Us
            || ca.values().any(|r| {
                r.as_nominal().year.0 != year
                    || r.as_nominal().jurisdiction != tax::Jurisdiction::Ca
            })
        {
            return Err(SettleError::InvalidNominalReturns(
                "year or jurisdiction mismatch",
            ));
        }
        if self.last_year.is_some_and(|prior| year != prior + 1) {
            return Err(SettleError::InvalidNominalReturns(
                "settle consecutive years exactly once",
            ));
        }
        let archived_input = self.archive.as_ref().map(|_| {
            archive::Inputs::capture(
                us,
                ca,
                terminal_members,
                filing,
                fx,
                indices,
                &self.nominal.household,
                native_payment,
            )
        });
        // The engine reads nominal amounts against figures scaled by each
        // country's index, so nothing carried is re-expressed between years.
        let mut working = self.nominal.clone();
        let ca: BTreeMap<_, _> = ca
            .iter()
            .map(|(m, r)| (*m, r.as_nominal().clone()))
            .collect();
        let mut compatibility = None;
        let native = if let Some(payment) = native_payment {
            match working.try_native(year, terminal_members, filing, fx, indices, payment) {
                Ok(settled) => Some(settled),
                Err(tax::engine::EngineError::NativeCompatibility(reason))
                    if payment.evidence.is_none() =>
                {
                    compatibility = Some(reason);
                    None
                }
                Err(error) => return Err(error.into()),
            }
        } else {
            None
        };
        let result = match native {
            Some(settled) => settled,
            None => NominalSettlement(
                working.settle_in_units(
                    us.as_nominal(),
                    &ca,
                    terminal_members,
                    filing,
                    fx,
                    indices,
                )?,
                None,
                compatibility,
            ),
        };
        self.nominal = working;
        self.last_year = Some(year);
        if let (Some(saved), Some(input)) = (&mut self.archive, archived_input) {
            std::sync::Arc::make_mut(saved).record(input, result.0.clone());
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::TaxFacet;

    fn d(x: i64) -> Decimal {
        Decimal::from(x)
    }

    /// Two sequential years thread Canada's net capital loss: a seeded loss
    /// shelters the first year's gain and is used up, so the same gain in the
    /// second year is taxed.
    #[test]
    fn settle_threads_ca_loss_bank_chronologically() {
        let member = MemberId::from_path_local(0, 0);
        // A $100,000 CAD net capital loss: the taxable half of the first
        // year's gain is under it.
        let banks = BTreeMap::from([(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(d(100_000))),
        )]);
        let mut threader = YearThreader::new(banks, UsCapitalLossCarryover::zero()).with_household(
            tax::engine::Household::born_on(
                &[member],
                domain::time::Date::from_ymd(1970, 1, 1).unwrap(),
            ),
        );
        let year =
            |y| tax::engine::returns_of(y, &[(member, TaxFacet::RealizedGainCA, d(100_000))]);
        let (us, ca) = year(2030);
        let y1 = threader
            .settle(&us, &ca, BTreeSet::new(), FilingStatus::Single)
            .expect("year 1 settles");
        let (us, ca) = year(2031);
        let y2 = threader
            .settle(&us, &ca, BTreeSet::new(), FilingStatus::Single)
            .expect("year 2 settles");
        assert_eq!(y1.ca_paid.amount(), Decimal::ZERO, "year 1 sheltered");
        assert!(y2.ca_paid.amount() > Decimal::ZERO, "year 2 taxed");
        // The second year takes what was left of the loss, and is taxed on
        // the rest of its gain.
        assert_eq!(
            threader.loss_state().0[&member].balance().amount(),
            Decimal::ZERO
        );
    }

    /// A year is refused, not assessed at some assumed age, until every
    /// member it carries for or the returns tally has a date of birth.
    #[test]
    fn a_member_without_a_date_of_birth_is_refused() {
        let member = MemberId::from_path_local(0, 0);
        let banks = BTreeMap::from([(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(d(1_000))),
        )]);
        let (us, ca) =
            tax::engine::returns_of(2030, &[(member, TaxFacet::EmploymentSalary, d(50_000))]);
        let mut undated = YearThreader::new(banks.clone(), UsCapitalLossCarryover::zero());
        let refused = undated
            .settle(&us, &ca, BTreeSet::new(), FilingStatus::Single)
            .unwrap_err();
        assert!(
            refused.to_string().contains("no date of birth"),
            "{refused}"
        );
        // Another member's date of birth does not stand in for theirs.
        let other = MemberId::from_path_local(0, 1);
        let born = domain::time::Date::from_ymd(1970, 1, 1).unwrap();
        let mut elsewhere = YearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
            .with_household(tax::engine::Household::born_on(&[other], born));
        assert!(
            elsewhere
                .settle(&us, &ca, BTreeSet::new(), FilingStatus::Single)
                .is_err()
        );
        let mut dated = YearThreader::new(banks, UsCapitalLossCarryover::zero())
            .with_household(tax::engine::Household::born_on(&[member], born));
        assert!(
            dated
                .settle(&us, &ca, BTreeSet::new(), FilingStatus::Single)
                .is_ok()
        );
    }

    /// A nominal year's US tax at table index 2 is the base year's at half
    /// the amounts, doubled, up to a cent's rounding of each figure (Canada's
    /// CPP exemption and pension amount are fixed in nominal dollars).
    #[test]
    fn a_nominal_year_at_index_two_doubles_the_base_year() {
        let member = MemberId::from_path_local(0, 1);
        let at = |scale: i64| {
            tax::engine::returns_of(
                2030,
                &[
                    (member, TaxFacet::EmploymentSalary, d(60_000 * scale)),
                    (member, TaxFacet::OrdinaryInterest, d(5_000 * scale)),
                ],
            )
        };
        let settle = |scale: i64, index: i64| {
            let (us, ca) = at(scale);
            let mut t = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::zero())
                .with_household(tax::engine::Household::born_on(
                    &[member],
                    domain::time::Date::from_ymd(1970, 1, 1).unwrap(),
                ));
            t.settle(
                &NominalAnnualReturn::from_nominal(us),
                &ca.into_iter()
                    .map(|(m, r)| (m, NominalAnnualReturn::from_nominal(r)))
                    .collect(),
                &BTreeSet::new(),
                FilingStatus::Single,
                tax::fx::pinned_cad_usd(),
                PriceLevel::new(d(index)).unwrap(),
            )
            .unwrap()
            .as_nominal()
            .us_paid
            .amount()
        };
        let base = settle(1, 1);
        let doubled = settle(2, 2);
        assert!((doubled - base * d(2)).abs() < d(1), "{base} {doubled}");
    }
}
