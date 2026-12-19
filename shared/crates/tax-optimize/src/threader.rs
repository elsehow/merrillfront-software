//! Cross-year settlement threading (axis B of the settlement
//! unification).
//!
//! Tax settlement settles one tax
//! year at a time while threading two pieces of cross-year accumulator state:
//! the per-member CA net-capital-loss banks (ADR 0044 / ADR 0045 §3) and the
//! single household-level US §1212 capital-loss carryover (nqt). This struct
//! holds that threading in one place.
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
use domain::currency::{CAD, ExchangeRate, USD};
use domain::id::MemberId;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
use tax::annual::AnnualReturn;
use tax::ca::CaLossCarryforward;
use tax::numeraire::TableIndices;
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
}

impl YearThreader {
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
        self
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
    pub(crate) fn settle_at_fx(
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::TaxFacet;
    use domain::currency::Currency;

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
}
