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

use crate::settle::{SettleError, YearSettlement, settle_year_inner};
use domain::currency::{CAD, ExchangeRate, USD};
use domain::id::MemberId;
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};
pub mod archive;
use tax::annual::AnnualReturn;
use tax::ca::CaLossCarryforward;
use tax::ca::charitable::CaCharitableCarryforward;
use tax::numeraire::{NominalAnnualReturn, PriceLevel, TableIndices};
use tax::us::charitable::UsCharitableCarryforward;
use tax::us::federal::FilingStatus;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// Holds the cross-year settlement accumulator state — the per-member CA
/// net-capital-loss banks and the US §1212 capital-loss carryover — and
/// settles one tax year at a time, threading that state internally.
#[derive(Clone)]
pub struct YearThreader {
    /// Per-member CA loss banks (ADR 0045 §3), threaded chronologically. Each
    /// member's bank exhausts independently against its own CA return; absent
    /// members default to a zero bank inside [`settle_year`].
    banks: BTreeMap<MemberId, CaLossCarryforward>,
    /// US §1212 capital-loss carryover (single household-level, MFJ-joint),
    /// threaded chronologically so a banked net LT loss shelters a later gain.
    us_carryover: UsCapitalLossCarryover,
    /// US charitable-deduction carryover (IRC § 170(d)(1), ADR 0094), threaded
    /// chronologically. Always seeded empty — no config seeds it.
    us_charitable: UsCharitableCarryforward,
    /// Per-member CA donation carryover (ITA § 118.1(1)(c), ADR 0094), threaded
    /// chronologically. Always seeded empty — no config seeds it.
    ca_charitable: BTreeMap<MemberId, CaCharitableCarryforward>,
}

impl YearThreader {
    /// Read-only audit of the state produced by the canonical settlement.
    pub fn loss_state(
        &self,
    ) -> (
        &BTreeMap<MemberId, CaLossCarryforward>,
        UsCapitalLossCarryover,
    ) {
        (&self.banks, self.us_carryover)
    }
    /// Seed the threader with the initial per-member CA banks and US §1212
    /// carryover (the path's starting state). The charitable carryovers (ADR
    /// 0094) always start empty — nothing seeds them from config — so they are
    /// not constructor parameters.
    pub fn new(
        banks: BTreeMap<MemberId, CaLossCarryforward>,
        us_carryover: UsCapitalLossCarryover,
    ) -> Self {
        Self {
            banks,
            us_carryover,
            us_charitable: UsCharitableCarryforward::zero(),
            ca_charitable: BTreeMap::new(),
        }
    }

    /// Settle one tax year, threading the per-member CA loss banks and the
    /// US §1212 carryover internally. `terminal_members` are the members who
    /// die DURING `year` (→ terminal rule B, ITA §111(2), for each); empty ⇒
    /// every member settles normally. Not just the last death — a first
    /// decedent's death year is terminal too (merrillfront-4zc8). Returns the
    /// year's [`YearSettlement`], or `None` on the build-data-only error path —
    /// in which case all banks retain their pre-settlement state.
    pub fn settle(
        &mut self,
        us: &AnnualReturn<USD>,
        ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
        terminal_members: BTreeSet<MemberId>,
        filing: FilingStatus,
    ) -> Option<YearSettlement> {
        // Default: the pinned FX rate (v2.0.0 byte-identity). The report path
        // and tests call this; the in-path DEBIT rewriter calls `settle_at_fx`
        // with the realized path rate (bead 1th / ADR 0054).
        self.settle_at_fx(
            us,
            ca_per_member,
            terminal_members,
            filing,
            tax::fx::pinned_cad_usd(),
        )
    }

    /// Like [`Self::settle`] but converts the CA arms CAD→USD at an explicit
    /// path FX `rate` (bead 1th / ADR 0054). `rate` is CAD→USD (multiply),
    /// from the path's `SYNTH_CADUSD` level via
    /// `tax::fx::cad_to_usd_rate_from_level`. Passing `tax::fx::pinned_cad_usd()`
    /// reproduces [`Self::settle`] exactly.
    pub fn settle_at_fx(
        &mut self,
        us: &AnnualReturn<USD>,
        ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
        terminal_members: BTreeSet<MemberId>,
        filing: FilingStatus,
        fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
    ) -> Option<YearSettlement> {
        self.settle_in_units(
            us,
            ca_per_member,
            &terminal_members,
            filing,
            fx_cad_to_usd_rate,
            TableIndices::BASE,
        )
        .ok()
    }

    // A failed calculation leaves every bank unchanged. Forecasting uses a
    // clone; a successful real settlement advances each vintage exactly once.
    fn settle_in_units(
        &mut self,
        us: &AnnualReturn<USD>,
        ca_per_member: &BTreeMap<MemberId, AnnualReturn<CAD>>,
        terminal_members: &BTreeSet<MemberId>,
        filing: FilingStatus,
        fx: ExchangeRate<CAD, USD>,
        indices: TableIndices,
    ) -> Result<YearSettlement, SettleError> {
        let outcome = settle_year_inner(
            us,
            ca_per_member,
            self.banks.clone(),
            self.us_carryover,
            self.us_charitable,
            self.ca_charitable.clone(),
            terminal_members,
            filing,
            fx,
            indices,
        )?;
        self.banks = outcome.ca_banks;
        self.us_carryover = outcome.us_carryover;
        self.us_charitable = outcome.us_charitable;
        self.ca_charitable = outcome.ca_charitable;
        Ok(outcome.settlement)
    }

    fn scale(&mut self, us_factor: Decimal, ca_factor: Decimal) {
        for bank in self.banks.values_mut() {
            *bank = CaLossCarryforward::new(bank.balance() * ca_factor);
        }
        self.us_carryover = UsCapitalLossCarryover::new(
            self.us_carryover.short_term() * us_factor,
            self.us_carryover.long_term() * us_factor,
        );
        self.us_charitable = self.us_charitable.scaled(us_factor);
        for bank in self.ca_charitable.values_mut() {
            *bank = bank.scaled(ca_factor);
        }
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
pub struct NominalSettlement(YearSettlement);

impl NominalSettlement {
    pub fn as_nominal(&self) -> &YearSettlement {
        &self.0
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

    /// Nominal native-currency balances; neither inflation nor changing FX
    /// revalues these records between years.
    pub fn loss_state(
        &self,
    ) -> (
        &BTreeMap<MemberId, CaLossCarryforward>,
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
        let indices = indices.into();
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
        let archived_input = self
            .archive
            .as_ref()
            .map(|_| archive::Inputs::capture(us, ca, terminal_members, filing, fx, indices));
        let mut working = self.nominal.clone();
        working.scale(
            Decimal::ONE / indices.us.value(),
            Decimal::ONE / indices.ca.value(),
        );
        let mut ca: BTreeMap<_, _> = ca
            .iter()
            .map(|(m, r)| (*m, r.at_index(indices.ca)))
            .collect();
        // A bank-only member must still have a return; otherwise the canonical
        // settlement would omit that member's unspent bank from its output.
        for member in working.banks.keys().chain(working.ca_charitable.keys()) {
            ca.entry(*member).or_insert_with(|| {
                AnnualReturn::empty(us.as_nominal().year, tax::Jurisdiction::Ca)
            });
        }
        // Returns now have different table numeraires. Convert CAD table units
        // into USD table units at the same canonical FTC/settlement seam.
        let table_fx = ExchangeRate::new(
            fx.rate() * indices.ca.value() / indices.us.value(),
            fx.observed_at(),
        );
        let settlement = working.settle_in_units(
            &us.at_index(indices.us),
            &ca,
            terminal_members,
            filing,
            table_fx,
            indices,
        )?;
        working.scale(indices.us.value(), indices.ca.value());
        self.nominal = working;
        self.last_year = Some(year);
        let result = scale_settlement(&settlement, indices.us.value());
        if let (Some(saved), Some(input)) = (&mut self.archive, archived_input) {
            std::sync::Arc::make_mut(saved).record(input, result.clone());
        }
        Ok(NominalSettlement(result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{CAD, Currency, USD};
    use rust_decimal::Decimal;
    use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
    use tax::us::federal::FilingStatus;

    #[test]
    fn nominal_donation_vintages_keep_amounts_and_expire_once() {
        let member = MemberId::from_path_local(0, 0);
        let mut t =
            NominalYearThreader::new_recording(BTreeMap::new(), UsCapitalLossCarryover::zero());
        let us = NominalAnnualReturn::from_nominal(us_return(
            2026,
            &[
                (tax::lines::US_1040_LINE_1A, 100_000),
                (tax::lines::US_1040_SCH_A_CHARITABLE, 60_000),
            ],
        ));
        let ca = BTreeMap::from([(
            member,
            NominalAnnualReturn::from_nominal(ca_return(
                2026,
                &[
                    (tax::lines::CA_T1_LINE_10100, 100_000),
                    (tax::lines::CA_T1_LINE_34900, 120_000),
                ],
            )),
        )]);
        t.settle(
            &us,
            &ca,
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            TableIndices {
                bc: None,
                us: PriceLevel::new(Decimal::from(2)).unwrap(),
                ca: PriceLevel::new(Decimal::from(3)).unwrap(),
            },
        )
        .unwrap();
        let restore = |t: &NominalYearThreader| {
            let bytes = serde_json::to_vec(&t.archive().unwrap()).unwrap();
            let saved: archive::Archive = serde_json::from_slice(&bytes).unwrap();
            saved.restore().unwrap()
        };
        t = restore(&t);
        // Division by a nonterminating index (3) can round below 1e-18
        // nominal dollars; no cent-level revaluation of either bank is allowed.
        assert_eq!(
            t.nominal.us_charitable.total().amount().round_dp(18),
            Decimal::from(30_000)
        );
        assert_eq!(
            t.nominal.ca_charitable[&member]
                .total()
                .amount()
                .round_dp(18),
            Decimal::from(45_000)
        );
        for year in 2027..=2031 {
            let us = NominalAnnualReturn::from_nominal(us_return(year, &[]));
            let index = PriceLevel::new(if year % 2 == 0 {
                Decimal::from(2)
            } else {
                Decimal::new(5, 1)
            })
            .unwrap();
            t.settle(
                &us,
                &BTreeMap::new(),
                &BTreeSet::new(),
                FilingStatus::MarriedJoint,
                tax::fx::pinned_cad_usd(),
                TableIndices {
                    bc: None,
                    us: index,
                    ca: PriceLevel::BASE,
                },
            )
            .unwrap();
            t = restore(&t);
            let remaining = if year == 2031 { 0 } else { 30_000 };
            assert_eq!(
                t.nominal.us_charitable.total().amount().round_dp(18),
                Decimal::from(remaining)
            );
            let remaining = if year == 2031 { 0 } else { 45_000 };
            assert_eq!(
                t.nominal.ca_charitable[&member]
                    .total()
                    .amount()
                    .round_dp(18),
                Decimal::from(remaining)
            );
        }
    }

    fn us_return(year: i32, items: &[(&str, i64)]) -> AnnualReturn<USD> {
        let mut r = AnnualReturn::empty(TaxYear(year), Jurisdiction::Us);
        for (k, v) in items {
            r.line_items
                .insert((*k).into(), Currency::<USD>::new(Decimal::new(*v, 0)));
        }
        r
    }
    fn ca_return(year: i32, items: &[(&str, i64)]) -> AnnualReturn<CAD> {
        let mut r = AnnualReturn::empty(TaxYear(year), Jurisdiction::Ca);
        for (k, v) in items {
            r.line_items
                .insert((*k).into(), Currency::<CAD>::new(Decimal::new(*v, 0)));
        }
        r
    }

    fn fresh_us_carryover() -> UsCapitalLossCarryover {
        UsCapitalLossCarryover::zero()
    }

    /// Two sequential years thread the CA loss bank chronologically: a year-1
    /// seeded bank shelters a year-1 gain and exhausts, so the SAME gain in
    /// year 2 is fully taxed. If the bank re-applied fresh per year it would
    /// shelter both years; threaded, only year 1 is sheltered. Models
    /// `settle_path_years_threads_ca_loss_bank_chronologically` (cli score.rs tests).
    #[test]
    fn settle_threads_ca_loss_bank_chronologically() {
        let member = MemberId::from_path_local(0, 0);
        // Each year: $200k gross capital gain (→ $100k included @ 50%).
        let us = us_return(2030, &[]);
        let ca_year = |y: i32| {
            let mut m = BTreeMap::new();
            m.insert(member, ca_return(y, &[("ca_t1_line_12700", 200_000)]));
            m
        };

        // A $100k bank shelters exactly one year's included gain.
        let mut banks = BTreeMap::new();
        banks.insert(
            member,
            CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(100_000, 0))),
        );
        let mut threader = YearThreader::new(banks, fresh_us_carryover());

        let y1 = threader
            .settle(
                &us,
                &ca_year(2030),
                BTreeSet::new(),
                FilingStatus::MarriedJoint,
            )
            .expect("year 1 settles");
        let y2 = threader
            .settle(
                &us,
                &ca_year(2031),
                BTreeSet::new(),
                FilingStatus::MarriedJoint,
            )
            .expect("year 2 settles");

        // Year 1's gain is fully sheltered by the seeded bank → zero CA tax.
        assert_eq!(y1.ca_tax.amount(), Decimal::ZERO, "year 1 sheltered");
        // The bank exhausted in year 1, so year 2's identical gain is taxed —
        // proving chronological threading (not fresh-per-year re-application).
        assert!(
            y2.ca_tax.amount() > Decimal::ZERO,
            "year 2 must be taxed (bank exhausted in year 1), got {}",
            y2.ca_tax.amount()
        );
    }

    /// The terminal-member year routes through rule B (ITA §111(2)) and is
    /// cheaper than a normal year on the same inputs: the leftover bank offsets
    /// ordinary income after sheltering the gain. Models settle.rs's
    /// `settle_year_terminal_applies_rule_b_on_dying_member`.
    #[test]
    fn settle_terminal_member_routes_rule_b_cheaper() {
        let member = MemberId::from_path_local(0, 0);
        let us = us_return(2030, &[]);
        let ca = || {
            let mut m = BTreeMap::new();
            m.insert(
                member,
                ca_return(
                    2030,
                    &[("ca_t1_line_10100", 200_000), ("ca_t1_line_12700", 200_000)],
                ),
            );
            m
        };
        let bank = || {
            let mut b = BTreeMap::new();
            b.insert(
                member,
                CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(1_000_000, 0))),
            );
            b
        };

        let mut normal_threader = YearThreader::new(bank(), fresh_us_carryover());
        let normal = normal_threader
            .settle(&us, &ca(), BTreeSet::new(), FilingStatus::MarriedJoint)
            .expect("normal settles");

        let mut terminal_threader = YearThreader::new(bank(), fresh_us_carryover());
        let terminal = terminal_threader
            .settle(
                &us,
                &ca(),
                BTreeSet::from([member]),
                FilingStatus::MarriedJoint,
            )
            .expect("terminal settles");

        assert!(
            terminal.total().amount() < normal.total().amount(),
            "terminal (rule B ordinary offset) must be cheaper: terminal {} vs normal {}",
            terminal.total().amount(),
            normal.total().amount()
        );
    }
}
