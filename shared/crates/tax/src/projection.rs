//! Event-sourced tax-return projection: folds `CashflowEvent`s into
//! per-year `AnnualReturn` line items per jurisdiction.
//!
//! Line-key mapping is jurisdiction × `TaxFacet` → identifier string
//! (e.g. `us_1040_line_1a`, `ca_t1_line_10100`). Recurring streams are
//! out of scope for this projection — those are realized into
//! `IncomeObserved` / `ExpenseObserved` upstream by `cashflow`'s own
//! projection.

use crate::annual::{AnnualReturn, Jurisdiction, TaxLineKey, TaxYear};
use crate::lines;
use cashflow::{CashflowEvent, SocialInsuranceFacet, TaxFacet};
use domain::currency::{CAD, Currency, CurrencyTag, ExchangeRate, USD};
use domain::id::MemberId;
use std::collections::BTreeMap;
use std::marker::PhantomData;

/// Add `amount` to the return's tally of what `member` received of `facet`,
/// which the proved engine reads (`crate::engine`).
fn tally<C: CurrencyTag>(
    entry: &mut AnnualReturn<C>,
    member: MemberId,
    facet: TaxFacet,
    amount: rust_decimal::Decimal,
) {
    let slot = entry
        .line_items
        .entry(crate::engine::facet_key(member, facet))
        .or_insert_with(Currency::<C>::zero);
    *slot = Currency::<C>::new(slot.amount() + amount);
}

#[derive(Debug, Clone)]
pub struct TaxReturnProjection<C: CurrencyTag> {
    jurisdiction: Jurisdiction,
    /// ADR 0045 §3: CA returns are per-individual, so a CA projection is
    /// scoped to one member via `new_for_member`. The US return is
    /// MFJ-joint and uses `new` (member `None`), folding all members.
    member: Option<MemberId>,
    returns: BTreeMap<TaxYear, AnnualReturn<C>>,
    /// Source nominal net, separately by individual even on aggregate diagnostic
    /// projections. The ITA §39(1.1) allowance is not per observation/account.
    currency_gains: BTreeMap<(TaxYear, MemberId), rust_decimal::Decimal>,
    /// CAD→USD rate used at the USD↔CAD seam (bead 1th / ADR 0054).
    /// Defaults to `fx::pinned_cad_usd()` (the v2.0.0 constant) so projections
    /// built without a path rate are byte-identical. A consumer with the
    /// realized `SYNTH_CADUSD` path rate sets it via [`Self::with_fx_rate`],
    /// feeding truer USD↔CAD divergence into the per-jurisdiction returns
    /// and (downstream) the loss banks (ADR 0044/0047). Stored as CAD→USD
    /// (multiply); the USD→CAD entry conversion divides by it — see
    /// `fx::usd_to_cad_at`.
    fx_cad_to_usd_rate: ExchangeRate<CAD, USD>,
    _currency: PhantomData<C>,
}

impl<C: CurrencyTag> TaxReturnProjection<C> {
    pub fn new(jurisdiction: Jurisdiction) -> Self {
        Self {
            jurisdiction,
            member: None,
            returns: BTreeMap::new(),
            currency_gains: BTreeMap::new(),
            fx_cad_to_usd_rate: crate::fx::pinned_cad_usd(),
            _currency: PhantomData,
        }
    }

    /// Construct a projection scoped to a single member (ADR 0045 §3,
    /// per-individual CA returns). `observe` folds only events whose
    /// `member` matches.
    pub fn new_for_member(jurisdiction: Jurisdiction, member: MemberId) -> Self {
        Self {
            jurisdiction,
            member: Some(member),
            returns: BTreeMap::new(),
            currency_gains: BTreeMap::new(),
            fx_cad_to_usd_rate: crate::fx::pinned_cad_usd(),
            _currency: PhantomData,
        }
    }

    /// Set the CAD→USD FX rate used at the USD↔CAD seam (bead 1th). `rate`
    /// is CAD→USD (multiply), e.g. `fx::cad_to_usd_rate_from_level(level)`
    /// from the path's `SYNTH_CADUSD` level. Builder style; default (unset)
    /// is the pinned constant. Setting it to `pinned_cad_usd()` reproduces the
    /// v2.0.0 numbers exactly.
    pub fn with_fx_rate(mut self, rate: ExchangeRate<CAD, USD>) -> Self {
        self.fx_cad_to_usd_rate = rate;
        self
    }

    /// In-place form of [`Self::with_fx_rate`] for a long-lived projection
    /// whose path FX rate is discovered AFTER construction (e.g.
    /// `tax-optimize`'s incremental `SettlementProjectionCache`, which builds
    /// its US/CA projections at `new()` before any path `SYNTH_CADUSD` level is
    /// known, then sets the realized rate on each settlement turn). The rate is
    /// applied at `observe` time (the USD↔CAD entry conversion), so setting it
    /// before the projection observes any event makes it byte-identical to
    /// having constructed it `with_fx_rate(rate)`. `pinned_cad_usd()` reproduces
    /// the default exactly.
    pub fn set_fx_rate(&mut self, rate: ExchangeRate<CAD, USD>) {
        self.fx_cad_to_usd_rate = rate;
    }

    /// Fold one `CashflowEvent` into the per-year return. Income events are
    /// routed to a jurisdiction × `TaxFacet` line key; non-income variants
    /// are dropped here.
    ///
    /// a36 Task 8: `TaxFacet::DeemedDispositionGain` (the last-death gain,
    /// ITA §70(5)) is a CA capital gain but a US **non-event** — IRC §1014
    /// steps the decedent's basis up to fair market value at death, so the
    /// US return ignores it entirely (no Schedule D, no other line).
    pub fn observe(&mut self, event: &CashflowEvent) {
        if let CashflowEvent::TaxYearOpening {
            as_of,
            income,
            tax_paid_usd,
            tax_paid_cad,
            ..
        } = event
        {
            let year = TaxYear(as_of.year());
            let mut earned = rust_decimal::Decimal::ZERO;
            for entry in income {
                if self.member.is_some_and(|member| member != entry.member) {
                    continue;
                }
                // Route through the normal character/SI logic, preserving the
                // independently recorded native return amount on each side.
                let (amount, currency, native) = match self.jurisdiction {
                    Jurisdiction::Us => {
                        (entry.usd, cashflow::CurrencyFacet::Usd, entry.usd.amount())
                    }
                    Jurisdiction::Ca | Jurisdiction::Bc => (
                        Currency::<USD>::new(entry.cad.amount()),
                        cashflow::CurrencyFacet::Cad,
                        entry.cad.amount(),
                    ),
                };
                let mut facets = entry.facets.clone();
                facets.currency = currency;
                facets.path_dependence = cashflow::PathDependenceFacet::Nominal;
                self.observe(&CashflowEvent::IncomeObserved {
                    id: "opening_tax_year".into(),
                    category: "opening_tax_year".into(),
                    member: entry.member,
                    amount,
                    at: *as_of,
                    facets,
                });
                if matches!(
                    entry.facets.tax,
                    TaxFacet::EmploymentSalary | TaxFacet::SelfEmploymentNet
                ) {
                    earned += native;
                }
            }
            let paid = match self.jurisdiction {
                Jurisdiction::Us => tax_paid_usd.amount(),
                _ => tax_paid_cad
                    .iter()
                    .filter(|(member, _)| self.member.is_none_or(|want| want == **member))
                    .map(|(_, paid)| paid.amount())
                    .sum(),
            };
            let entry = self
                .returns
                .entry(year)
                .or_insert_with(|| AnnualReturn::empty(year, self.jurisdiction));
            entry.opening_tax_paid = Currency::<C>::new(entry.opening_tax_paid.amount() + paid);
            entry.opening_earned_income =
                Currency::<C>::new(entry.opening_earned_income.amount() + earned);
            return;
        }
        if let CashflowEvent::IncomeObserved {
            amount,
            at,
            facets,
            member: event_member,
            ..
        } = event
        {
            // ADR 0045 §3: a member-scoped (CA) projection ignores income
            // belonging to other members. The US projection (`None`) folds
            // every member's income (MFJ-joint), unchanged.
            if let Some(want) = self.member {
                if *event_member != want {
                    return;
                }
            }
            // Income paid into an account one country shelters goes on the
            // other's return alone, as its character does
            // (`tax::treatment::as_it_arises`).
            let tax = match facets.tax {
                TaxFacet::InvestmentIncomeUS(income) if self.jurisdiction == Jurisdiction::Us => {
                    income.facet()
                }
                TaxFacet::InvestmentIncomeCA(income) if self.jurisdiction != Jurisdiction::Us => {
                    income.facet()
                }
                TaxFacet::InvestmentIncomeUS(_) | TaxFacet::InvestmentIncomeCA(_) => return,
                tax => tax,
            };
            // ADR 0098 inc4: a `ForeignWithholdingPaid` carry is source-country
            // foreign tax, NOT income. Intercept it before ANY income-line
            // routing: accumulate the (return-currency) amount into the
            // dedicated `foreign_withholding_paid` field — the §901/§904 (US) /
            // §126 (CA) foreign-tax-credit base read at settlement — and stop.
            // It never lands on an income line, so it is never taxed as income.
            if tax == TaxFacet::ForeignWithholdingPaid {
                let year = TaxYear(at.year());
                let amount_dec = match (self.jurisdiction, facets.currency) {
                    (Jurisdiction::Ca | Jurisdiction::Bc, cashflow::CurrencyFacet::Usd) => {
                        crate::fx::usd_to_cad_at(*amount, self.fx_cad_to_usd_rate).amount()
                    }
                    (Jurisdiction::Us, cashflow::CurrencyFacet::Cad) => crate::fx::cad_to_usd_at(
                        Currency::<CAD>::new(amount.amount()),
                        self.fx_cad_to_usd_rate,
                    )
                    .amount(),
                    _ => amount.amount(),
                };
                let entry = self
                    .returns
                    .entry(year)
                    .or_insert_with(|| AnnualReturn::empty(year, self.jurisdiction));
                entry.foreign_withholding_paid =
                    Currency::<C>::new(entry.foreign_withholding_paid.amount() + amount_dec);
                return;
            }
            if (self.jurisdiction == Jurisdiction::Us
                && matches!(
                    tax,
                    TaxFacet::RealizedGainCA | TaxFacet::CurrencyCapitalGainCA
                ))
                || (self.jurisdiction != Jurisdiction::Us
                    && matches!(
                        tax,
                        TaxFacet::RealizedLTCGUS
                            | TaxFacet::RealizedSTCGUS
                            | TaxFacet::CurrencyInvestmentGainUS
                    ))
            {
                return;
            }
            // a36 Task 8: a deemed-disposition gain (ITA §70(5)) is a CA
            // capital gain but a US **non-event** — IRC §1014 steps the
            // decedent's basis up to FMV at death, so the gain never lands
            // on the US return. Drop it before it can populate any US line.
            if matches!(self.jurisdiction, Jurisdiction::Us)
                && tax == TaxFacet::DeemedDispositionGain
            {
                return;
            }
            // ADR 0074 inc5: the mirror — a principal-residence sale gain
            // (net of US §121) is a US capital gain but a CA/BC **non-event**:
            // the §40(2)(b) principal-residence exemption zeroes the entire
            // gain for a single sequential residence, so it never lands on the
            // CA/BC return. Drop it before it can populate any CA/BC line.
            if matches!(self.jurisdiction, Jurisdiction::Ca | Jurisdiction::Bc)
                && tax == TaxFacet::PrincipalResidenceGainUS
            {
                return;
            }
            let year = TaxYear(at.year());
            if tax == TaxFacet::CurrencyInvestmentGainUS {
                assert_eq!(
                    facets.path_dependence,
                    cashflow::PathDependenceFacet::Nominal,
                    "currency gains require nominal tax accounting"
                );
                assert_eq!(
                    facets.currency,
                    cashflow::CurrencyFacet::Usd,
                    "US currency gains require sourced USD amounts"
                );
            }
            if tax == TaxFacet::CurrencyCapitalGainCA {
                // ITA §39(1.1): annual allowance in nominal CAD, never inflated
                // with portfolio purchasing-power units. NominalReturnProjection
                // supplies these units using the observation's source valuation.
                assert_eq!(
                    facets.path_dependence,
                    cashflow::PathDependenceFacet::Nominal,
                    "currency gains require nominal tax accounting"
                );
                assert_eq!(
                    facets.currency,
                    cashflow::CurrencyFacet::Cad,
                    "Canadian currency gains require a sourced CAD observation"
                );
                let net = self
                    .currency_gains
                    .entry((year, *event_member))
                    .or_default();
                let previous = crate::ca::currency::annual_individual_gain(*net);
                *net += amount.amount();
                let change = crate::ca::currency::annual_individual_gain(*net) - previous;
                let entry = self
                    .returns
                    .entry(year)
                    .or_insert_with(|| AnnualReturn::empty(year, self.jurisdiction));
                let slot = entry
                    .line_items
                    .entry(
                        self.jurisdiction
                            .resolve_line_key(TaxFacet::CurrencyCapitalGainCA),
                    )
                    .or_insert_with(Currency::<C>::zero);
                *slot = Currency::<C>::new(slot.amount() + change);
                tally(entry, *event_member, tax, change);
                return;
            }
            // Route (jurisdiction, facet) → form-line key via the
            // per-jurisdiction `TaxFacetResolver` (ADR 0067, `facet.rs`).
            let line_key = self.jurisdiction.resolve_line_key(tax);
            // CurrencyFacet records the native denomination (CAD salary is
            // carried in the generic portfolio-amount wrapper). Convert only
            // foreign-currency income to this return's native currency.
            let amount_dec = match (self.jurisdiction, facets.currency) {
                (Jurisdiction::Ca | Jurisdiction::Bc, cashflow::CurrencyFacet::Usd) => {
                    crate::fx::usd_to_cad_at(*amount, self.fx_cad_to_usd_rate).amount()
                }
                (Jurisdiction::Us, cashflow::CurrencyFacet::Cad) => crate::fx::cad_to_usd_at(
                    Currency::<CAD>::new(amount.amount()),
                    self.fx_cad_to_usd_rate,
                )
                .amount(),
                _ => amount.amount(),
            };
            let entry = self
                .returns
                .entry(year)
                .or_insert_with(|| AnnualReturn::empty(year, self.jurisdiction));
            let slot = entry
                .line_items
                .entry(line_key)
                .or_insert_with(Currency::<C>::zero);
            // `Currency<C>` is `Copy` only when `C: Copy`; accumulate via the
            // `Decimal` amount to keep the fold over the bare `CurrencyTag`
            // bound.
            *slot = Currency::<C>::new(slot.amount() + amount_dec);
            tally(entry, *event_member, tax, amount_dec);

            // ADR 0098 inc4: the two withholding-bearing foreign-dividend legs
            // also accumulate their gross into `foreign_source_income` — the
            // isolated foreign-source slice the mixed dividend lines cannot
            // recover (US line 3a/3b carry domestic + Canadian dividends too).
            // It is the §904/§126 FTC-limitation numerator read at settlement.
            if matches!(
                tax,
                TaxFacet::ForeignDividendQualified | TaxFacet::ForeignDividendWithheld
            ) {
                entry.foreign_source_income =
                    Currency::<C>::new(entry.foreign_source_income.amount() + amount_dec);
            }

            // 9zk.61: route the social-insurance regime to per-member CPP/EI
            // contribution-base line items. Bases are CA-only (CA-resident
            // household); the US side (FICA / SE) is handled off the income
            // line. The base is the same (CAD-converted) income amount; the
            // CPP/EI module (Task 3) applies exemptions/caps downstream.
            if matches!(self.jurisdiction, Jurisdiction::Ca) {
                for base_key in ca_contribution_base_keys(facets.social_insurance) {
                    let slot = entry
                        .line_items
                        .entry(TaxLineKey::from(*base_key))
                        .or_insert_with(Currency::<C>::zero);
                    *slot = Currency::<C>::new(slot.amount() + amount_dec);
                }
            }
        }
        // ExpenseObserved doesn't move taxable income at this layer; drop it
        // here. The other 8 variants (Planned + Recurring*) are stream
        // descriptors handled upstream by cashflow's RealizedProjection.
    }

    pub fn return_for_year(&self, year: TaxYear) -> AnnualReturn<C> {
        self.returns
            .get(&year)
            .cloned()
            .unwrap_or_else(|| AnnualReturn::empty(year, self.jurisdiction))
    }
}

/// CA CPP/EI contribution-base line key(s) for a social-insurance regime
/// (9zk.61). The amount accumulated onto each is the (CAD-converted) income;
/// `tax::ca::cpp_ei` (Task 3) applies the basic exemption / YMPE-YAMPE caps /
/// CPP2 tier when reading these bases in `settle.rs` (Task 4).
///
/// - `CaCppSelfEmployed` → `ca_cpp_se_base` (CPP both halves).
/// - `CaCppEiEmployee` → `ca_cpp_employee_base` AND `ca_ei_base`.
/// - `UsFica` / `UsSelfEmployment` / `None` → no CA base (US payroll tax is
///   handled off the CA income-tax return; non-payroll income has no regime).
fn ca_contribution_base_keys(regime: SocialInsuranceFacet) -> &'static [&'static str] {
    match regime {
        SocialInsuranceFacet::CaCppSelfEmployed => &[lines::CA_CPP_SE_BASE],
        SocialInsuranceFacet::CaCppEiEmployee => &[lines::CA_CPP_EMPLOYEE_BASE, lines::CA_EI_BASE],
        SocialInsuranceFacet::UsFica
        | SocialInsuranceFacet::UsSelfEmployment
        | SocialInsuranceFacet::None => &[],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::event::{TaxJurisdiction, TaxYear as CfTaxYear};
    use domain::currency::{CAD, Currency, USD};
    use domain::time::Date;
    use rust_decimal::Decimal;

    #[test]
    fn cad_income_and_opening_ledger_keep_native_return_amounts() {
        let member = MemberId::from_path_local(0, 0);
        let facets = cashflow::FacetBag {
            category: cashflow::CategoryFacet::Income,
            path_dependence: cashflow::PathDependenceFacet::Independent,
            tax: TaxFacet::EmploymentSalary,
            social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
            currency: cashflow::CurrencyFacet::Cad,
        };
        let date = Date::from_ymd(2026, 9, 4).unwrap();
        let salary = CashflowEvent::IncomeObserved {
            id: "salary".into(),
            category: "salary".into(),
            member,
            amount: Currency::<USD>::new(Decimal::from(100_000)),
            at: date,
            facets: facets.clone(),
        };
        let opening = CashflowEvent::TaxYearOpening {
            as_of: date,
            income: vec![cashflow::event::OpeningTaxIncome {
                member,
                usd: Currency::new(Decimal::from(75_000)),
                cad: Currency::new(Decimal::from(100_000)),
                facets,
            }],
            tax_paid_usd: Currency::new(Decimal::from(10_000)),
            tax_paid_cad: BTreeMap::from([(member, Currency::new(Decimal::from(20_000)))]),
            provenance: "synthetic fixture".into(),
        };
        for rate in [Decimal::new(5, 1), Decimal::new(8, 1)] {
            let rate =
                ExchangeRate::<CAD, USD>::new(rate, domain::time::Timestamp::from_date(date));
            let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(rate);
            let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member)
                .with_fx_rate(rate);
            us.observe(&salary);
            ca.observe(&salary);
            assert_eq!(
                us.return_for_year(TaxYear(2026))
                    .line(lines::US_1040_LINE_1A)
                    .amount(),
                Decimal::from(100_000) * rate.rate()
            );
            assert_eq!(
                ca.return_for_year(TaxYear(2026))
                    .line(lines::CA_T1_LINE_10100)
                    .amount(),
                Decimal::from(100_000)
            );
            us.observe(&opening);
            ca.observe(&opening);
            let us = us.return_for_year(TaxYear(2026));
            let ca = ca.return_for_year(TaxYear(2026));
            assert_eq!(us.opening_earned_income.amount(), Decimal::from(75_000));
            assert_eq!(ca.opening_earned_income.amount(), Decimal::from(100_000));
            assert_eq!(us.opening_tax_paid.amount(), Decimal::from(10_000));
            assert_eq!(ca.opening_tax_paid.amount(), Decimal::from(20_000));
            assert_eq!(
                ca.line(lines::CA_CPP_EMPLOYEE_BASE).amount(),
                Decimal::from(200_000)
            );
        }
    }

    /// A `CashflowEvent::TaxPaid` settles an already-computed liability
    /// (ADR 0042). Folding it as taxable income would double-count next
    /// year, so `TaxReturnProjection` must ignore it entirely.
    #[test]
    fn tax_paid_does_not_move_taxable_income() {
        let mut p = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        let ev = CashflowEvent::TaxPaid {
            jurisdiction: TaxJurisdiction::Us,
            year: CfTaxYear(2026),
            amount: Currency::<USD>::new(rust_decimal::Decimal::new(25_000, 0)),
            paid_at: Date::from_ymd(2026, 12, 1).unwrap(),
        };
        p.observe(&ev);
        let r = p.return_for_year(TaxYear(2026));
        assert!(
            r.line_items.is_empty(),
            "TaxPaid must not populate any tax line item; got {:?}",
            r.line_items
        );
    }

    /// ADR 0045 §2: a USD-source income event must be reported in the
    /// return's currency. The CA (and BC) return reports worldwide income
    /// in CAD, so a USD amount converts USD→CAD (`/ pinned_cad_usd()`) at
    /// entry; the US return stores the raw USD amount.
    #[test]
    fn ca_projection_converts_usd_income_to_cad() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let usd_amount = Decimal::new(80_000, 0);
        let make = || CashflowEvent::IncomeObserved {
            id: "test_income".into(),
            category: "income".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(usd_amount),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::EmploymentSalary,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        // CA return: USD→CAD at entry (CAD amount is larger than USD).
        let mut ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
        ca.observe(&make());
        let ca_line = ca
            .return_for_year(TaxYear(2026))
            .line_items
            .get("ca_t1_line_10100")
            .expect("CA salary line populated")
            .amount();
        let expected_cad = crate::fx::usd_to_cad(Currency::<USD>::new(usd_amount)).amount();
        assert!(
            (ca_line - expected_cad).abs() < Decimal::new(1, 2),
            "CA line should be USD/0.73 = {expected_cad}, got {ca_line}"
        );
        assert!(
            ca_line > usd_amount,
            "CAD-converted amount {ca_line} must exceed raw USD {usd_amount}"
        );

        // US return: raw USD, no conversion.
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        us.observe(&make());
        let us_line = us
            .return_for_year(TaxYear(2026))
            .line_items
            .get("us_1040_line_1a")
            .expect("US salary line populated")
            .amount();
        assert_eq!(us_line, usd_amount, "US line stores raw USD");
    }

    /// bead 1th / ADR 0054: a CA projection built with an explicit path FX
    /// rate converts USD income → CAD at that rate, not the pinned 0.73.
    /// `with_fx_rate(pinned_cad_usd())` reproduces the default exactly.
    #[test]
    fn ca_projection_uses_path_fx_rate_when_set() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let usd_amount = Decimal::new(100_000, 0);
        let make = || CashflowEvent::IncomeObserved {
            id: "inc".into(),
            category: "income".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(usd_amount),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::EmploymentSalary,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        let ca_line = |proj: &mut TaxReturnProjection<CAD>| {
            proj.observe(&make());
            proj.return_for_year(TaxYear(2026))
                .line_items
                .get("ca_t1_line_10100")
                .expect("CA salary line")
                .amount()
        };

        // Path level 1.40 → CAD→USD rate ≈ 0.714 → USD→CAD divides by 0.714 →
        // 100_000 / 0.714 ≈ 140_000 CAD (vs pinned 100_000/0.73 ≈ 136_986).
        let rate_140 = crate::fx::cad_to_usd_rate_from_level(Decimal::new(140, 2));
        let mut ca_path = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca).with_fx_rate(rate_140);
        let path_cad = ca_line(&mut ca_path);

        let mut ca_pinned = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca)
            .with_fx_rate(crate::fx::pinned_cad_usd());
        let pinned_cad = ca_line(&mut ca_pinned);

        // Weaker CAD (level 1.40) → more CAD per USD → a LARGER CAD line.
        assert!(
            path_cad > pinned_cad,
            "path level 1.40 must yield more CAD than pinned: path={path_cad} pinned={pinned_cad}"
        );

        // Byte-identity: with_fx_rate(PINNED) == the default constructor.
        let mut ca_default = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
        let default_cad = ca_line(&mut ca_default);
        assert_eq!(pinned_cad, default_cad);
    }

    /// 9zk.57: the deferred-account distribution facets land on the right
    /// form lines. Traditional IRA → US 1040 line 4b (taxable IRA dist) +
    /// CA T1 line 11500 (foreign pension, treaty-mediated). 401(k) → US line
    /// 5b (pensions/annuities) + CA line 11500. HSA qualified distribution →
    /// tax-free on both returns (the only HSA case the sim produces; the
    /// non-qualified + 20% penalty path is deferred).
    #[test]
    fn deferred_account_distributions_land_on_correct_lines() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
        use domain::id::MemberId;

        let amount = Decimal::new(50_000, 0);
        let observe_us = |facet: cashflow::TaxFacet| {
            let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
            us.observe(&CashflowEvent::IncomeObserved {
                id: "dist".into(),
                category: "income".into(),
                member: MemberId::new(),
                amount: Currency::<USD>::new(amount),
                at: Date::from_ymd(2026, 12, 31).unwrap(),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: facet,
                    social_insurance: SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            });
            us.return_for_year(TaxYear(2026)).line_items
        };

        let ira_us = observe_us(cashflow::TaxFacet::TraditionalIraDistribution);
        assert_eq!(
            ira_us.get("us_1040_line_4b").copied(),
            Some(Currency::<USD>::new(amount)),
            "Traditional IRA distribution → US 1040 line 4b (ordinary)"
        );

        let p401k_us = observe_us(cashflow::TaxFacet::Plan401kDistribution);
        assert_eq!(
            p401k_us.get("us_1040_line_5b").copied(),
            Some(Currency::<USD>::new(amount)),
            "401(k) distribution → US 1040 line 5b (ordinary)"
        );

        let hsa_us = observe_us(cashflow::TaxFacet::HsaDistribution);
        assert_eq!(
            hsa_us.get("us_1040_tax_free").copied(),
            Some(Currency::<USD>::new(amount)),
            "qualified HSA distribution → US tax-free line"
        );

        // CA side: both pre-tax US retirement distributions are foreign
        // pension income on line 11500; the qualified HSA distribution is
        // tax-free.
        let observe_ca = |facet: cashflow::TaxFacet| {
            let mut ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
            ca.observe(&CashflowEvent::IncomeObserved {
                id: "dist".into(),
                category: "income".into(),
                member: MemberId::new(),
                amount: Currency::<USD>::new(amount),
                at: Date::from_ymd(2026, 12, 31).unwrap(),
                facets: FacetBag {
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    tax: facet,
                    social_insurance: SocialInsuranceFacet::None,
                    currency: cashflow::CurrencyFacet::Usd,
                },
            });
            ca.return_for_year(TaxYear(2026)).line_items
        };

        assert!(
            observe_ca(cashflow::TaxFacet::TraditionalIraDistribution)
                .contains_key("ca_t1_line_11500"),
            "Traditional IRA distribution → CA T1 line 11500 (foreign pension)"
        );
        assert!(
            observe_ca(cashflow::TaxFacet::Plan401kDistribution).contains_key("ca_t1_line_11500"),
            "401(k) distribution → CA T1 line 11500 (foreign pension)"
        );
        assert!(
            observe_ca(cashflow::TaxFacet::HsaDistribution).contains_key("ca_t1_tax_free"),
            "qualified HSA distribution → CA tax-free line"
        );
    }

    /// 9zk.61: an income event carrying `social_insurance =
    /// CaCppSelfEmployed` accumulates its (CAD-converted) amount onto the
    /// per-member CA projection's `ca_cpp_se_base` contribution-base line,
    /// in addition to the ordinary income line.
    #[test]
    fn ca_cpp_self_employed_lands_on_se_contribution_base() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
        use domain::id::MemberId;

        let example_primary = MemberId::new();
        let usd = Decimal::new(45_000, 0);
        let ev = CashflowEvent::IncomeObserved {
            id: "se_income".into(),
            category: "income".into(),
            member: example_primary,
            amount: Currency::<USD>::new(usd),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::SelfEmploymentNet,
                social_insurance: SocialInsuranceFacet::CaCppSelfEmployed,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, example_primary);
        ca.observe(&ev);
        let r = ca.return_for_year(TaxYear(2026));
        let expected_cad = crate::fx::usd_to_cad(Currency::<USD>::new(usd)).amount();
        let base = r
            .line_items
            .get("ca_cpp_se_base")
            .expect("ca_cpp_se_base line populated")
            .amount();
        assert_eq!(base, expected_cad, "SE contribution base = CAD income");
        assert!(
            !r.line_items.contains_key("ca_cpp_employee_base"),
            "employee base must not be present for SE income"
        );
        assert!(!r.line_items.contains_key("ca_ei_base"), "no EI for SE");
    }

    /// 9zk.61: `CaCppEiEmployee` accumulates onto BOTH the
    /// `ca_cpp_employee_base` and `ca_ei_base` lines.
    #[test]
    fn ca_cpp_ei_employee_lands_on_employee_and_ei_bases() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
        use domain::id::MemberId;

        let example_partner = MemberId::new();
        let usd = Decimal::new(64_000, 0);
        let ev = CashflowEvent::IncomeObserved {
            id: "t4_income".into(),
            category: "income".into(),
            member: example_partner,
            amount: Currency::<USD>::new(usd),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::EmploymentSalary,
                social_insurance: SocialInsuranceFacet::CaCppEiEmployee,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, example_partner);
        ca.observe(&ev);
        let r = ca.return_for_year(TaxYear(2026));
        let expected_cad = crate::fx::usd_to_cad(Currency::<USD>::new(usd)).amount();
        let cpp = r
            .line_items
            .get("ca_cpp_employee_base")
            .expect("ca_cpp_employee_base populated")
            .amount();
        let ei = r
            .line_items
            .get("ca_ei_base")
            .expect("ca_ei_base populated")
            .amount();
        assert_eq!(cpp, expected_cad, "employee CPP base = CAD income");
        assert_eq!(ei, expected_cad, "EI base = CAD income");
        assert!(
            !r.line_items.contains_key("ca_cpp_se_base"),
            "no SE base for an employee"
        );
    }

    /// 9zk.61: `UsFica` and `None` regimes contribute no CA social-insurance
    /// base (FICA is employer-withheld off the income-tax return; non-payroll
    /// income has no regime).
    #[test]
    fn us_fica_and_none_add_no_ca_contribution_base() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet};
        use domain::id::MemberId;

        let member = MemberId::new();
        let mk = |si: SocialInsuranceFacet| CashflowEvent::IncomeObserved {
            id: "income".into(),
            category: "income".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(90_000, 0)),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::EmploymentSalary,
                social_insurance: si,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        for si in [SocialInsuranceFacet::UsFica, SocialInsuranceFacet::None] {
            let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
            ca.observe(&mk(si));
            let r = ca.return_for_year(TaxYear(2026));
            assert!(
                !r.line_items.contains_key("ca_cpp_se_base"),
                "{si:?}: no SE base"
            );
            assert!(
                !r.line_items.contains_key("ca_cpp_employee_base"),
                "{si:?}: no employee base"
            );
            assert!(
                !r.line_items.contains_key("ca_ei_base"),
                "{si:?}: no EI base"
            );
        }
    }

    /// a36 Task 8 (IRC §1014 step-up): a deemed-disposition gain at the last
    /// death is a CA capital gain (→ `ca_t1_line_12700`, exactly like
    /// `TaxFacet::LTCG`) but a US **non-event** — the decedent's basis is
    /// stepped up to FMV, so no US line is populated.
    #[test]
    fn independent_native_gains_retain_currency_and_never_cross_returns() {
        use cashflow::{
            CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet,
            TaxFacet,
        };
        let member = domain::id::MemberId::new();
        let lines = [
            (TaxFacet::RealizedLTCGUS, CurrencyFacet::Usd, -1000),
            (TaxFacet::RealizedGainCA, CurrencyFacet::Cad, 3500),
        ];
        for fx in [Decimal::new(5, 1), Decimal::ONE] {
            let rate = domain::currency::ExchangeRate::new(
                fx,
                domain::time::Timestamp::from_date(Date::from_ymd(2026, 9, 4).unwrap()),
            );
            let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(rate);
            let mut ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca).with_fx_rate(rate);
            for (tax, currency, value) in lines {
                let event = CashflowEvent::IncomeObserved {
                    id: "independent_gain".into(),
                    category: "capital_gains".into(),
                    member,
                    amount: Currency::<USD>::new(Decimal::from(value)),
                    at: Date::from_ymd(2026, 9, 4).unwrap(),
                    facets: FacetBag {
                        category: CategoryFacet::Income,
                        path_dependence: PathDependenceFacet::Independent,
                        tax,
                        social_insurance: SocialInsuranceFacet::None,
                        currency,
                    },
                };
                us.observe(&event);
                ca.observe(&event);
            }
            let u = us.return_for_year(TaxYear(2026));
            let c = ca.return_for_year(TaxYear(2026));
            assert_eq!(u.form_lines().count(), 1);
            assert_eq!(c.form_lines().count(), 1);
            assert_eq!(
                u.line_items["us_1040_sch_d_long_term"].amount(),
                Decimal::from(-1000)
            );
            assert_eq!(
                c.line_items["ca_t1_line_12700"].amount(),
                Decimal::from(3500)
            );
        }
    }

    #[test]
    fn deemed_disposition_gain_is_ca_capital_gain_us_stepped_up() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let member = MemberId::new();
        let usd = Decimal::new(1_500_000, 0);
        let mk = || CashflowEvent::IncomeObserved {
            id: "deemed_disposition".into(),
            category: "capital_gains".into(),
            member,
            amount: Currency::<USD>::new(usd),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::DeemedDispositionGain,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        // CA: lands on the capital-gains line, exactly like LTCG.
        let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
        ca.observe(&mk());
        let ca_r = ca.return_for_year(TaxYear(2026));
        let expected_cad = crate::fx::usd_to_cad(Currency::<USD>::new(usd)).amount();
        let ca_line = ca_r
            .line_items
            .get("ca_t1_line_12700")
            .expect("CA cap-gains line populated for deemed disposition")
            .amount();
        assert_eq!(ca_line, expected_cad, "CA deemed gain = LTCG treatment");

        // US: IRC §1014 step-up → NOT a taxable event. No US line, in
        // particular not the Schedule D long-term line.
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        us.observe(&mk());
        let us_r = us.return_for_year(TaxYear(2026));
        assert!(
            !us_r.line_items.contains_key("us_1040_sch_d_long_term"),
            "deemed disposition must not hit US Schedule D (step-up); got {:?}",
            us_r.line_items
        );
        assert!(
            us_r.line_items.is_empty(),
            "deemed disposition is a US non-event; no US line at all, got {:?}",
            us_r.line_items
        );
    }

    /// ADR 0074 inc5 — the mirror of the deemed disposition: a
    /// principal-residence sale gain (net of US §121) is a US long-term capital
    /// gain (→ `us_1040_sch_d_long_term`, exactly like `TaxFacet::LTCG`) but a
    /// CA/BC **non-event** — the §40(2)(b) principal-residence exemption zeroes
    /// the gain, so no CA line is populated.
    #[test]
    fn principal_residence_gain_is_us_ltcg_ca_exempt() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let member = MemberId::new();
        let usd = Decimal::new(600_000, 0);
        let mk = || CashflowEvent::IncomeObserved {
            id: "principal_residence_sale".into(),
            category: "capital_gains".into(),
            member,
            amount: Currency::<USD>::new(usd),
            at: Date::from_ymd(2050, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::PrincipalResidenceGainUS,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        // US: lands on the Schedule D long-term line, exactly like LTCG.
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        us.observe(&mk());
        let us_r = us.return_for_year(TaxYear(2050));
        let us_line = us_r
            .line_items
            .get("us_1040_sch_d_long_term")
            .expect("US Schedule D long-term line populated for the §121 gain")
            .amount();
        assert_eq!(us_line, usd, "US §121 gain = LTCG treatment");

        // CA: PRE §40(2)(b) → NOT a taxable event. No CA line at all, in
        // particular not the capital-gains line.
        let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
        ca.observe(&mk());
        let ca_r = ca.return_for_year(TaxYear(2050));
        assert!(
            !ca_r.line_items.contains_key("ca_t1_line_12700"),
            "principal-residence gain must not hit the CA cap-gains line (PRE); got {:?}",
            ca_r.line_items
        );
        assert!(
            ca_r.line_items.is_empty(),
            "principal-residence gain is a CA non-event; no CA line at all, got {:?}",
            ca_r.line_items
        );
    }

    /// ADR 0045 §3: CA returns are per-individual. A member-scoped
    /// projection must only fold income events for its own member;
    /// another member's income is filtered out before accumulation.
    #[test]
    fn member_scoped_projection_only_observes_its_member() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let example_primary = MemberId::new();
        let example_partner = MemberId::new();

        let example_primary_usd = Decimal::new(80_000, 0);
        let example_partner_usd = Decimal::new(50_000, 0);

        let income_for = |member: MemberId, amount: Decimal| CashflowEvent::IncomeObserved {
            id: "test_income".into(),
            category: "income".into(),
            member,
            amount: Currency::<USD>::new(amount),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: cashflow::TaxFacet::EmploymentSalary,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        // CA projection scoped to example_primary only.
        let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, example_primary);
        ca.observe(&income_for(example_primary, example_primary_usd));
        ca.observe(&income_for(example_partner, example_partner_usd));

        let line = ca
            .return_for_year(TaxYear(2026))
            .line_items
            .get("ca_t1_line_10100")
            .expect("CA salary line populated")
            .amount();

        // Only example_primary's income (USD→CAD) should be present; example_partner's filtered.
        let expected_cad =
            crate::fx::usd_to_cad(Currency::<USD>::new(example_primary_usd)).amount();
        assert!(
            (line - expected_cad).abs() < Decimal::new(1, 2),
            "CA line should equal example_primary's CAD income {expected_cad} only, got {line}"
        );
    }

    /// Income paid into an account only one country taxes goes on that
    /// country's return alone, with its own character: a TFSA's foreign
    /// dividend and its withholding on the US return, a 529 plan's on
    /// Canada's (`tax::treatment::as_it_arises`).
    #[test]
    fn income_taxed_by_one_country_is_on_its_return_alone() {
        use cashflow::{CategoryFacet, FacetBag, InvestmentIncome, PathDependenceFacet, TaxFacet};
        use domain::id::MemberId;

        let member = MemberId::new();
        let mk = |facet: TaxFacet, amount: i64| CashflowEvent::IncomeObserved {
            id: "fd".into(),
            category: "dividends".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::TaxObservation,
                path_dependence: PathDependenceFacet::Independent,
                tax: facet,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        let parity = ExchangeRate::<CAD, USD>::new(
            Decimal::ONE,
            domain::time::Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
        );
        let observe = |events: &[CashflowEvent]| {
            let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us).with_fx_rate(parity);
            let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member)
                .with_fx_rate(parity);
            for event in events {
                us.observe(event);
                ca.observe(event);
            }
            (
                us.return_for_year(TaxYear(2026)),
                ca.return_for_year(TaxYear(2026)),
            )
        };
        let tfsa = [
            mk(
                TaxFacet::InvestmentIncomeUS(InvestmentIncome::ForeignDividendQualified),
                1_000,
            ),
            mk(
                TaxFacet::InvestmentIncomeUS(InvestmentIncome::ForeignWithholdingPaid),
                150,
            ),
        ];
        let (us, ca) = observe(&tfsa);
        assert_eq!(
            us.line(crate::lines::US_1040_LINE_3A).amount(),
            Decimal::new(1_000, 0)
        );
        assert_eq!(us.foreign_source_income.amount(), Decimal::new(1_000, 0));
        assert_eq!(us.foreign_withholding_paid.amount(), Decimal::new(150, 0));
        assert!(ca.line_items.is_empty());
        assert_eq!(ca.foreign_withholding_paid.amount(), Decimal::ZERO);

        let plan529 = [mk(
            TaxFacet::InvestmentIncomeCA(InvestmentIncome::OrdinaryInterest),
            400,
        )];
        let (us, ca) = observe(&plan529);
        assert!(us.line_items.is_empty());
        assert_eq!(
            ca.line(crate::lines::CA_T1_LINE_12100).amount(),
            Decimal::new(400, 0)
        );
    }

    /// ADR 0098 inc4: a `ForeignWithholdingPaid` carry is intercepted into the
    /// dedicated `foreign_withholding_paid` field (never an income line), and
    /// the two withholding-bearing foreign-dividend legs accumulate their gross
    /// into `foreign_source_income` — the §904/§126 FTC-limitation inputs the
    /// settlement reads.
    #[test]
    fn foreign_withholding_and_source_income_accumulate_us() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let member = MemberId::new();
        let mk = |facet: cashflow::TaxFacet, amount: i64| CashflowEvent::IncomeObserved {
            id: "fd".into(),
            category: "dividends".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: facet,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        us.observe(&mk(cashflow::TaxFacet::ForeignDividendQualified, 10_000));
        us.observe(&mk(cashflow::TaxFacet::ForeignDividendWithheld, 5_000));
        us.observe(&mk(cashflow::TaxFacet::ForeignWithholdingPaid, 2_250));
        let r = us.return_for_year(TaxYear(2026));

        // Source income = the two gross foreign legs; withholding = the carry.
        assert_eq!(r.foreign_source_income.amount(), Decimal::new(15_000, 0));
        assert_eq!(r.foreign_withholding_paid.amount(), Decimal::new(2_250, 0));
        // The withholding carry NEVER lands on an income line (it is not income).
        assert!(!r.line_items.contains_key("us_form_1116_foreign_tax_paid"));
        // The gross legs DO land on their dividend lines (qualified→3a, ord→3b),
        // unchanged from inc3.
        assert_eq!(r.line("us_1040_line_3a").amount(), Decimal::new(10_000, 0));
        assert_eq!(
            r.line("us_1040_line_3b_foreign").amount(),
            Decimal::new(5_000, 0)
        );
        // A non-foreign leg moves neither foreign field.
        let mut us2 = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        us2.observe(&mk(cashflow::TaxFacet::QualifiedDividendUS, 9_000));
        us2.observe(&mk(cashflow::TaxFacet::OrdinaryDividendUS, 7_000));
        let r2 = us2.return_for_year(TaxYear(2026));
        assert_eq!(
            r2.line(crate::lines::US_1040_LINE_3B_DOMESTIC).amount(),
            Decimal::new(7_000, 0)
        );
        assert_eq!(
            r2.line(crate::lines::US_1040_LINE_2B).amount(),
            Decimal::ZERO
        );
        assert_eq!(r2.foreign_source_income.amount(), Decimal::ZERO);
        assert_eq!(r2.foreign_withholding_paid.amount(), Decimal::ZERO);
    }

    #[test]
    fn us_fund_capital_cash_is_us_gain_but_canadian_foreign_income() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        let owner = MemberId::new();
        let other = MemberId::new();
        let event = CashflowEvent::IncomeObserved {
            id: "fund_capital_distribution".into(),
            category: "capital_distributions".into(),
            member: owner,
            amount: Currency::<USD>::new(Decimal::new(100, 0)),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::TaxObservation,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::CapitalGainDistributionUS,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };
        let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
        us.observe(&event);
        let r = us.return_for_year(TaxYear(2026));
        assert_eq!(
            r.line(lines::US_1040_SCH_D_LONG_TERM).amount(),
            Decimal::new(100, 0)
        );
        assert_eq!(r.form_lines().count(), 1);
        assert_eq!(r.foreign_source_income.amount(), Decimal::ZERO);
        // The historical level is CAD per USD; the helper returns its inverse.
        // 1 USD = 2 CAD therefore supplies a CAD-to-USD rate of 0.5.
        let fx = crate::fx::cad_to_usd_rate_from_level(Decimal::new(2, 0));
        assert_eq!(fx.rate(), Decimal::new(5, 1));
        let mut ca =
            TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, owner).with_fx_rate(fx);
        ca.observe(&event);
        let r = ca.return_for_year(TaxYear(2026));
        assert_eq!(
            r.line(lines::CA_T1_LINE_12100_FOREIGN).amount(),
            Decimal::new(200, 0)
        );
        assert_eq!(r.form_lines().count(), 1, "no Canadian capital-gain entry");
        let mut wrong_owner = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, other);
        wrong_owner.observe(&event);
        assert!(
            wrong_owner
                .return_for_year(TaxYear(2026))
                .line_items
                .is_empty()
        );
    }

    /// On a CA (CAD) return the withholding carry and foreign-source income
    /// convert USD→CAD at entry, exactly like the foreign-income lines.
    #[test]
    fn foreign_fields_convert_to_cad_on_ca_return() {
        use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet};
        use domain::id::MemberId;

        let member = MemberId::new();
        let mk = |facet: cashflow::TaxFacet, amount: i64| CashflowEvent::IncomeObserved {
            id: "fd".into(),
            category: "dividends".into(),
            member,
            amount: Currency::<USD>::new(Decimal::new(amount, 0)),
            at: Date::from_ymd(2026, 6, 15).unwrap(),
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: facet,
                social_insurance: cashflow::SocialInsuranceFacet::None,
                currency: cashflow::CurrencyFacet::Usd,
            },
        };

        let mut ca = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, member);
        ca.observe(&mk(cashflow::TaxFacet::ForeignDividendWithheld, 8_000));
        ca.observe(&mk(cashflow::TaxFacet::ForeignWithholdingPaid, 1_000));
        let r = ca.return_for_year(TaxYear(2026));

        let src_cad = crate::fx::usd_to_cad(Currency::<USD>::new(Decimal::new(8_000, 0))).amount();
        let wht_cad = crate::fx::usd_to_cad(Currency::<USD>::new(Decimal::new(1_000, 0))).amount();
        assert_eq!(r.foreign_source_income.amount(), src_cad);
        assert_eq!(r.foreign_withholding_paid.amount(), wht_cad);
        // CA foreign income line carries the same converted gross; the
        // withholding carry is NOT on any line.
        assert_eq!(r.line("ca_t1_line_12100_foreign").amount(), src_cad);
        assert!(!r.line_items.contains_key("ca_t2209_foreign_tax_paid"));
    }
}
