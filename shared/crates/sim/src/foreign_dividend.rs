//! Foreign-dividend emission for the tax-aware `GlobalDeveloped` deck
//! (ADR 0098 inc3).
//!
//! The `MarketSpec::GlobalDeveloped` deck (ADR 0090) emits a cap-weighted total
//! return as `SYNTH_STOCKS` and is scored **pre-tax**. ADR 0098 inc2 decomposed
//! the basket's dividend stream into six *inert* `SYNTH_DIV_*` legs at deck-build
//! time — four cap-weighted dividend yields split by US tax character and two
//! cap-weighted foreign-withholding yields:
//!
//!   - `SYNTH_DIV_US_QUAL`  — US-source qualified dividend yield (line 3a; no WHT)
//!   - `SYNTH_DIV_CA_ELIG`  — Canadian eligible dividend yield (DTC; no WHT)
//!   - `SYNTH_DIV_FGN_QUAL` — foreign **qualified** dividend yield (+ WHT)
//!   - `SYNTH_DIV_FGN_ORD`  — foreign **ordinary** dividend yield (+ WHT)
//!   - `SYNTH_DIV_WHT_QUAL` / `SYNTH_DIV_WHT_ORD` — the source-withholding yields
//!     paired with the two foreign legs.
//!
//! This module turns those per-month **yields** into per-month **dollars** by
//! multiplying them by the current equity-sleeve value `V[m]`. It is a pure,
//! I/O-free function ([`emit`]) producing a [`DividendEmission`] — the dollar
//! decomposition the runner uses to (a) emit four `CashflowEvent::IncomeObserved`
//! taxable-income legs, (b) reduce the equity holding by the GROSS dividend
//! (ADR 0098 §4, no double-count), and (c) credit the NET cash (gross − foreign
//! withholding) to the cash buffer (ADR 0087). The two foreign-withholding
//! figures ride on the emission as the **paired foreign-tax figure** (ADR 0098
//! §3, the role `AssetReturn.foreign_withholding` was scaffolded for); ADR 0098
//! inc4 reads them to populate `foreign_withholding_paid` and claim the treaty
//! FTC. inc3 carries the figure but does NOT yet credit it.
//!
//! GROSS is the taxable income; the NET that reaches the buffer is `gross −
//! withholding` (the withholding is paid to the foreign government at source).
//! With all taxes zero — domestic brackets AND withholding — the dividend is
//! pure reshuffling: GROSS leaves the holding, GROSS arrives as cash, total
//! wealth is conserved (the no-double-count invariant).

use cashflow::TaxFacet;

/// Current dividend taxation, separate from permission to withdraw. A pension
/// dividend stays inside its wrapper; it is not a pension distribution. These
/// are the native model's recognized pension treatments, not evidence of a
/// treaty election or of qualified withdrawal eligibility.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum AccountDividendTax {
    /// Taxed as paid by both countries; the cash may reach the household's
    /// buffer.
    Current,
    /// Taxed as paid by neither, and kept in the wrapper.
    Deferred,
    /// Kept in the wrapper, and taxed as paid by the one country that does
    /// not shelter it (`tax::treatment::as_it_arises`): a TFSA's by the US, a
    /// 529 plan's or an HSA's by Canada.
    OneCountry,
}

impl AccountDividendTax {
    /// Whether some country taxes the income as it is paid.
    pub fn taxed(self) -> bool {
        self != Self::Deferred
    }
}

pub fn account_tax(kind: domain::AccountType) -> Option<AccountDividendTax> {
    use domain::AccountType::*;
    match kind {
        Taxable | CaNonRegistered | Cash => Some(AccountDividendTax::Current),
        TraditionalIra | RothIra | Plan401k | Plan457b | Ucrp | Rrsp => {
            Some(AccountDividendTax::Deferred)
        }
        Tfsa | Hsa | Plan529 { .. } => Some(AccountDividendTax::OneCountry),
        // A cash value needs its own treatment, rather than silently
        // inheriting either taxable brokerage or pension semantics.
        InsuranceCashValue => None,
    }
}

#[derive(Debug, Clone, Copy)]
pub struct AccountDividend {
    pub account: domain::id::AccountId,
    /// All receipt amounts are USD, even for an account holding CAD.
    pub emission: DividendEmission,
    pub tax: AccountDividendTax,
}

/// The six per-month dividend **yields** for one sampled historical month, read
/// from the deck's inert `SYNTH_DIV_*` legs (ADR 0098 inc2). Each `*` field is a
/// fraction-of-equity-value yield; the two `withholding_*` fields are already the
/// cap-and-yield-weighted withholding yields (`Σ w·dy·rate`), NOT a bare rate.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DividendYields {
    /// `SYNTH_DIV_US_QUAL` — US-source qualified dividend yield (no WHT).
    pub us_qualified: f64,
    /// `SYNTH_DIV_CA_ELIG` — Canadian eligible dividend yield (DTC; no WHT).
    pub ca_eligible: f64,
    /// `SYNTH_DIV_FGN_QUAL` — foreign qualified (treaty-eligible) dividend yield.
    pub foreign_qualified: f64,
    /// `SYNTH_DIV_FGN_ORD` — foreign ordinary (treaty-ineligible) dividend yield.
    pub foreign_ordinary: f64,
    /// `SYNTH_DIV_WHT_QUAL` — source withholding yield paired with the qualified
    /// foreign leg (`Σ_{qualified} w·dy·rate`).
    pub withholding_qualified: f64,
    /// `SYNTH_DIV_WHT_ORD` — source withholding yield paired with the ordinary
    /// foreign leg (`Σ_{ordinary} w·dy·rate`).
    pub withholding_ordinary: f64,
}

impl DividendYields {
    /// `true` when no dividend leg has any yield — the deck is not the
    /// `GlobalDeveloped` deck, or a month with no investable cross-section. The
    /// emission path short-circuits, leaving the holding untouched.
    pub fn is_zero(&self) -> bool {
        self.us_qualified == 0.0
            && self.ca_eligible == 0.0
            && self.foreign_qualified == 0.0
            && self.foreign_ordinary == 0.0
    }
}

/// One emitted dividend leg in DOLLARS: its tax character ([`TaxFacet`]), the
/// GROSS dividend (taxable income), and the source withholding paired with it
/// (zero for the two domestic legs).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DividendLeg {
    /// Tax character routed in the tax crate's per-jurisdiction resolver.
    pub facet: TaxFacet,
    /// GROSS dividend in USD — the taxable amount emitted as `IncomeObserved`.
    pub gross: f64,
    /// Source-country foreign tax withheld on this leg (USD). FTC-eligible;
    /// carried for ADR 0098 inc4, not credited in inc3. Zero for the US/CA legs.
    pub withholding: f64,
}

/// The per-month foreign-dividend decomposition in DOLLARS, produced by [`emit`]
/// from [`DividendYields`] × the equity-sleeve value. Carries the four GROSS
/// dividend legs and the two paired foreign-withholding figures — the
/// `AssetReturn.foreign_withholding`-shaped figure ADR 0098 inc4 will credit.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct DividendEmission {
    /// GROSS US-source qualified dividend (USD).
    pub us_qualified: f64,
    /// GROSS Canadian eligible dividend (USD).
    pub ca_eligible: f64,
    /// GROSS foreign qualified dividend (USD).
    pub foreign_qualified: f64,
    /// GROSS foreign ordinary dividend (USD).
    pub foreign_ordinary: f64,
    /// Foreign tax withheld on the qualified foreign leg (USD).
    pub withholding_qualified: f64,
    /// Foreign tax withheld on the ordinary foreign leg (USD).
    pub withholding_ordinary: f64,
}

impl DividendEmission {
    /// Total GROSS dividend across the four legs — the taxable income and the
    /// amount removed from the equity holding (ADR 0098 §4).
    pub fn total_gross(&self) -> f64 {
        self.us_qualified + self.ca_eligible + self.foreign_qualified + self.foreign_ordinary
    }

    /// Total source withholding across the two foreign legs — paid to the
    /// foreign government, FTC-eligible (carried for inc4, not credited here).
    pub fn total_withholding(&self) -> f64 {
        self.withholding_qualified + self.withholding_ordinary
    }

    /// NET cash that reaches the household's buffer: `gross − withholding`.
    pub fn net_cash(&self) -> f64 {
        self.total_gross() - self.total_withholding()
    }

    /// `true` when there is no dividend to emit (every leg zero) — the
    /// non-`GlobalDeveloped` / empty-cross-section short-circuit.
    pub fn is_zero(&self) -> bool {
        self.total_gross() == 0.0
    }

    /// The four GROSS dividend legs with their tax character + paired
    /// withholding, in a fixed order (US, CA, foreign-qualified,
    /// foreign-ordinary). The two domestic legs carry zero withholding.
    pub fn legs(&self) -> [DividendLeg; 4] {
        [
            DividendLeg {
                facet: TaxFacet::QualifiedDividendUS,
                gross: self.us_qualified,
                withholding: 0.0,
            },
            DividendLeg {
                facet: TaxFacet::EligibleDividendCanadian,
                gross: self.ca_eligible,
                withholding: 0.0,
            },
            DividendLeg {
                facet: TaxFacet::ForeignDividendQualified,
                gross: self.foreign_qualified,
                withholding: self.withholding_qualified,
            },
            DividendLeg {
                facet: TaxFacet::ForeignDividendWithheld,
                gross: self.foreign_ordinary,
                withholding: self.withholding_ordinary,
            },
        ]
    }
}

/// Decompose one month's dividend yields into DOLLARS against the current
/// equity-sleeve value `equity_value` (ADR 0098 §2/§4). Each leg's gross is
/// `yield · V`; each withholding is `withholding_yield · V`. A non-positive
/// `equity_value` (a depleted equity sleeve) yields a zero emission. Pure: no
/// I/O, no clocks, no globals.
pub fn emit(yields: &DividendYields, equity_value: f64) -> DividendEmission {
    let v = equity_value.max(0.0);
    DividendEmission {
        us_qualified: yields.us_qualified * v,
        ca_eligible: yields.ca_eligible * v,
        foreign_qualified: yields.foreign_qualified * v,
        foreign_ordinary: yields.foreign_ordinary * v,
        withholding_qualified: yields.withholding_qualified * v,
        withholding_ordinary: yields.withholding_ordinary * v,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn approx(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-12, "expected {b}, got {a}");
    }

    /// A representative month: US 1.5%, CA 2%, foreign-qualified 1%, foreign-
    /// ordinary 0.5%; both foreign legs withheld at the panel-typical 15%.
    fn sample() -> DividendYields {
        DividendYields {
            us_qualified: 0.015,
            ca_eligible: 0.02,
            foreign_qualified: 0.01,
            foreign_ordinary: 0.005,
            withholding_qualified: 0.01 * 0.15,
            withholding_ordinary: 0.005 * 0.15,
        }
    }

    #[test]
    fn emit_multiplies_each_yield_by_equity_value() {
        let v = 1_000_000.0;
        let e = emit(&sample(), v);
        approx(e.us_qualified, 0.015 * v);
        approx(e.ca_eligible, 0.02 * v);
        approx(e.foreign_qualified, 0.01 * v);
        approx(e.foreign_ordinary, 0.005 * v);
        approx(e.withholding_qualified, 0.01 * 0.15 * v);
        approx(e.withholding_ordinary, 0.005 * 0.15 * v);
    }

    #[test]
    fn net_cash_is_gross_minus_withholding() {
        let e = emit(&sample(), 500_000.0);
        approx(e.net_cash(), e.total_gross() - e.total_withholding());
    }

    /// Accounting identity (ADR 0098 §4): per leg, the GROSS the holding loses
    /// equals the NET that reaches cash PLUS the withholding recorded — nothing
    /// is created or lost in the decomposition.
    #[test]
    fn gross_equals_net_plus_withholding_per_leg_and_total() {
        let e = emit(&sample(), 750_000.0);
        // Per foreign leg: gross = (gross − wht) + wht, and wht ≤ gross.
        for leg in e.legs() {
            approx(leg.gross, (leg.gross - leg.withholding) + leg.withholding);
            assert!(
                leg.withholding >= 0.0 && leg.withholding <= leg.gross + 1e-12,
                "withholding {} outside [0, gross {}]",
                leg.withholding,
                leg.gross
            );
        }
        // Total: the four legs sum to total_gross, and net + withholding = gross.
        let leg_sum: f64 = e.legs().iter().map(|l| l.gross).sum();
        approx(leg_sum, e.total_gross());
        approx(e.net_cash() + e.total_withholding(), e.total_gross());
    }

    #[test]
    fn domestic_legs_carry_no_withholding() {
        let e = emit(&sample(), 1.0);
        let legs = e.legs();
        assert_eq!(legs[0].facet, TaxFacet::QualifiedDividendUS);
        assert_eq!(legs[0].withholding, 0.0);
        assert_eq!(legs[1].facet, TaxFacet::EligibleDividendCanadian);
        assert_eq!(legs[1].withholding, 0.0);
    }

    #[test]
    fn foreign_legs_route_to_qualified_and_ordinary_facets() {
        let legs = emit(&sample(), 1.0).legs();
        assert_eq!(legs[2].facet, TaxFacet::ForeignDividendQualified);
        assert_eq!(legs[2].withholding, sample().withholding_qualified);
        assert_eq!(legs[3].facet, TaxFacet::ForeignDividendWithheld);
        assert_eq!(legs[3].withholding, sample().withholding_ordinary);
    }

    #[test]
    fn zero_equity_value_emits_nothing() {
        let e = emit(&sample(), 0.0);
        assert!(e.is_zero());
        approx(e.total_gross(), 0.0);
        approx(e.total_withholding(), 0.0);
    }

    #[test]
    fn negative_equity_value_is_floored_to_zero() {
        let e = emit(&sample(), -123.0);
        assert!(e.is_zero());
    }

    /// A wrapper's dividends are taxed as each country's treatment shelters
    /// it (`tax::treatment`): by both where neither shelters it, by neither
    /// where both do, and by the one that does not shelter a TFSA, a 529
    /// plan or an HSA.
    #[test]
    fn account_tax_follows_each_countrys_shelters() {
        use domain::AccountType::*;
        use tax::treatment::{CANADA, US};
        let plan529 = Plan529 {
            beneficiary: domain::id::MemberId::from_path_local(0, 0),
        };
        for kind in [
            Taxable,
            CaNonRegistered,
            Cash,
            TraditionalIra,
            RothIra,
            Plan401k,
            Plan457b,
            Ucrp,
            Rrsp,
            Tfsa,
            Hsa,
            plan529,
        ] {
            let expected = match (US.shelters(kind), CANADA.shelters(kind)) {
                (false, false) => AccountDividendTax::Current,
                (true, true) => AccountDividendTax::Deferred,
                _ => AccountDividendTax::OneCountry,
            };
            assert_eq!(account_tax(kind), Some(expected), "{kind:?}");
        }
        assert_eq!(account_tax(InsuranceCashValue), None);
    }

    #[test]
    fn zero_yields_is_zero_emission() {
        let zero = DividendYields {
            us_qualified: 0.0,
            ca_eligible: 0.0,
            foreign_qualified: 0.0,
            foreign_ordinary: 0.0,
            withholding_qualified: 0.0,
            withholding_ordinary: 0.0,
        };
        assert!(zero.is_zero());
        assert!(emit(&zero, 1_000_000.0).is_zero());
    }
}
