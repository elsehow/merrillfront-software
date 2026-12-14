//! TaxFacet → form-line resolution for the tax crate.
//!
//! The canonical `TaxFacet` enum lives in `crates/cashflow/src/facet.rs`;
//! this module hosts the tax-crate-specific routing: given a `Jurisdiction`
//! and a `TaxFacet`, produce the external form-line identifier
//! ([`TaxLineKey`]) the facet lands on (e.g. `us_1040_line_1a`,
//! `ca_t1_line_10100`).
//!
//! # The resolver pattern (ADR 0067)
//!
//! Routing is the [`TaxFacetResolver`] trait, implemented once per
//! jurisdiction (`impl TaxFacetResolver for Jurisdiction`, dispatched by the
//! enum variant). Adding a jurisdiction is "write one match arm in
//! [`Jurisdiction::resolve_line_key`]" — the per-jurisdiction routing tables
//! live side by side rather than interleaved in one cross-product `match`.
//! `projection.rs` calls [`Jurisdiction::resolve_line_key`] instead of
//! carrying an inline `(Jurisdiction, TaxFacet)` match.
//!
//! References:
//!   US: IRS Form 1040 + Schedules (Sch B, Sch D, Sch C, Sch 1)
//!   CA: CRA T1 General line numbers per 2026 schedule

use crate::annual::{Jurisdiction, TaxLineKey};
use crate::lines;
use cashflow::TaxFacet;

/// Resolve a `TaxFacet` to the external form-line identifier it lands on for
/// a given jurisdiction. Implemented per jurisdiction; [`Jurisdiction`]
/// dispatches by variant in [`Jurisdiction::resolve_line_key`].
pub trait TaxFacetResolver {
    /// The form-line key this facet routes to. Total over every `TaxFacet`
    /// variant — adding a facet is a compile error until every jurisdiction
    /// covers it.
    fn line_key(facet: TaxFacet) -> TaxLineKey;
}

/// US federal routing (IRS Form 1040 + schedules).
pub struct UsResolver;

impl TaxFacetResolver for UsResolver {
    fn line_key(facet: TaxFacet) -> TaxLineKey {
        match facet {
            // US — ordinary income side
            TaxFacet::EmploymentSalary => lines::US_1040_LINE_1A.into(),
            TaxFacet::SelfEmploymentNet => lines::US_1040_SCH_C_NET_PROFIT.into(),
            TaxFacet::OrdinaryInterest => lines::US_1040_LINE_2B.into(),
            TaxFacet::OrdinaryDividendUS => lines::US_1040_LINE_3B_DOMESTIC.into(),
            TaxFacet::UcrpPension => lines::US_1040_LINE_5B.into(),
            TaxFacet::Plan457bDistribution => lines::US_1040_LINE_5B.into(),
            TaxFacet::RothIraDistribution => lines::US_1040_LINE_4B_TAX_FREE.into(),
            TaxFacet::RrspDistribution => lines::US_1040_LINE_5B.into(),
            // Traditional IRA distributions are 1040 line 4b (taxable IRA
            // dist), distinct from the Roth tax-free line; 401(k)
            // distributions are line 5b (pensions and annuities), like the
            // 457(b) / pension family. Both are ordinary income. (9zk.57)
            TaxFacet::TraditionalIraDistribution => lines::US_1040_LINE_4B.into(),
            TaxFacet::Plan401kDistribution => lines::US_1040_LINE_5B.into(),
            // Non-qualified SPIA payout — the taxable (non-basis) segment. US:
            // the exclusion-ratio taxable portion is ordinary income on 1040
            // line 5b (pensions and annuities), exactly like the 401(k)
            // distribution it mirrors (n4fo / ADR 0062 §2). The
            // return-of-basis segment is tagged `TaxFree` upstream (line 4b
            // tax-free no-op), so only the non-basis portion reaches here.
            // §1411 NIIT inclusion of the taxable portion is a documented
            // deferral (ADR 0062 §3).
            TaxFacet::NonQualifiedAnnuityPayout => lines::US_1040_LINE_5B.into(),
            // A qualified HSA distribution (the only HSA case modeled) is
            // tax-free (IRC §223(f)(1)); routes to the no-op tax-free line.
            // (9zk.57)
            TaxFacet::HsaDistribution => lines::US_1040_TAX_FREE.into(),
            // US — preferential rates
            TaxFacet::QualifiedDividendUS => lines::US_1040_LINE_3A.into(),
            TaxFacet::EligibleDividendCanadian => lines::US_1040_LINE_3B_FOREIGN.into(),
            TaxFacet::NonEligibleDividendCA => lines::US_1040_LINE_3B_FOREIGN.into(),
            TaxFacet::ForeignDividendWithheld => lines::US_1040_LINE_3B_FOREIGN.into(),
            // ADR 0098 §3: a foreign dividend from a QUALIFIED foreign
            // corporation (IRC §1(h)(11)(C) treaty test) is a qualified
            // dividend at LTCG rates — 1040 line 3a, exactly like the
            // domestic `QualifiedDividendUS` leg, NOT the ordinary line 3b the
            // treaty-ineligible `ForeignDividendWithheld` routes to. The
            // source-country withholding it bears is FTC-creditable (wired in
            // inc4; the paired figure is carried at emission in inc3).
            TaxFacet::ForeignDividendQualified => lines::US_1040_LINE_3A.into(),
            // ADR 0098 inc4: source-country foreign tax withheld — an
            // administrative carry, not income. `TaxReturnProjection::observe`
            // INTERCEPTS this facet and accumulates the amount into the
            // dedicated `AnnualReturn::foreign_withholding_paid` field (claimed
            // as the §901/§904 foreign tax credit at settlement), so this arm
            // is never reached on the live fold; it exists for ADR 0067
            // totality and names the canonical home line (Form 1116).
            TaxFacet::ForeignWithholdingPaid => lines::US_FORM_1116_FOREIGN_TAX_PAID.into(),
            TaxFacet::LTCG | TaxFacet::RealizedLTCGUS | TaxFacet::CapitalGainDistributionUS => {
                lines::US_1040_SCH_D_LONG_TERM.into()
            }
            TaxFacet::STCG | TaxFacet::RealizedSTCGUS => lines::US_1040_SCH_D_SHORT_TERM.into(),
            // US — principal-residence sale gain net of the §121 exclusion: a
            // long-term capital gain (IRC §1(h)), Schedule D, exactly like
            // `LTCG`. The CA side is the non-event (PRE), filtered in `observe`.
            TaxFacet::PrincipalResidenceGainUS => lines::US_1040_SCH_D_LONG_TERM.into(),
            // US — deemed disposition at death: IRC §1014 basis step-up, so
            // the gain is a US non-event. `observe` drops it before reaching
            // here for the US jurisdiction; this arm exists only for match
            // exhaustiveness.
            TaxFacet::DeemedDispositionGain
            | TaxFacet::RealizedGainCA
            | TaxFacet::CurrencyCapitalGainCA => {
                unreachable!(
                    "DeemedDispositionGain is filtered for US in observe (IRC §1014 step-up)"
                )
            }
            // US — TFSA (savings clause: US-taxable as ordinary, per task 28)
            TaxFacet::TfsaGrowth => lines::US_1040_LINE_8Z_TFSA_GROWTH.into(),
            TaxFacet::CurrencyInvestmentGainUS => lines::US_1040_LINE_8Z_CURRENCY.into(),
            // US — other
            TaxFacet::ROCDistribution => lines::US_1040_BASIS_REDUCTION.into(),
            TaxFacet::OIDAccrual => lines::US_1040_LINE_2B.into(),
            TaxFacet::TaxFree => lines::US_1040_TAX_FREE.into(),
            // In-kind charitable contribution (IRC § 170): Schedule A itemized
            // deduction base, read in `settle::us_tax_owed` (30%-AGI cap, 5-yr
            // carryover), NOT income.
            TaxFacet::CharitableContribution => lines::US_1040_SCH_A_CHARITABLE.into(),
            // Income paid into a TFSA: on the US return as its character is.
            TaxFacet::InvestmentIncomeUS(income) => Self::line_key(income.facet()),
            TaxFacet::InvestmentIncomeCA(_) => {
                unreachable!("Canada's income alone is filtered at US entry")
            }
        }
    }
}

/// CA federal routing (CRA T1 General line numbers).
pub struct CaResolver;

impl TaxFacetResolver for CaResolver {
    fn line_key(facet: TaxFacet) -> TaxLineKey {
        match facet {
            TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS => {
                unreachable!("US-only realization is filtered at CA entry")
            }
            // CA federal — ordinary income side
            TaxFacet::EmploymentSalary => lines::CA_T1_LINE_10100.into(),
            TaxFacet::SelfEmploymentNet => lines::CA_T1_LINE_13500.into(),
            TaxFacet::OrdinaryInterest => lines::CA_T1_LINE_12100.into(),
            TaxFacet::OrdinaryDividendUS | TaxFacet::CapitalGainDistributionUS => {
                lines::CA_T1_LINE_12100_FOREIGN.into()
            }
            TaxFacet::UcrpPension => lines::CA_T1_LINE_11500.into(),
            TaxFacet::Plan457bDistribution => lines::CA_T1_LINE_11500.into(),
            TaxFacet::RothIraDistribution => lines::CA_T1_TREATY_EXEMPT.into(),
            TaxFacet::RrspDistribution => lines::CA_T1_LINE_12900.into(),
            // US-source Traditional IRA / 401(k) distributions are foreign
            // pension income to a CA resident — T1 line 11500 (other
            // pensions), treaty-mediated (Article XVIII) with an FTC for the
            // US tax, like the other foreign-pension distributions. (9zk.57)
            TaxFacet::TraditionalIraDistribution => lines::CA_T1_LINE_11500.into(),
            TaxFacet::Plan401kDistribution => lines::CA_T1_LINE_11500.into(),
            // Non-qualified SPIA payout — the taxable (non-basis) segment. CA:
            // a US-source foreign pension/annuity to a CA resident — T1 line
            // 11500 (other pensions), treaty-mediated (Article XVIII) with the
            // Article XXIV FTC for the US tax, reusing the 401(k) routing
            // verbatim (n4fo / ADR 0062 §2). The taxable base is the single
            // shared CA prescribed/level interest element (ADR 0062 §3); the
            // US-vs-CA base divergence and the non-prescribed/accrual option
            // are documented deferrals.
            TaxFacet::NonQualifiedAnnuityPayout => lines::CA_T1_LINE_11500.into(),
            // A qualified HSA distribution is tax-free; Canada does not
            // recognize the HSA wrapper, but a qualified medical distribution
            // is not income either way. Routes to the no-op tax-free line.
            // (9zk.57)
            TaxFacet::HsaDistribution => lines::CA_T1_TAX_FREE.into(),
            // CA federal — dividends + cap gains
            TaxFacet::QualifiedDividendUS => lines::CA_T1_LINE_12100_FOREIGN.into(),
            TaxFacet::EligibleDividendCanadian => lines::CA_T1_LINE_12000.into(),
            TaxFacet::NonEligibleDividendCA => lines::CA_T1_LINE_12010.into(),
            TaxFacet::ForeignDividendWithheld => lines::CA_T1_LINE_12100_FOREIGN.into(),
            // ADR 0098 §3: to a CA resident a qualified foreign dividend is
            // ordinary foreign income exactly like `ForeignDividendWithheld`
            // — the US-qualified/ordinary distinction is a US-return axis only
            // (CA has no LTCG-rate dividend concept). Same T1 line 12100
            // foreign-income route, FTC-eligible for the source withholding.
            TaxFacet::ForeignDividendQualified => lines::CA_T1_LINE_12100_FOREIGN.into(),
            // ADR 0098 inc4: source-country foreign tax withheld — an
            // administrative carry, not income. `TaxReturnProjection::observe`
            // INTERCEPTS this facet into the dedicated
            // `AnnualReturn::foreign_withholding_paid` field (claimed as the
            // ITA §126 foreign tax credit at settlement), so this arm is never
            // reached on the live fold; it exists for ADR 0067 totality and
            // names the canonical home line (T2209 federal foreign tax credit).
            TaxFacet::ForeignWithholdingPaid => lines::CA_T2209_FOREIGN_TAX_PAID.into(),
            // CA — capital gains: LTCG/STCG and the deemed disposition at
            // death (ITA §70(5)) all flow to the capital-gains line (50%
            // inclusion).
            TaxFacet::LTCG
            | TaxFacet::STCG
            | TaxFacet::DeemedDispositionGain
            | TaxFacet::RealizedGainCA
            | TaxFacet::CurrencyCapitalGainCA => lines::CA_T1_LINE_12700.into(),
            // CA — principal-residence sale gain: a CA **non-event** (the
            // §40(2)(b) principal-residence exemption zeroes the gain for a
            // single sequential residence). `observe` drops it before reaching
            // here for CA/BC; this arm exists only for match exhaustiveness.
            TaxFacet::PrincipalResidenceGainUS | TaxFacet::CurrencyInvestmentGainUS => {
                unreachable!(
                    "PrincipalResidenceGainUS is filtered for CA in observe (PRE §40(2)(b))"
                )
            }
            // CA federal — TFSA: ITA §146.2(7) tax-free
            TaxFacet::TfsaGrowth => lines::CA_T1_TFSA_EXEMPT.into(),
            // CA federal — other
            TaxFacet::ROCDistribution => lines::CA_T1_ACB_REDUCTION.into(),
            TaxFacet::OIDAccrual => lines::CA_T1_LINE_12100.into(),
            TaxFacet::TaxFree => lines::CA_T1_TAX_FREE.into(),
            // In-kind charitable gift of listed securities (ITA § 118.1):
            // donation amount line 34900, read in `settle::ca_tax_owed` as the
            // § 118.1 credit base (75%-net-income cap). The gain is a § 38(a.1)
            // 0%-inclusion non-event (not emitted), so no cap-gains line here.
            TaxFacet::CharitableContribution => lines::CA_T1_LINE_34900.into(),
            // Income paid into a 529 plan or an HSA: on Canada's return as
            // its character is.
            TaxFacet::InvestmentIncomeCA(income) => Self::line_key(income.facet()),
            TaxFacet::InvestmentIncomeUS(_) => {
                unreachable!("the US's income alone is filtered at CA entry")
            }
        }
    }
}

/// BC provincial routing. Uses CA federal taxable as input; line keys are
/// BC428 references. For now, route through the same identifier space as CA
/// federal (BC428 derives from the T1 schedule).
pub struct BcResolver;

impl TaxFacetResolver for BcResolver {
    fn line_key(facet: TaxFacet) -> TaxLineKey {
        TaxLineKey::from(format!("bc428_from_{:?}", facet))
    }
}

impl Jurisdiction {
    /// Resolve a `TaxFacet` to its form-line key for this jurisdiction,
    /// dispatching to the per-jurisdiction [`TaxFacetResolver`] impl
    /// (ADR 0067). This is the single routing entry point used by
    /// `projection.rs`.
    pub fn resolve_line_key(self, facet: TaxFacet) -> TaxLineKey {
        match self {
            Jurisdiction::Us => UsResolver::line_key(facet),
            Jurisdiction::Ca => CaResolver::line_key(facet),
            Jurisdiction::Bc => BcResolver::line_key(facet),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The resolver must reproduce the exact (jurisdiction, facet) → line-key
    /// mapping the previous inline `match` produced. Spot-check a
    /// representative arm per jurisdiction plus the shared-arm cases.
    #[test]
    fn us_routing_matches_known_keys() {
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::EmploymentSalary),
            "us_1040_line_1a".into()
        );
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::TraditionalIraDistribution),
            "us_1040_line_4b".into()
        );
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::Plan401kDistribution),
            "us_1040_line_5b".into()
        );
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::HsaDistribution),
            "us_1040_tax_free".into()
        );
    }

    #[test]
    fn ca_routing_matches_known_keys() {
        assert_eq!(
            Jurisdiction::Ca.resolve_line_key(TaxFacet::EmploymentSalary),
            "ca_t1_line_10100".into()
        );
        // LTCG, STCG, and the deemed disposition all collapse to the single
        // CA capital-gains line.
        for f in [
            TaxFacet::LTCG,
            TaxFacet::STCG,
            TaxFacet::DeemedDispositionGain,
        ] {
            assert_eq!(
                Jurisdiction::Ca.resolve_line_key(f),
                "ca_t1_line_12700".into()
            );
        }
    }

    /// ADR 0098 §3: the new `ForeignDividendQualified` leg routes to the US
    /// qualified-dividend line 3a (LTCG rates) — distinct from the ordinary
    /// line 3b that `ForeignDividendWithheld` takes — and to the SAME CA
    /// foreign-income line 12100 as the ordinary foreign leg (CA has no
    /// qualified-rate axis). BC derives from the CA schedule. One arm per
    /// jurisdiction, compiler-enforced total (ADR 0067).
    #[test]
    fn foreign_dividend_qualified_routes_per_jurisdiction() {
        // US: qualified ⇒ line 3a (LTCG), NOT the ordinary line 3b that the
        // treaty-ineligible foreign leg takes.
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::ForeignDividendQualified),
            "us_1040_line_3a".into()
        );
        assert_ne!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::ForeignDividendQualified),
            Jurisdiction::Us.resolve_line_key(TaxFacet::ForeignDividendWithheld),
            "qualified foreign dividend must not share the ordinary line 3b route"
        );
        // The qualified foreign leg shares the US qualified-dividend line with
        // the domestic qualified leg (both LTCG-rate, line 3a).
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::ForeignDividendQualified),
            Jurisdiction::Us.resolve_line_key(TaxFacet::QualifiedDividendUS),
        );
        // CA: both foreign legs collapse to the same foreign-income line.
        assert_eq!(
            Jurisdiction::Ca.resolve_line_key(TaxFacet::ForeignDividendQualified),
            "ca_t1_line_12100_foreign".into()
        );
        assert_eq!(
            Jurisdiction::Ca.resolve_line_key(TaxFacet::ForeignDividendQualified),
            Jurisdiction::Ca.resolve_line_key(TaxFacet::ForeignDividendWithheld),
        );
        // BC derives its identifier from the facet (total via the derived space).
        assert_eq!(
            Jurisdiction::Bc.resolve_line_key(TaxFacet::ForeignDividendQualified),
            TaxLineKey::from(format!(
                "bc428_from_{:?}",
                TaxFacet::ForeignDividendQualified
            ))
        );
    }

    /// ADR 0098 inc4: the `ForeignWithholdingPaid` carry resolves to each
    /// jurisdiction's canonical foreign-tax-paid home line for ADR 0067
    /// totality (the projection intercepts it before this is reached on the
    /// live fold).
    #[test]
    fn foreign_withholding_paid_routes_to_foreign_tax_credit_lines() {
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::ForeignWithholdingPaid),
            "us_form_1116_foreign_tax_paid".into()
        );
        assert_eq!(
            Jurisdiction::Ca.resolve_line_key(TaxFacet::ForeignWithholdingPaid),
            "ca_t2209_foreign_tax_paid".into()
        );
        assert_eq!(
            Jurisdiction::Bc.resolve_line_key(TaxFacet::ForeignWithholdingPaid),
            TaxLineKey::from(format!("bc428_from_{:?}", TaxFacet::ForeignWithholdingPaid))
        );
    }

    #[test]
    fn bc_routing_uses_derived_identifier_space() {
        assert_eq!(
            Jurisdiction::Bc.resolve_line_key(TaxFacet::EmploymentSalary),
            TaxLineKey::from(format!("bc428_from_{:?}", TaxFacet::EmploymentSalary))
        );
    }

    #[test]
    fn us_fund_ordinary_dividends_are_domestic_us_and_foreign_canadian_income() {
        assert_eq!(
            Jurisdiction::Us.resolve_line_key(TaxFacet::OrdinaryDividendUS),
            lines::US_1040_LINE_3B_DOMESTIC.into()
        );
        assert_eq!(
            Jurisdiction::Ca.resolve_line_key(TaxFacet::OrdinaryDividendUS),
            lines::CA_T1_LINE_12100_FOREIGN.into()
        );
    }

    /// The US deemed-disposition arm is unreachable in production (filtered in
    /// `observe`); resolving it directly must panic, matching the previous
    /// inline `unreachable!`.
    #[test]
    #[should_panic(expected = "IRC §1014 step-up")]
    fn us_deemed_disposition_is_unreachable() {
        let _ = Jurisdiction::Us.resolve_line_key(TaxFacet::DeemedDispositionGain);
    }
}
