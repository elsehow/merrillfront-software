//! The tax character of a cash flow.

use serde::{Deserialize, Serialize};

/// Tax classification character. Jurisdiction-orthogonal: the same fact
/// (e.g. dividend from Apple Inc) carries one TaxFacet variant; bracket
/// treatment per jurisdiction is resolved in the tax crate.
///
/// The taxonomy and per-jurisdiction resolution matrix. New variants land
/// additively as forcing cases emerge.
#[allow(clippy::upper_case_acronyms)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TaxFacet {
    /// Ordinary interest income. Bonds, cash, GICs. Always ordinary
    /// in both US and CA (no preferential rate).
    OrdinaryInterest,
    /// US-source qualified dividend. US: LTCG rate. CA: foreign ordinary.
    QualifiedDividendUS,
    /// Canadian-eligible dividend (from CCPC eligible-dividend pool).
    /// CA: 38% gross-up + DTC. US: foreign ordinary.
    EligibleDividendCanadian,
    /// Canadian non-eligible dividend. CA: smaller gross-up + reduced DTC.
    NonEligibleDividendCA,
    /// Foreign (non-US, non-CA) dividend. Both: ordinary with FTC for
    /// source-country withholding.
    ForeignDividendWithheld,
    /// Foreign (non-US, non-CA) dividend from a **qualified foreign
    /// corporation** under IRC §1(h)(11)(C) — eligible for benefits of a
    /// comprehensive US income-tax treaty (ADR 0098 §3). US: a **qualified**
    /// dividend at LTCG rates (1040 line 3a), NOT ordinary — the distinction
    /// from [`ForeignDividendWithheld`], which routes treaty-ineligible foreign
    /// dividends to ordinary line 3b. CA: foreign income (T1 line 12100),
    /// identical to `ForeignDividendWithheld`. Both legs bear source-country
    /// withholding that is FTC-eligible (the credit is wired in ADR 0098 inc4;
    /// inc3 carries the paired figure but does not yet claim it).
    ForeignDividendQualified,
    /// **Source-country foreign tax withheld** on a foreign dividend
    /// (ADR 0098 inc4) — an administrative carry, NOT income. The
    /// `GlobalDeveloped` foreign-dividend emission (`sim::foreign_dividend`)
    /// withholds tax at source on the two foreign legs; this facet carries the
    /// per-month withheld dollars into the tax projection so it can populate
    /// [`AnnualReturn::foreign_withholding_paid`](../../tax/annual/struct.AnnualReturn.html)
    /// and claim the treaty/§901 foreign tax credit at settlement. The tax
    /// return **intercepts** this facet:
    /// the amount accumulates into the dedicated `foreign_withholding_paid`
    /// field, never onto an income line, so it is never taxed as income. The
    /// per-jurisdiction resolver arm exists only for ADR 0067 totality (the
    /// canonical home line — US Form 1116 / CA T2209 foreign-tax-paid) and is
    /// not reached on the live fold.
    ForeignWithholdingPaid,
    /// Self-employment net income (US Schedule C / CA T2125).
    SelfEmploymentNet,
    /// W-2 salary (US) or T4 employment income (CA).
    EmploymentSalary,
    /// UCRP / UC pension distribution. US-source defined-benefit pension;
    /// CA respects via Treaty Article XVIII.
    UcrpPension,
    /// 457(b) plan distribution. US-deferred until withdrawal.
    Plan457bDistribution,
    /// Roth IRA distribution. US tax-free; CA tax-free via Treaty
    /// Article XVIII(7) if election filed.
    RothIraDistribution,
    /// RRSP / RRIF distribution. CA ordinary; US treaty-deferred via
    /// Form 8891 / Rev Proc 2014-55.
    RrspDistribution,
    /// Traditional IRA distribution. US: fully ordinary income (1040 line 4b).
    /// CA: a US-source foreign pension, taxable on T1 line 11500, treaty-
    /// mediated (Article XVIII) with an FTC for the US tax.
    TraditionalIraDistribution,
    /// 401(k) distribution. US: ordinary income (1040 line 5b, pensions and
    /// annuities). CA: US-source foreign pension on T1 line 11500, treaty-
    /// mediated like `TraditionalIraDistribution`.
    Plan401kDistribution,
    /// Non-qualified SPIA payout — the TAXABLE (non-basis) segment of an
    /// annuity payment (ADR 0062 §2). The runner splits each year's
    /// payout into a return-of-basis segment (`TaxFree`) and this taxable
    /// segment, sized `payment × (1 − exclusion_fraction)` under the single
    /// shared CA prescribed/level interest base (ADR 0062 §3). Routed exactly
    /// like a US-source pension — US 1040 line 5b (ordinary), CA T1 line 11500
    /// (foreign pension), treaty-mediated (Article XVIII) with the Article XXIV
    /// FTC — reusing the `Plan401kDistribution` path verbatim. The US-vs-CA base
    /// divergence, §72(b)(3) early-death deduction, the non-prescribed/accrual CA
    /// option, the §1411 NIIT inclusion, and the Table-V-vs-CPM2014 expected-
    /// return choice are deferred + documented (ADR 0062 §3).
    NonQualifiedAnnuityPayout,
    /// HSA **qualified** medical distribution — tax-free in both
    /// jurisdictions. This is the only HSA case the sim produces today: the
    /// withdrawal path carries no medical-expense intent, and the engine has
    /// no penalty machinery. Non-qualified HSA distributions (ordinary income
    /// plus a 20% pre-65 additional tax, IRC §223(f)(4)) are deferred — they
    /// require a withdrawal-intent signal and the engine's first penalty line.
    HsaDistribution,
    /// TFSA growth realized as US-taxable. Savings clause overrides
    /// Article XVIII for US citizens.
    TfsaGrowth,
    /// Long-term capital gain (US: held > 1 year). CA: 50% inclusion
    /// regardless of holding period (no LTCG/STCG distinction).
    LTCG,
    /// Short-term capital gain (US: held ≤ 1 year). CA: same treatment
    /// as LTCG (always 50% inclusion).
    STCG,
    /// Deemed-disposition capital gain at the last spouse's death
    /// (ITA §70(5)). CA: a capital gain (50% inclusion), exactly like
    /// `LTCG`. US: a **non-event** — IRC §1014 steps the decedent's basis
    /// up to fair market value at death, so the terminal gain is never a
    /// US taxable event (the US projection ignores it).
    DeemedDispositionGain,
    /// Gain on the lifetime sale of a principal residence, NET of the
    /// US §121 exclusion ($500k MFJ) — the exact mirror of
    /// `DeemedDispositionGain` (ADR 0074 inc5). US: a long-term capital
    /// gain (IRC §1(h), Schedule D), exactly like `LTCG`. CA: a **non-event**
    /// — the principal-residence exemption (ITA §40(2)(b)) exempts the entire
    /// gain for a single sequential residence, so it never lands on the CA/BC
    /// return (the CA projection ignores it). The overlay applies the §121
    /// exclusion before emitting, so only the taxable excess reaches here.
    PrincipalResidenceGainUS,
    /// Return-of-capital distribution. US REIT Sec 856; CA mutual-fund
    /// ROC. Reduces cost basis; not taxed currently.
    ROCDistribution,
    /// Original-issue-discount accrual. US Sec 1272; CA accrual basis
    /// for discount bonds.
    OIDAccrual,
    /// Tax-free in both jurisdictions (rare — Roth/TFSA growth resolves
    /// to RothIraDistribution / TfsaGrowth at disposition; this variant
    /// is for genuinely both-tax-free items like municipal bond interest
    /// for a US resident, modeled additively).
    TaxFree,
    /// In-kind charitable contribution of appreciated publicly traded
    /// securities (ADR 0094). Carries the fair market value of the gifted
    /// shares — the deduction/credit base, NOT income. US: itemized § 170
    /// deduction (30%-AGI cap, 5-yr carryover). CA: § 118.1 donation credit
    /// base (15%/29/33% + BC, 75%-net-income cap). The donated gain itself is a
    /// non-event (US § 170 no-gain; CA § 38(a.1) 0% inclusion), realized by NOT
    /// emitting LTCG/STCG at the gift — so this facet only ever carries the FMV
    /// deduction base, never a gain.
    CharitableContribution,
    /// US-only realized gains from native USD lot basis.
    RealizedLTCGUS,
    RealizedSTCGUS,
    /// Canadian realized gain/loss from native CAD cost and sale proceeds.
    RealizedGainCA,
    /// US-source nonqualified ordinary dividend, including a US bond fund's
    /// ordinary dividend. US: ordinary rates on line 3b, without inventing a
    /// foreign-source FTC base. CA: foreign investment income. Appended to
    /// preserve every existing bincode discriminant.
    OrdinaryDividendUS,
    /// Designated long-term capital-gain cash distribution from a US RIC
    /// resident outside Canada. US: Schedule D long-term gain, independently
    /// of the investor's holding period (IRS Topic 404). CA: foreign property
    /// income, not a disposition of the investor's units (CRA 9311645).
    /// Excludes short-term fund gains, return of capital and Form 2439 credits.
    /// Appended so historical event discriminants remain stable.
    CapitalGainDistributionUS,
    /// Signed nominal-CAD qualifying currency gain/loss BEFORE the individual
    /// annual C$200 allowance. Canadian projection nets these per taxpayer and
    /// tax year under ITA §39(1.1); US projection ignores them. The emitter must
    /// establish a realized, eligible capital transaction, not business income
    /// or a mark-to-market fluctuation. Appended for wire compatibility.
    CurrencyCapitalGainCA,
    /// Signed nominal-USD Section 988 gain/loss on admitted investment CAD
    /// bank currency. US ordinary income and investment income; CAD functional
    /// currency is a Canadian non-event. Personal use/exclusions, business cash,
    /// derivatives and currency elections are outside this facet's contract.
    CurrencyInvestmentGainUS,
    /// Investment income paid into an account the US taxes as it arises and
    /// Canada shelters (a TFSA, `tax::treatment`): on the US return alone,
    /// with the character it names. Appended for wire compatibility.
    InvestmentIncomeUS(InvestmentIncome),
    /// Investment income paid into an account Canada taxes as it arises and
    /// the US shelters (a 529 plan, an HSA): on Canada's return alone, with
    /// the character it names. Appended for wire compatibility.
    InvestmentIncomeCA(InvestmentIncome),
}

/// The character of investment income paid into an account, for
/// [`TaxFacet::InvestmentIncomeUS`] and [`TaxFacet::InvestmentIncomeCA`]:
/// each is the [`TaxFacet`] of the same name, and goes on the one country's
/// return as that facet does.
#[allow(clippy::upper_case_acronyms)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum InvestmentIncome {
    OrdinaryInterest,
    OrdinaryDividendUS,
    CapitalGainDistributionUS,
    QualifiedDividendUS,
    EligibleDividendCanadian,
    ForeignDividendQualified,
    ForeignDividendWithheld,
    /// The foreign tax withheld on a foreign dividend: a credit's base, not
    /// income ([`TaxFacet::ForeignWithholdingPaid`]).
    ForeignWithholdingPaid,
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    /// Strategy enumerating all 22 `TaxFacet` variants.
    fn tax_facet_strategy() -> impl Strategy<Value = TaxFacet> {
        prop_oneof![
            Just(TaxFacet::OrdinaryInterest),
            Just(TaxFacet::OrdinaryDividendUS),
            Just(TaxFacet::CapitalGainDistributionUS),
            Just(TaxFacet::QualifiedDividendUS),
            Just(TaxFacet::EligibleDividendCanadian),
            Just(TaxFacet::NonEligibleDividendCA),
            Just(TaxFacet::ForeignDividendWithheld),
            Just(TaxFacet::ForeignDividendQualified),
            Just(TaxFacet::ForeignWithholdingPaid),
            Just(TaxFacet::SelfEmploymentNet),
            Just(TaxFacet::EmploymentSalary),
            Just(TaxFacet::UcrpPension),
            Just(TaxFacet::Plan457bDistribution),
            Just(TaxFacet::RothIraDistribution),
            Just(TaxFacet::RrspDistribution),
            Just(TaxFacet::TraditionalIraDistribution),
            Just(TaxFacet::Plan401kDistribution),
            Just(TaxFacet::NonQualifiedAnnuityPayout),
            Just(TaxFacet::HsaDistribution),
            Just(TaxFacet::TfsaGrowth),
            Just(TaxFacet::LTCG),
            Just(TaxFacet::STCG),
            Just(TaxFacet::RealizedLTCGUS),
            Just(TaxFacet::RealizedSTCGUS),
            Just(TaxFacet::RealizedGainCA),
            Just(TaxFacet::CurrencyCapitalGainCA),
            Just(TaxFacet::CurrencyInvestmentGainUS),
            Just(TaxFacet::DeemedDispositionGain),
            Just(TaxFacet::PrincipalResidenceGainUS),
            Just(TaxFacet::ROCDistribution),
            Just(TaxFacet::OIDAccrual),
            Just(TaxFacet::TaxFree),
            Just(TaxFacet::CharitableContribution),
            Just(TaxFacet::InvestmentIncomeUS(
                InvestmentIncome::QualifiedDividendUS
            )),
            Just(TaxFacet::InvestmentIncomeCA(
                InvestmentIncome::ForeignWithholdingPaid
            )),
        ]
    }

    proptest! {
        #[test]
        fn tax_facet_json_roundtrip(facet in tax_facet_strategy()) {
            let json = serde_json::to_string(&facet).unwrap();
            let back: TaxFacet = serde_json::from_str(&json).unwrap();
            prop_assert_eq!(facet, back);
        }
    }

    #[test]
    fn tax_facet_variants_distinct() {
        // Sanity: every variant has a distinct JSON encoding (no
        // accidental serde-alias overlap).
        let variants = [
            TaxFacet::OrdinaryInterest,
            TaxFacet::OrdinaryDividendUS,
            TaxFacet::CapitalGainDistributionUS,
            TaxFacet::QualifiedDividendUS,
            TaxFacet::EligibleDividendCanadian,
            TaxFacet::NonEligibleDividendCA,
            TaxFacet::ForeignDividendWithheld,
            TaxFacet::ForeignDividendQualified,
            TaxFacet::ForeignWithholdingPaid,
            TaxFacet::SelfEmploymentNet,
            TaxFacet::EmploymentSalary,
            TaxFacet::UcrpPension,
            TaxFacet::Plan457bDistribution,
            TaxFacet::RothIraDistribution,
            TaxFacet::RrspDistribution,
            TaxFacet::TraditionalIraDistribution,
            TaxFacet::Plan401kDistribution,
            TaxFacet::NonQualifiedAnnuityPayout,
            TaxFacet::HsaDistribution,
            TaxFacet::TfsaGrowth,
            TaxFacet::LTCG,
            TaxFacet::STCG,
            TaxFacet::DeemedDispositionGain,
            TaxFacet::PrincipalResidenceGainUS,
            TaxFacet::ROCDistribution,
            TaxFacet::OIDAccrual,
            TaxFacet::TaxFree,
        ];
        let mut encodings: Vec<String> = variants
            .iter()
            .map(|v| serde_json::to_string(v).unwrap())
            .collect();
        encodings.sort();
        let before = encodings.len();
        encodings.dedup();
        assert_eq!(encodings.len(), before, "duplicate JSON encodings");
        assert_eq!(before, 27, "expected 27 distinct tested variants");
    }

    #[test]
    fn adding_domestic_fund_income_preserves_existing_wire_discriminants() {
        for (facet, index) in [
            (TaxFacet::OrdinaryInterest, 0_u32),
            (TaxFacet::QualifiedDividendUS, 1),
            (TaxFacet::RealizedGainCA, 28),
            (TaxFacet::OrdinaryDividendUS, 29),
            (TaxFacet::CapitalGainDistributionUS, 30),
            (TaxFacet::CurrencyCapitalGainCA, 31),
            (TaxFacet::CurrencyInvestmentGainUS, 32),
        ] {
            assert_eq!(bincode::serialize(&facet).unwrap(), index.to_le_bytes());
        }
    }

    /// Income on one country's return alone is appended after every existing
    /// facet.
    #[test]
    fn income_on_one_return_is_appended() {
        for (facet, index) in [
            (
                TaxFacet::InvestmentIncomeUS(InvestmentIncome::OrdinaryInterest),
                33_u32,
            ),
            (
                TaxFacet::InvestmentIncomeCA(InvestmentIncome::OrdinaryInterest),
                34,
            ),
        ] {
            assert_eq!(
                bincode::serialize(&facet).unwrap()[..4],
                index.to_le_bytes()
            );
        }
    }
}
