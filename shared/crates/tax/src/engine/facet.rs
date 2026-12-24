//! What a sum in a person's year is, for tax. The names are the request's;
//! how the engine reads each is `super::reads`.

use serde::{Deserialize, Serialize};

/// The character of a sum, the same whichever country reads it. Payments enter
/// the engine in this order.
#[allow(clippy::upper_case_acronyms)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum TaxFacet {
    /// Interest: bonds, cash, GICs.
    OrdinaryInterest,
    /// A qualified dividend of a US corporation or fund.
    QualifiedDividendUS,
    /// A Canadian corporation's eligible dividend.
    EligibleDividendCanadian,
    NonEligibleDividendCA,
    /// A third country's dividend that is not qualified in the US.
    ForeignDividendWithheld,
    /// A third country's dividend from a qualified foreign corporation under
    /// IRC §1(h)(11)(C).
    ForeignDividendQualified,
    /// Tax a third country withheld at source on a foreign dividend. Not
    /// income; the engine has no credit for it.
    ForeignWithholdingPaid,
    SelfEmploymentNet,
    EmploymentSalary,
    /// A University of California pension.
    UcrpPension,
    Plan457bDistribution,
    /// Tax-free in both countries, Canada's by treaty Article XVIII(7).
    RothIraDistribution,
    /// A withdrawal from an RRSP or RRIF.
    RrspDistribution,
    TraditionalIraDistribution,
    Plan401kDistribution,
    /// The taxable part of an annuity bought outside a plan. The rest of the
    /// payment is `TaxFree`.
    NonQualifiedAnnuityPayout,
    /// A withdrawal from an HSA for medical expenses, tax-free in both.
    HsaDistribution,
    /// A TFSA's income, which the US taxes as it arises.
    TfsaGrowth,
    /// A gain on property held more than a year.
    LTCG,
    /// A gain on property held a year or less.
    STCG,
    /// The gain ITA §70(5) deems at a death. The US steps the basis up
    /// instead (IRC §1014).
    DeemedDispositionGain,
    /// The gain on a principal residence net of IRC §121's exclusion. Canada
    /// exempts it (ITA §40(2)(b)).
    PrincipalResidenceGainUS,
    /// A return of capital, which reduces cost.
    ROCDistribution,
    /// Original issue discount as it accrues.
    OIDAccrual,
    /// Taxed by neither country.
    TaxFree,
    /// The fair market value of securities given to a charity: the base of the
    /// deduction and the credit. The given gain is taxed by neither country.
    CharitableContribution,
    /// The gain by the lots' US cost, held more than a year.
    RealizedLTCGUS,
    /// The gain by the lots' US cost, held a year or less.
    RealizedSTCGUS,
    /// The gain by Canadian cost and proceeds.
    RealizedGainCA,
    /// A US corporation's or fund's dividend that is not qualified.
    OrdinaryDividendUS,
    /// A US fund's capital gain distribution: a long-term gain in the US and
    /// foreign income in Canada (CRA 9311645).
    CapitalGainDistributionUS,
    /// A gain or loss on foreign currency under ITA §39(1.1), before its C$200
    /// allowance.
    CurrencyCapitalGainCA,
    /// An IRC §988 gain or loss on Canadian cash held for investment.
    CurrencyInvestmentGainUS,
    /// Income in an account the US taxes as it arises and Canada shelters.
    InvestmentIncomeUS(InvestmentIncome),
    /// Income in an account Canada taxes as it arises and the US shelters.
    InvestmentIncomeCA(InvestmentIncome),
}

/// The character of [`TaxFacet::InvestmentIncomeUS`] and
/// [`TaxFacet::InvestmentIncomeCA`]: each is the facet of the same name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum InvestmentIncome {
    OrdinaryInterest,
    OrdinaryDividendUS,
    CapitalGainDistributionUS,
    QualifiedDividendUS,
    EligibleDividendCanadian,
    ForeignDividendQualified,
    ForeignDividendWithheld,
    ForeignWithholdingPaid,
}
