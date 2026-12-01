//! Canonical tax-form line identifiers — the shared vocabulary between the
//! producer side (the `TaxFacet` → line routing in [`crate::facet`] and the
//! CPP/EI contribution-base routing in [`crate::projection`]) and the consumer
//! side (the settlement bracket math in `tax-optimize::settle`).
//!
//! Tax lines remain an open, versioned, jurisdiction-specific vocabulary — a
//! newtype ([`crate::annual::TaxLineKey`]), not an enum (ADR 0065). These
//! constants only NAME the identifiers both sides already agree on, so a typo
//! on either side is a compile error instead of a silently-zero
//! `AnnualReturn::line` read. The string values are the wire form
//! (`line_items` JSON map keys) and must never change.
//!
//! References:
//!   US: IRS Form 1040 + Schedules (Sch A, Sch C, Sch D) + Form 1116
//!   CA: CRA T1 General line numbers per 2026 schedule + T2209

// ---------------------------------------------------------------------------
// US — IRS Form 1040 + schedules
// ---------------------------------------------------------------------------

/// 1040 line 1a — employment wages/salary.
pub const US_1040_LINE_1A: &str = "us_1040_line_1a";
/// 1040 line 2b — taxable (ordinary) interest, incl. OID accrual.
pub const US_1040_LINE_2B: &str = "us_1040_line_2b";
/// 1040 line 3a — qualified dividends (LTCG rates), domestic + qualified
/// foreign (ADR 0098 §3).
pub const US_1040_LINE_3A: &str = "us_1040_line_3a";
/// Ordinary foreign dividends (no US qualified treatment) — the 3b foreign
/// slice.
pub const US_1040_LINE_3B_FOREIGN: &str = "us_1040_line_3b_foreign";
/// US-source nonqualified ordinary dividends, distinct from foreign FTC income.
pub const US_1040_LINE_3B_DOMESTIC: &str = "us_1040_line_3b_domestic";
/// 1040 line 4b — taxable IRA distributions (Traditional IRA).
pub const US_1040_LINE_4B: &str = "us_1040_line_4b";
/// Roth IRA distributions — tax-free (no-op) leg of line 4.
pub const US_1040_LINE_4B_TAX_FREE: &str = "us_1040_line_4b_tax_free";
/// 1040 line 5b — pensions and annuities (401k / 457b / UCRP / RRSP / SPIA
/// taxable segment).
pub const US_1040_LINE_5B: &str = "us_1040_line_5b";
/// 1040 line 8z — TFSA growth, US-taxable under the savings clause
/// (Treaty XXIX(2)).
pub const US_1040_LINE_8Z_TFSA_GROWTH: &str = "us_1040_line_8z_tfsa_growth";
/// Ordinary Section 988 investment currency gain/loss, separately identifiable
/// from dividends/interest and from the capital-loss carryforward ledger.
pub const US_1040_LINE_8Z_CURRENCY: &str = "us_1040_line_8z_currency";
/// Schedule D — net long-term capital gain/loss (signed).
pub const US_1040_SCH_D_LONG_TERM: &str = "us_1040_sch_d_long_term";
/// Schedule D — net short-term capital gain/loss (signed).
pub const US_1040_SCH_D_SHORT_TERM: &str = "us_1040_sch_d_short_term";
/// Schedule C — self-employment net profit.
pub const US_1040_SCH_C_NET_PROFIT: &str = "us_1040_sch_c_net_profit";
/// Schedule A — in-kind charitable contribution FMV base (IRC § 170,
/// ADR 0094). A deduction base, never income.
pub const US_1040_SCH_A_CHARITABLE: &str = "us_1040_sch_a_charitable";
/// Generic tax-free no-op line (qualified HSA distributions, `TaxFree`).
pub const US_1040_TAX_FREE: &str = "us_1040_tax_free";
/// Return-of-capital distribution — a basis reduction, not income.
pub const US_1040_BASIS_REDUCTION: &str = "us_1040_basis_reduction";
/// Form 1116 — foreign tax paid (§901/§904 FTC home line; intercepted into
/// `AnnualReturn::foreign_withholding_paid` on the live fold, ADR 0098 inc4).
pub const US_FORM_1116_FOREIGN_TAX_PAID: &str = "us_form_1116_foreign_tax_paid";

// ---------------------------------------------------------------------------
// CA — CRA T1 General + T2209
// ---------------------------------------------------------------------------

/// T1 line 10100 — employment income.
pub const CA_T1_LINE_10100: &str = "ca_t1_line_10100";
/// T1 line 11500 — other pensions (457b / UCRP / IRA / 401k / SPIA to a CA
/// resident, treaty-mediated).
pub const CA_T1_LINE_11500: &str = "ca_t1_line_11500";
/// T1 line 12000 — eligible Canadian dividends (gross-up + DTC).
pub const CA_T1_LINE_12000: &str = "ca_t1_line_12000";
/// T1 line 12010 — non-eligible Canadian dividends (gross-up + DTC).
pub const CA_T1_LINE_12010: &str = "ca_t1_line_12010";
/// T1 line 12100 — interest and other investment income.
pub const CA_T1_LINE_12100: &str = "ca_t1_line_12100";
/// Foreign (non-Canadian-source) income slice of line 12100.
pub const CA_T1_LINE_12100_FOREIGN: &str = "ca_t1_line_12100_foreign";
/// T1 line 12700 — taxable capital gains (gross; 50% inclusion applied at
/// settlement, ITA §38(a)).
pub const CA_T1_LINE_12700: &str = "ca_t1_line_12700";
/// T1 line 12900 — RRSP distributions.
pub const CA_T1_LINE_12900: &str = "ca_t1_line_12900";
/// T1 line 13500 — self-employment income.
pub const CA_T1_LINE_13500: &str = "ca_t1_line_13500";
/// T1 line 34900 — charitable donations (§ 118.1 credit base, ADR 0094).
pub const CA_T1_LINE_34900: &str = "ca_t1_line_34900";
/// Treaty-exempt distributions (Roth IRA to a CA resident, Article XVIII).
pub const CA_T1_TREATY_EXEMPT: &str = "ca_t1_treaty_exempt";
/// TFSA growth — CA-exempt (ITA §146.2(7)).
pub const CA_T1_TFSA_EXEMPT: &str = "ca_t1_tfsa_exempt";
/// Return-of-capital distribution — an ACB reduction, not income.
pub const CA_T1_ACB_REDUCTION: &str = "ca_t1_acb_reduction";
/// Generic tax-free no-op line (qualified HSA distributions, `TaxFree`).
pub const CA_T1_TAX_FREE: &str = "ca_t1_tax_free";
/// T2209 — federal foreign tax credit paid (§126 FTC home line; intercepted
/// into `AnnualReturn::foreign_withholding_paid` on the live fold).
pub const CA_T2209_FOREIGN_TAX_PAID: &str = "ca_t2209_foreign_tax_paid";

// ---------------------------------------------------------------------------
// CA — CPP/EI contribution bases (9zk.61; routed by the `social_insurance`
// facet in `crate::projection`, read by `tax-optimize::settle::ca_tax_owed`)
// ---------------------------------------------------------------------------

/// Self-employed CPP contribution base (both halves).
pub const CA_CPP_SE_BASE: &str = "ca_cpp_se_base";
/// Employee CPP contribution base (employee half).
pub const CA_CPP_EMPLOYEE_BASE: &str = "ca_cpp_employee_base";
/// Employee EI premium base.
pub const CA_EI_BASE: &str = "ca_ei_base";
