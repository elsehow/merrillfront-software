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

#[cfg(test)]
mod tests {}
