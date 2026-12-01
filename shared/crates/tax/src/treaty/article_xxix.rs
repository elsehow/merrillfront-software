//! US-Canada Treaty Article XXIX(2) — Miscellaneous Rules ("savings clause").
//!
//! Authority: US-Canada Income Tax Treaty (1980, as amended) Article XXIX(2).
//! See also: 26 USC §894(b) (US analogous statute).
//!
//! The savings clause preserves the right of each contracting state to
//! tax its citizens (US) / residents (both) as if the treaty had not
//! entered into force, subject to certain enumerated exceptions in
//! Article XXIX(3). The Article XXIX(3) exception list explicitly does
//! NOT include TFSA treatment, so TFSA growth remains US-taxable for
//! US citizens.

/// TFSA growth is US-taxable annually for US citizens, even those who
/// are Canadian tax residents. CA does not tax TFSA growth (ITA
/// §146.2(7)), but the savings clause prevents the treaty from
/// protecting US citizens from US tax on the same income.
///
/// Practical effect: US citizen + CA-resident with a TFSA must report
/// TFSA growth on US Form 1040, treated as ordinary income. Additional
/// reporting on Forms 3520/3520-A (TFSA is a foreign grantor trust for
/// US tax purposes).
///
/// Article XXIX(2)(a) — savings clause text.
/// Article XXIX(3) — enumerated exceptions; does not include TFSA.
pub fn tfsa_taxable_for_us_citizen() -> bool {
    true
}
