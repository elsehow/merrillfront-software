//! US-Canada Treaty Article XVIII — Pensions and Annuities.
//! Authority: US-Canada Income Tax Treaty (1980, as amended through 2007
//!            Fifth Protocol).

/// Article XVIII(7) — Roth IRA election preserving CA-tax-free treatment.
/// A Canadian-resident US person filing a timely election with CRA
/// receives CA-tax-free distribution treatment. Without the election,
/// Roth growth is CA-taxable.
pub fn roth_distribution_taxable_in_ca(election_filed: bool) -> bool {
    !election_filed
}

/// RRSP US-side deferral. Pre-2014: requires Form 8891 + annual elections.
/// Post-2014 (IRS Rev Proc 2014-55, effective 2014-09-16): automatic for
/// eligible individuals + eligible plans; Form 8891 retired.
///
/// Authority: US-Canada Treaty Article XVIII(7) — election to defer US
/// tax on undistributed RRSP earnings (read with Rev Proc 2014-55).
///
/// For tax_year ≥ 2014, automatic. For earlier years, the legacy election
/// must have been timely filed.
pub fn rrsp_deferred_in_us(election_filed_or_post_2014: bool, tax_year: i32) -> bool {
    tax_year >= 2014 || election_filed_or_post_2014
}

/// Article XVIII(1) — US-source pension distribution to CA resident.
/// Treaty assigns taxation to residence state, but savings clause
/// (Article XXIX(2)) preserves US right to tax citizens. Net: both
/// jurisdictions tax; FTC (Article XXIV) offsets.
pub fn us_pension_taxable_in_ca_residence() -> bool {
    true
}
