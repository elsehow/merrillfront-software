//! Authority: US-Canada Treaty Article XXIX(2) — "Miscellaneous Rules".

use tax::treaty::article_xxix::tfsa_taxable_for_us_citizen;

#[test]
fn tfsa_growth_us_taxable_per_savings_clause() {
    // US citizens are subject to US tax on worldwide income (citizenship-
    // based taxation per IRC §1). The savings clause (Article XXIX(2))
    // preserves the US's right to tax its citizens regardless of the
    // treaty's other provisions. So TFSA growth — tax-free in CA per
    // ITA §146.2(7) — remains US-taxable annually for US citizens.
    assert!(tfsa_taxable_for_us_citizen());
}
