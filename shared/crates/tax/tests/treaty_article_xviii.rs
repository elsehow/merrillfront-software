//! Authority: US-Canada Income Tax Treaty Article XVIII.

use tax::treaty::article_xviii::{
    roth_distribution_taxable_in_ca, rrsp_deferred_in_us, us_pension_taxable_in_ca_residence,
};

#[test]
fn roth_with_election_tax_free_in_ca() {
    assert!(!roth_distribution_taxable_in_ca(true));
}

#[test]
fn roth_without_election_taxable_in_ca() {
    assert!(roth_distribution_taxable_in_ca(false));
}

#[test]
fn rrsp_post_2014_automatic_deferral() {
    // Post-Rev-Proc-2014-55, election is automatic.
    assert!(rrsp_deferred_in_us(false, 2026));
    assert!(rrsp_deferred_in_us(false, 2014));
}

#[test]
fn rrsp_pre_2014_requires_election() {
    // Pre-2014: explicit election needed.
    assert!(!rrsp_deferred_in_us(false, 2013));
    assert!(rrsp_deferred_in_us(true, 2013));
}

#[test]
fn us_pension_to_ca_resident_taxable_in_ca() {
    // Article XVIII(1): residence-state taxation. Savings clause (XXIX(2))
    // preserves US's right to ALSO tax its citizens; FTC reconciles.
    assert!(us_pension_taxable_in_ca_residence());
}
