//! `TaxAwareSequencer` unit tests — hierarchy ordering + total preservation.
//!
//! Tests exercise the pure helper `rewrite_attribution` (which takes an
//! `(AccountId, f64)` iterator) rather than the trait method `sequence`,
//! because the trait method's `&SimView<'_>` parameter would require
//! standing up an 8-state fixture harness. The trait impl is a thin
//! adapter that calls `attribution_for_fold`, which calls
//! `rewrite_attribution`, so coverage transfers.
//!
//! The dominance proptest mandated by the spec
//! (`after_tax_wealth(TaxAware) ≥ after_tax_wealth(Proportional)` across
//! MC paths) is deferred to a follow-up beads task — it needs a full MC
//! harness reachable from `tax-optimize` integration tests, which is
//! Sub-epic E scope.

use domain::AccountType;
use domain::currency::{Currency, USD};
use domain::id::AccountId;
use rust_decimal::Decimal;
use sim::WithdrawalDecision;
use std::collections::BTreeMap;
use tax_optimize::sequencing::{Sequenced, TaxAwareSequencer};

use test_support::usd;

/// The attribution, when the ranked accounts paid all of it.
fn paid_in_full(sequenced: Sequenced) -> BTreeMap<AccountId, Currency<USD>> {
    assert_eq!(sequenced.unpaid, Currency::zero(), "{sequenced:?}");
    sequenced.attribution
}
/// Build a WithdrawalDecision with the requested total split across
/// `essential` only (flexible + discretionary zero).
fn withdrawal_only_essential(total: i64) -> WithdrawalDecision {
    WithdrawalDecision::new(
        usd(total),
        Currency::<USD>::zero(),
        Currency::<USD>::zero(),
        BTreeMap::new(),
    )
}

#[test]
fn drains_cash_before_any_other_tier() {
    let cash_id = AccountId::new();
    let roth_id = AccountId::new();
    let taxable_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);
    types.insert(roth_id, AccountType::RothIra);
    types.insert(taxable_id, AccountType::Taxable);

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(5_000);

    // $10K cash, $10K taxable, $10K roth. Need $5K.
    let balances = [
        (&cash_id, 10_000.0),
        (&roth_id, 10_000.0),
        (&taxable_id, 10_000.0),
    ];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    // All $5K from cash; taxable + roth untouched.
    assert_eq!(attribution.len(), 1, "only cash drained: {attribution:?}");
    assert_eq!(
        attribution.get(&cash_id).copied(),
        Some(usd(5_000)),
        "cash drained for the full $5K"
    );
}

#[test]
fn drains_taxable_before_roth_when_cash_empty() {
    let taxable_id = AccountId::new();
    let roth_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(taxable_id, AccountType::Taxable);
    types.insert(roth_id, AccountType::RothIra);

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(3_000);

    let balances = [(&taxable_id, 5_000.0), (&roth_id, 10_000.0)];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert_eq!(
        attribution.get(&taxable_id).copied(),
        Some(usd(3_000)),
        "taxable drained first"
    );
    assert!(
        !attribution.contains_key(&roth_id),
        "roth untouched while taxable has balance"
    );
}

#[test]
fn drains_roth_only_when_all_other_tiers_depleted() {
    let cash_id = AccountId::new();
    let taxable_id = AccountId::new();
    let tfsa_id = AccountId::new();
    let rrsp_id = AccountId::new(); // tier 3, deferred
    let roth_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);
    types.insert(taxable_id, AccountType::Taxable);
    types.insert(tfsa_id, AccountType::Tfsa);
    types.insert(rrsp_id, AccountType::Rrsp);
    types.insert(roth_id, AccountType::RothIra);

    let seq = TaxAwareSequencer::new(types);
    // Need $5000; cash $1000, taxable $1000, tfsa $1000, rrsp $1000, roth $10000.
    // Tiers 0-3 yield $4000 total ⇒ $1000 spills into roth.
    let decision = withdrawal_only_essential(5_000);
    let balances = [
        (&cash_id, 1_000.0),
        (&taxable_id, 1_000.0),
        (&tfsa_id, 1_000.0),
        (&rrsp_id, 1_000.0),
        (&roth_id, 10_000.0),
    ];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert_eq!(attribution.get(&cash_id).copied(), Some(usd(1_000)));
    assert_eq!(attribution.get(&taxable_id).copied(), Some(usd(1_000)));
    assert_eq!(attribution.get(&tfsa_id).copied(), Some(usd(1_000)));
    assert_eq!(attribution.get(&rrsp_id).copied(), Some(usd(1_000)));
    assert_eq!(
        attribution.get(&roth_id).copied(),
        Some(usd(1_000)),
        "roth gets the $1K residual"
    );
}

#[test]
fn total_amount_preserved_across_rewrite() {
    let cash_id = AccountId::new();
    let taxable_id = AccountId::new();
    let roth_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);
    types.insert(taxable_id, AccountType::Taxable);
    types.insert(roth_id, AccountType::RothIra);

    let seq = TaxAwareSequencer::new(types);
    let decision = WithdrawalDecision::new(usd(2_000), usd(3_000), usd(1_500), BTreeMap::new());
    let total = decision.total().amount();
    assert_eq!(total, Decimal::new(6_500, 0));

    let balances = [
        (&cash_id, 3_000.0),
        (&taxable_id, 5_000.0),
        (&roth_id, 100.0),
    ];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    let sum: Decimal = attribution.values().map(|c| c.amount()).sum();
    assert_eq!(sum, total, "total amount preserved exactly");
}

#[test]
fn pays_what_the_hierarchy_holds_and_reports_the_rest_unpaid() {
    // Only $500 in covered tiers; asking for $5K ⇒ the cash pays its $500,
    // and $4,500 is reported unpaid, as the spec's `fund` does.
    let cash_id = AccountId::new();
    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(5_000);

    let balances = [(&cash_id, 500.0)];
    assert_eq!(
        seq.rewrite_attribution(&decision, balances.into_iter()),
        Sequenced {
            attribution: BTreeMap::from([(cash_id, usd(500))]),
            unpaid: usd(4_500),
        }
    );
}

#[test]
fn the_fold_is_asked_for_the_rest_only_of_ranked_accounts() {
    // A 529 holding $10K, and a taxable account and a Roth IRA holding $1K
    // each; $3K due. The ranked accounts pay their $2K and $1K is unpaid. The
    // fold is still given the whole $3K, asked of the same two accounts in
    // proportion to what they hold, and never of the 529.
    let beneficiary = domain::id::MemberId::new();
    let plan_529_id = AccountId::new();
    let taxable_id = AccountId::new();
    let roth_id = AccountId::new();
    let types = BTreeMap::from([
        (plan_529_id, AccountType::Plan529 { beneficiary }),
        (taxable_id, AccountType::Taxable),
        (roth_id, AccountType::RothIra),
    ]);
    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(3_000);
    let balances = [
        (&plan_529_id, 10_000.0),
        (&taxable_id, 1_000.0),
        (&roth_id, 1_000.0),
    ];
    let attribution = seq.attribution_for_fold(&decision, balances.into_iter());
    assert_eq!(
        attribution,
        BTreeMap::from([(taxable_id, usd(1_500)), (roth_id, usd(1_500))])
    );

    // When the ranked accounts hold nothing, the first of them in the order
    // is asked for all of it; the 529 still is not.
    let empty = [
        (&plan_529_id, 10_000.0),
        (&taxable_id, 0.0),
        (&roth_id, 0.0),
    ];
    assert_eq!(
        seq.attribution_for_fold(&decision, empty.into_iter()),
        BTreeMap::from([(taxable_id, usd(3_000))])
    );

    // A hierarchy that ranks no account asks the 529 for nothing, so it
    // names no account for the $3K, and the fold reports it unpaid. It used
    // to leave the decision as it was, and the strategy's split drew on the
    // 529.
    let only_529 = TaxAwareSequencer::new(BTreeMap::from([(
        plan_529_id,
        AccountType::Plan529 { beneficiary },
    )]));
    assert_eq!(
        only_529.attribution_for_fold(&decision, [(&plan_529_id, 10_000.0)].into_iter()),
        BTreeMap::from([(plan_529_id, Currency::zero())])
    );
}

#[test]
fn plan_529_excluded_from_hierarchy() {
    let beneficiary = domain::id::MemberId::new();
    let plan_529_id = AccountId::new();
    let cash_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(plan_529_id, AccountType::Plan529 { beneficiary });
    types.insert(cash_id, AccountType::Cash);

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(2_000);

    // 529 has $10K, cash has $2K. 529 must be skipped; cash drained fully.
    let balances = [(&plan_529_id, 10_000.0), (&cash_id, 2_000.0)];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert_eq!(
        attribution.get(&cash_id).copied(),
        Some(usd(2_000)),
        "cash drained"
    );
    assert!(
        !attribution.contains_key(&plan_529_id),
        "529 excluded from hierarchy"
    );
}

#[test]
fn unknown_account_id_skipped() {
    // Account present in portfolio but absent from the AccountType lookup
    // is treated as tier 5 (skipped). This is the conservative default —
    // sequencer doesn't guess tax treatment for unmapped accounts.
    let known_cash_id = AccountId::new();
    let unknown_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(known_cash_id, AccountType::Cash);
    // unknown_id deliberately NOT inserted.

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(500);

    let balances = [(&unknown_id, 10_000.0), (&known_cash_id, 1_000.0)];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert_eq!(attribution.get(&known_cash_id).copied(), Some(usd(500)));
    assert!(!attribution.contains_key(&unknown_id));
}

#[test]
fn zero_total_withdrawal_returns_empty_attribution() {
    let cash_id = AccountId::new();
    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(0);

    let balances = [(&cash_id, 10_000.0)];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));
    assert!(
        attribution.is_empty(),
        "no attribution needed for $0 withdrawal"
    );
}

#[test]
fn insurance_cash_value_drawn_as_deferred_tier_3() {
    // Cash value is deferred-like (tier 3, spec §4): drawn after
    // Cash/Taxable/TFSA but before Roth (tier 4). With cash/taxable/tfsa
    // depleted by the requested total spilling into CV, CV draws while Roth
    // stays untouched.
    let cash_id = AccountId::new();
    let taxable_id = AccountId::new();
    let tfsa_id = AccountId::new();
    let cv_id = AccountId::new(); // tier 3, deferred-like
    let roth_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);
    types.insert(taxable_id, AccountType::Taxable);
    types.insert(tfsa_id, AccountType::Tfsa);
    types.insert(cv_id, AccountType::InsuranceCashValue);
    types.insert(roth_id, AccountType::RothIra);

    let seq = TaxAwareSequencer::new(types);
    // Need $5000; cash $1000, taxable $1000, tfsa $1000, cv $1000, roth $10000.
    // Tiers 0-2 yield $3000; CV (tier 3) yields $1000; $1000 spills into roth.
    let decision = withdrawal_only_essential(5_000);
    let balances = [
        (&cash_id, 1_000.0),
        (&taxable_id, 1_000.0),
        (&tfsa_id, 1_000.0),
        (&cv_id, 1_000.0),
        (&roth_id, 10_000.0),
    ];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert_eq!(attribution.get(&cash_id).copied(), Some(usd(1_000)));
    assert_eq!(attribution.get(&taxable_id).copied(), Some(usd(1_000)));
    assert_eq!(attribution.get(&tfsa_id).copied(), Some(usd(1_000)));
    assert_eq!(
        attribution.get(&cv_id).copied(),
        Some(usd(1_000)),
        "cash value (tier 3) drawn before Roth"
    );
    assert_eq!(
        attribution.get(&roth_id).copied(),
        Some(usd(1_000)),
        "roth (tier 4) gets only the residual after CV"
    );
}

#[test]
fn ca_non_registered_treated_as_taxable_tier_1() {
    // CA non-registered shares tier 1 with US Taxable — both drain before
    // TFSA / deferred / Roth.
    let ca_taxable_id = AccountId::new();
    let roth_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(ca_taxable_id, AccountType::CaNonRegistered);
    types.insert(roth_id, AccountType::RothIra);

    let seq = TaxAwareSequencer::new(types);
    let decision = withdrawal_only_essential(1_500);

    let balances = [(&ca_taxable_id, 5_000.0), (&roth_id, 10_000.0)];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert_eq!(
        attribution.get(&ca_taxable_id).copied(),
        Some(usd(1_500)),
        "CA non-registered drains before Roth"
    );
    assert!(!attribution.contains_key(&roth_id));
}

// ---- y63g: overlay-managed (unknown-id) attribution is PRESERVED ----------

/// Build a WithdrawalDecision with an explicit attribution (sums to total).
fn withdrawal_with_attribution(
    total: i64,
    attribution: BTreeMap<AccountId, Currency<USD>>,
) -> WithdrawalDecision {
    WithdrawalDecision::new(
        usd(total),
        Currency::<USD>::zero(),
        Currency::<USD>::zero(),
        attribution,
    )
}

#[test]
fn unknown_id_attribution_entries_are_preserved_not_clobbered() {
    // y63g: the FX-hedge overlay routes the bucket-covered essential to its
    // path-local bucket account — an id the sequencer's construction-time
    // `account_types` map has never heard of. The rewrite must PRESERVE that
    // entry verbatim and re-sequence only the remainder; pre-fix it rebuilt
    // the whole attribution cash-first whenever tiers 0-4 covered the total,
    // discarding the bucket routing on every funded turn (the covered CAD
    // essential then re-realized US/CA gains once the cash tier dried).
    let cash_id = AccountId::new();
    let taxable_id = AccountId::new();
    let bucket_id = AccountId::new(); // overlay-managed: NOT in account_types

    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);
    types.insert(taxable_id, AccountType::Taxable);
    let seq = TaxAwareSequencer::new(types);

    // 5,000 total: 1,600 bucket-covered + 3,400 uncovered.
    let mut original = BTreeMap::new();
    original.insert(taxable_id, usd(3_400));
    original.insert(bucket_id, usd(1_600));
    let decision = withdrawal_with_attribution(5_000, original);

    let balances = [
        (&cash_id, 10_000.0),
        (&taxable_id, 10_000.0),
        (&bucket_id, 1_600.0),
    ];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    // The bucket entry survives verbatim…
    assert_eq!(
        attribution.get(&bucket_id).copied(),
        Some(usd(1_600)),
        "overlay-managed entry must be preserved: {attribution:?}"
    );
    // …and ONLY the uncovered 3,400 is re-sequenced (cash-first).
    assert_eq!(
        attribution.get(&cash_id).copied(),
        Some(usd(3_400)),
        "only the remainder is sequenced cash-first: {attribution:?}"
    );
    let sum: Decimal = attribution.values().map(|c| c.amount()).sum();
    assert_eq!(sum, usd(5_000).amount(), "attribution still sums to total");
}

#[test]
fn unknown_id_preserved_even_when_remainder_uncoverable() {
    // Tiers 0-4 can't cover the uncovered remainder ⇒ the taxable account
    // pays the $1,000 it holds and $2,400 is reported unpaid. The bucket
    // routing survives either way.
    let taxable_id = AccountId::new();
    let bucket_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(taxable_id, AccountType::Taxable);
    let seq = TaxAwareSequencer::new(types);

    let mut original = BTreeMap::new();
    original.insert(taxable_id, usd(3_400));
    original.insert(bucket_id, usd(1_600));
    let decision = withdrawal_with_attribution(5_000, original);

    // Taxable holds only 1,000 — can't fund the 3,400 remainder.
    let balances = [(&taxable_id, 1_000.0), (&bucket_id, 1_600.0)];
    assert_eq!(
        seq.rewrite_attribution(&decision, balances.into_iter()),
        Sequenced {
            attribution: BTreeMap::from([(taxable_id, usd(1_000)), (bucket_id, usd(1_600))]),
            unpaid: usd(2_400),
        }
    );
    // The fold is asked for the rest of the taxable account alone.
    assert_eq!(
        seq.attribution_for_fold(&decision, balances.into_iter()),
        BTreeMap::from([(taxable_id, usd(3_400)), (bucket_id, usd(1_600))])
    );
}

#[test]
fn known_but_skipped_types_are_still_redistributed_not_preserved() {
    // A KNOWN tier-5 type (529) is deliberately excluded from drainage and
    // its slice redistributed — unlike an UNKNOWN id, which is overlay
    // property. The y63g fix must not change 529 semantics.
    let cash_id = AccountId::new();
    let plan529_id = AccountId::new();

    let mut types = BTreeMap::new();
    types.insert(cash_id, AccountType::Cash);
    types.insert(
        plan529_id,
        AccountType::Plan529 {
            beneficiary: domain::id::MemberId::new(),
        },
    );
    let seq = TaxAwareSequencer::new(types);

    let mut original = BTreeMap::new();
    original.insert(cash_id, usd(3_000));
    original.insert(plan529_id, usd(2_000));
    let decision = withdrawal_with_attribution(5_000, original);

    let balances = [(&cash_id, 10_000.0), (&plan529_id, 10_000.0)];
    let attribution = paid_in_full(seq.rewrite_attribution(&decision, balances.into_iter()));

    assert!(
        !attribution.contains_key(&plan529_id),
        "529 slice is redistributed, not preserved: {attribution:?}"
    );
    assert_eq!(attribution.get(&cash_id).copied(), Some(usd(5_000)));
}
