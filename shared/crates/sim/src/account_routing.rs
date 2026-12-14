//! Account-routing helpers for strategies that have not yet adopted
//! tax-aware withdrawal sequencing.
//!
//! [`proportional_by_balance`] splits a total withdrawal across the open
//! accounts in proportion to their current balance. Used by SPAW, Das DP,
//! and TPAW during the multi-account migration window (v2.0.0 epic
//! merrillfront-3tw, Tasks 15-17); v2.0.0 tax-optimize replaces this with
//! asset-location-aware sequencing.

use crate::portfolio_state::PortfolioState;
use domain::currency::{Currency, USD};
use domain::id::AccountId;
use rust_decimal::Decimal;
use rust_decimal::prelude::{FromPrimitive, ToPrimitive};
use std::collections::{BTreeMap, BTreeSet};

/// How the listed accounts pay a single spending need.
#[derive(Clone, Copy, Debug, Default)]
pub enum FundingMethod {
    #[default]
    Ordered,
    Proportional,
}

/// `Books.fund` and `Books.fundProportional`. Keep the second withdrawal
/// separate when a residual cent comes from an account paid in the first
/// pass. Replay then observes the same sequence of debits as the spec.
pub(crate) fn fund(
    method: FundingMethod,
    mut cash: Vec<(AccountId, u64)>,
    due: u64,
) -> (Vec<(AccountId, u64)>, u64) {
    let mut draws = Vec::new();
    let mut left = due;
    if matches!(method, FundingMethod::Proportional) {
        let total: u128 = cash.iter().map(|(_, b)| u128::from(*b)).sum();
        if total == 0 {
            return (draws, due);
        }
        let paid = u128::from(due).min(total);
        let largest = cash
            .iter()
            .enumerate()
            .max_by_key(|(_, (_, b))| b)
            .unwrap()
            .0;
        for (id, available) in &mut cash {
            let share = (paid * u128::from(*available) / total) as u64;
            if share != 0 {
                draws.push((*id, share));
                *available -= share;
                left -= share;
            }
        }
        // The last maximum moves to the front. Preserve everyone else's order.
        cash[..=largest].rotate_right(1);
    }
    for (id, available) in cash {
        if left == 0 {
            break;
        }
        if available != 0 {
            let amount = available.min(left);
            draws.push((id, amount));
            left -= amount;
        }
    }
    (draws, left)
}

/// A strategy asks for the gross amount, even when pay will cover part
/// of it. Only a fully covered whole-cent request is itself a cash draw.
/// Retain the original weights for fractional valuations or excess need.
fn split_cents(
    balances: &[(AccountId, f64)],
    total: Decimal,
) -> Option<BTreeMap<AccountId, Currency<USD>>> {
    use portfolio::units;
    let due = units::to_cents(total)?;
    let cash: Vec<_> = balances
        .iter()
        .map(|&(id, b)| {
            // Recover only amounts that round-trip as whole cents.
            // Above 2^46 dollars adjacent cents can share an f64.
            let cents = (b * 100.0).round() as u64;
            (b < (1_u64 << 46) as f64 && cents as f64 / 100.0 == b).then_some((id, cents))
        })
        .collect::<Option<_>>()?;
    let (draws, unpaid) = fund(FundingMethod::Proportional, cash, due);
    if unpaid != 0 {
        return None;
    }
    let mut out: BTreeMap<_, _> = balances
        .iter()
        .map(|&(id, _)| (id, Currency::<USD>::zero()))
        .collect();
    for (id, cents) in draws {
        let amount = out.get_mut(&id).unwrap();
        *amount = *amount + Currency::new(units::from_cents(cents));
    }
    Some(out)
}

/// Split `total` across portfolio accounts in proportion to balance.
///
/// Returns an empty map iff `total <= 0` or no accounts have positive
/// balance. Zero-balance accounts are omitted from the output.
///
/// Sum invariant: `sum(values) == total` exactly. For covered whole-cent requests
/// use the same largest-first residual rule as dated cash spending.
pub fn proportional_by_balance(
    portfolio: &PortfolioState,
    total: Currency<USD>,
) -> BTreeMap<AccountId, Currency<USD>> {
    // No exclusions: split across EVERY positive-balance account — genuine `Cash`
    // accounts included (their dollar debit still happens in `fold_accounts`; the
    // step-4a Cash arm correctly emits no taxable realization). This is the shared
    // behavior every non-hedge caller (TPAW / SPAW / Das DP / the runner step-4a
    // fallback) depends on; sa3m §3 confines the FX-hedge bucket exclusion to
    // [`proportional_by_balance_excluding`], called ONLY by the hedge overlay.
    proportional_by_balance_excluding(portfolio, total, &BTreeSet::new())
}

/// Like [`proportional_by_balance`] but EXCLUDES every account in `skip` from the
/// split (sa3m §3). The sole consumer is the FX-hedge overlay, which removes its
/// own CAD-cash bucket — the bucket's draw is the overlay's CAD→CAD first-draw,
/// NOT a sequencer withdrawal, so it must not appear in the realization split. A
/// `Cash` bucket left in would (a) silently absorb a share that emits no step-4a
/// realization (under-funding the realized withdrawal) and (b) weight the other
/// accounts by the bucket's NATIVE face (CAD-face ≠ USD-face at non-parity FX),
/// making the realizing USD account realize a DIFFERENT gain in the CAD arm vs the
/// USD control arm at IDENTICAL FX — the artifact the FX-symmetry fix removes.
///
/// `skip` empty ⇒ identical to [`proportional_by_balance`]. The weighting is by
/// USD numéraire value. Whole-cent USD splits use the cash rule above.
pub fn proportional_by_balance_excluding(
    portfolio: &PortfolioState,
    total: Currency<USD>,
    skip: &BTreeSet<AccountId>,
) -> BTreeMap<AccountId, Currency<USD>> {
    let total_dec = total.amount();
    let total_f64 = total_dec.to_f64().unwrap_or(0.0);
    if total_dec <= Decimal::ZERO {
        return BTreeMap::new();
    }
    let rate = portfolio.cad_to_usd();
    let mut usd_only = true;
    let pos_balance: Vec<(AccountId, f64)> = portfolio
        .accounts()
        .filter(|(id, _)| !skip.contains(*id) && portfolio.can_fund(id))
        .filter_map(|(id, a)| {
            usd_only &= a.currency == domain::currency::CurrencyFacet::Usd;
            let v = a.balance_in_numeraire(rate);
            (v > 0.0).then_some((*id, v))
        })
        .collect();
    if pos_balance.is_empty() {
        return BTreeMap::new();
    }
    if pos_balance.len() > 1
        && usd_only
        && let Some(split) = split_cents(&pos_balance, total_dec)
    {
        return split;
    }
    let total_bal: f64 = pos_balance.iter().map(|(_, b)| b).sum();
    let mut out: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
    let mut allocated = Decimal::ZERO;
    for (id, bal) in &pos_balance {
        let share = (bal / total_bal) * total_f64;
        let dec = Decimal::from_f64(share).unwrap_or(Decimal::ZERO);
        let amount = Currency::new(dec);
        out.insert(*id, amount);
        allocated += dec;
    }
    // Absorb residual into the largest-balance account so sum == total.
    let residual = total_dec - allocated;
    if residual != Decimal::ZERO {
        let largest = pos_balance
            .iter()
            // safe: pos_balance entries are pre-filtered to balance > 0.0
            // above, so both sides are finite — partial_cmp never returns None.
            .max_by(|a, b| {
                a.1.partial_cmp(&b.1)
                    .expect("invariant: balances pre-filtered > 0.0, no NaN")
            })
            .map(|(id, _)| *id)
            .expect("pos_balance non-empty checked above");
        let v = out.get_mut(&largest).expect("largest is in out");
        *v = Currency::new(v.amount() + residual);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::PortfolioState;
    use crate::portfolio_state::test_helpers::single_account_state_with_id;
    use portfolio::{AccountHoldings, Holdings};
    use proptest::prelude::*;

    fn two_account_state(
        id_a: AccountId,
        bal_a: f64,
        id_b: AccountId,
        bal_b: f64,
    ) -> PortfolioState {
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id_a,
            AccountHoldings {
                cash: Currency::from_f64(bal_a),
                lots: Vec::new(),
            },
        );
        per_account.insert(
            id_b,
            AccountHoldings {
                cash: Currency::from_f64(bal_b),
                lots: Vec::new(),
            },
        );
        PortfolioState::from_holdings(&Holdings { per_account })
    }

    #[test]
    fn empty_portfolio_yields_empty_map() {
        let p = PortfolioState::default();
        let out = proportional_by_balance(&p, Currency::new(Decimal::from(1000)));
        assert!(out.is_empty());
    }

    #[test]
    fn nonpositive_total_yields_empty_map() {
        let id = AccountId::new();
        let p = single_account_state_with_id(id, 100_000.0, 0.6);
        let zero = proportional_by_balance(&p, Currency::new(Decimal::ZERO));
        assert!(zero.is_empty());
        let neg = proportional_by_balance(&p, Currency::new(Decimal::from(-100)));
        assert!(neg.is_empty());
    }

    #[test]
    fn single_account_gets_full_amount() {
        let id = AccountId::new();
        let p = single_account_state_with_id(id, 100_000.0, 0.6);
        let total = Currency::new(Decimal::from(5000));
        let out = proportional_by_balance(&p, total);
        assert_eq!(out.len(), 1);
        assert_eq!(out[&id], total);
    }

    #[test]
    fn two_equal_accounts_split_evenly() {
        let id_a = AccountId::new();
        let id_b = AccountId::new();
        let p = two_account_state(id_a, 50_000.0, id_b, 50_000.0);
        let total = Currency::new(Decimal::from(1000));
        let out = proportional_by_balance(&p, total);
        assert_eq!(out.len(), 2);
        // Each should be ~500; sum must equal exactly 1000.
        let sum = out[&id_a].amount() + out[&id_b].amount();
        assert_eq!(sum, Decimal::from(1000));
        // Each side within $1 of $500 (residual absorption tolerance).
        let half = Decimal::from(500);
        let tolerance = Decimal::from(1);
        assert!((out[&id_a].amount() - half).abs() <= tolerance);
        assert!((out[&id_b].amount() - half).abs() <= tolerance);
    }

    proptest! {
        #[test]
        fn sum_equals_total(
            balance_a in 1u64..1_000_000,
            balance_b in 1u64..1_000_000,
            total_amount in 1u64..1_000_000,
        ) {
            let id_a = AccountId::new();
            let id_b = AccountId::new();
            let p = two_account_state(id_a, balance_a as f64, id_b, balance_b as f64);
            let total = Currency::new(Decimal::from(total_amount));
            let out = proportional_by_balance(&p, total);
            let sum: Decimal = out.values().map(|c| c.amount()).sum();
            prop_assert_eq!(sum, Decimal::from(total_amount));
        }

        #[test]
        fn zero_balance_account_gets_zero_or_absent(
            balance_a in 1u64..1_000_000,
            total_amount in 1u64..1_000_000,
        ) {
            let id_a = AccountId::new();
            let id_b = AccountId::new();
            let p = two_account_state(id_a, balance_a as f64, id_b, 0.0);
            let total = Currency::new(Decimal::from(total_amount));
            let out = proportional_by_balance(&p, total);
            // Zero-balance account: either absent, or present with zero.
            match out.get(&id_b) {
                None => {}
                Some(v) => prop_assert_eq!(v.amount(), Decimal::ZERO),
            }
            // The positive-balance account receives the full total.
            prop_assert_eq!(out.get(&id_a).map(|c| c.amount()), Some(Decimal::from(total_amount)));
        }
    }

    // ---- sa3m §3 fix-forward: genuine Cash accounts + the excluding variant ----

    /// Build a two-account portfolio with explicit account types via
    /// `from_holdings_with_accounts` (the only path that threads `AccountType`).
    fn typed_two_account_state(
        id_a: AccountId,
        type_a: domain::account_type::AccountType,
        bal_a: f64,
        id_b: AccountId,
        type_b: domain::account_type::AccountType,
        bal_b: f64,
    ) -> PortfolioState {
        use domain::id::MemberId;
        use domain::tax_attribution::TaxAttribution;
        use portfolio::{Account, AccountHoldings, Holdings};
        use std::collections::BTreeSet;

        let member = MemberId::new();
        let mk_acct = |id: AccountId, at: domain::account_type::AccountType| Account {
            id,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: TaxAttribution::SoleOwner(member),
            account_type: at,
            brokerage: None,
            opened_at: domain::time::Date::from_ymd(2020, 1, 1).unwrap(),
            closed_at: None,
            currency: domain::currency::CurrencyFacet::Usd,
        };
        let mut per_account = BTreeMap::new();
        per_account.insert(
            id_a,
            AccountHoldings {
                cash: Currency::from_f64(bal_a),
                lots: Vec::new(),
            },
        );
        per_account.insert(
            id_b,
            AccountHoldings {
                cash: Currency::from_f64(bal_b),
                lots: Vec::new(),
            },
        );
        let mut accounts_map = BTreeMap::new();
        accounts_map.insert(id_a, mk_acct(id_a, type_a));
        accounts_map.insert(id_b, mk_acct(id_b, type_b));
        PortfolioState::from_holdings_with_accounts(&Holdings { per_account }, &accounts_map)
    }

    /// A genuine `Cash` account IS in the realization split (the fix-forward —
    /// the blanket `account_type == Cash` exclusion wrongly dropped real user cash
    /// accounts; only the FX-hedge bucket should be excluded, via the `_excluding`
    /// variant). The Cash account gets its proportional share.
    #[test]
    fn proportional_by_balance_includes_genuine_cash_account() {
        use domain::account_type::AccountType;
        let taxable = AccountId::new();
        let cash = AccountId::new();
        let p = typed_two_account_state(
            taxable,
            AccountType::Taxable,
            60_000.0,
            cash,
            AccountType::Cash,
            40_000.0,
        );
        let out = proportional_by_balance(&p, Currency::new(Decimal::from(10_000)));
        assert_eq!(out.len(), 2, "both accounts (incl. Cash) are in the split");
        // 40% balance → ~$4,000 to the cash account; sum exactly $10,000.
        let cash_share = out.get(&cash).expect("cash account in split").amount();
        assert!(
            (cash_share - Decimal::from(4_000)).abs() <= Decimal::from(1),
            "cash account gets its ~40% share: {cash_share}"
        );
        let sum: Decimal = out.values().map(|c| c.amount()).sum();
        assert_eq!(sum, Decimal::from(10_000));
    }

    /// The `_excluding` variant drops ONLY the skipped account (the FX-hedge
    /// bucket), keeping every other account — including genuine Cash — in the
    /// split. The dropped account's share redistributes to the rest.
    #[test]
    fn excluding_variant_drops_only_the_skipped_account() {
        use domain::account_type::AccountType;
        let taxable = AccountId::new();
        let bucket = AccountId::new(); // the FX-hedge Cash bucket (skipped by id)
        let p = typed_two_account_state(
            taxable,
            AccountType::Taxable,
            50_000.0,
            bucket,
            AccountType::Cash,
            50_000.0,
        );
        let skip: BTreeSet<_> = std::iter::once(bucket).collect();
        let out =
            proportional_by_balance_excluding(&p, Currency::new(Decimal::from(10_000)), &skip);
        assert_eq!(out.len(), 1, "the skipped bucket is dropped");
        assert!(
            out.contains_key(&taxable),
            "the non-skipped account remains"
        );
        assert!(!out.contains_key(&bucket), "the skipped bucket is absent");
        // The taxable account absorbs the WHOLE total (the bucket's share went away).
        assert_eq!(out[&taxable].amount(), Decimal::from(10_000));
        // Empty skip ⇒ identical to the plain helper (both accounts back in).
        let plain = proportional_by_balance(&p, Currency::new(Decimal::from(10_000)));
        let no_skip = proportional_by_balance_excluding(
            &p,
            Currency::new(Decimal::from(10_000)),
            &BTreeSet::new(),
        );
        assert_eq!(
            plain, no_skip,
            "empty skip == plain proportional_by_balance"
        );
        assert_eq!(no_skip.len(), 2, "empty skip keeps the Cash account in");
    }
}
