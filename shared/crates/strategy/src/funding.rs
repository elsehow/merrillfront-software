//! Shared premium-funding account pick (mr9h).
//!
//! One picker for every overlay that debits a USD premium from household
//! wealth (annuity purchase, life premium, DI premium): the largest-balance
//! POSITIVELY-FUNDED taxable account, falling back to the largest
//! positively-funded account of any type; deterministic tie-break by
//! `AccountId`. `None` means "nothing can pay" — the insurance lapse
//! counter's signal (g6cc).
//!
//! Exclusions (the mr9h fix):
//! - **Overlay-managed accounts** (`RuntimeAccount::overlay_managed` — today
//!   the FX-hedge CAD/USD cash bucket): an overlay's earmarked sleeve is not
//!   household funding. Pre-mr9h, a depleted-taxable turn could land a DI
//!   premium debit on the bucket — mutating the fixed sleeve the hedge
//!   overlay owns, deep in the depleted disability×FX tail that y1yz
//!   measures. The hedge overlay addresses its own bucket BY ID and is
//!   unaffected by this marker.
//! - **Non-USD native balances**: a premium debit is a USD magnitude
//!   (`apply_exogenous_debit` / the annuity's pre-fold `Trade` proceeds);
//!   subtracting it from a native-CAD balance is a ~unit error (the bucket
//!   was the only such account; the guard also covers future `Cad` accounts
//!   from the 2hvm foundation).
//!
//! Genuine household USD `Cash` accounts remain ELIGIBLE: refusing them
//! would lapse a policy the household can plainly pay for (a pessimistic
//! bias — the mirror image of the g6cc optimistic one).
//!
//! An account the funding policy reserves (`PortfolioState::can_fund`) is
//! never picked: a premium, an annuity purchase or a down payment is a need
//! the policy governs like any other (`PortfolioState::can_pay_premium`).

use domain::account_type::AccountType;
use domain::id::AccountId;
use sim::portfolio_state::{PortfolioState, RuntimeAccount};

fn taxable(t: AccountType) -> bool {
    matches!(t, AccountType::Taxable | AccountType::CaNonRegistered)
}

fn largest(
    portfolio: &PortfolioState,
    pred: impl Fn(&AccountId, &RuntimeAccount) -> bool,
) -> Option<AccountId> {
    portfolio
        .accounts()
        .filter(|(id, a)| pred(id, a))
        .max_by(|(ia, a), (ib, b)| {
            a.balance()
                .partial_cmp(&b.balance())
                .unwrap_or(std::cmp::Ordering::Equal)
                .then(ia.cmp(ib))
        })
        .map(|(id, _)| *id)
}

/// The funding account for a USD premium debit, or `None` when nothing can
/// pay (see module docs for tiers and exclusions).
pub fn premium_funding_account(portfolio: &PortfolioState) -> Option<AccountId> {
    let eligible =
        |id: &AccountId, a: &RuntimeAccount| portfolio.can_pay_premium(id) && a.balance() > 0.0;
    largest(portfolio, |id, a| {
        eligible(id, a) && taxable(a.account_type)
    })
    .or_else(|| largest(portfolio, eligible))
}

/// The deposit account for a proceeds credit (life death benefit): the
/// largest taxable account, then the largest of any type, then ANY account —
/// proceeds must land even into a fully-depleted estate — but NEVER an
/// overlay-managed account (crediting the hedge's earmarked sleeve would
/// mutate a fixed sleeve the overlay owns and, on the CAD arm, add USD
/// magnitude to a native-CAD balance). `None` only when the portfolio has no
/// non-overlay account at all.
pub fn proceeds_deposit_account(portfolio: &PortfolioState) -> Option<AccountId> {
    // Tier semantics preserved from the life policy's `pick_account(_, false)`:
    // taxable REGARDLESS of balance (tax-free proceeds belong in taxable, even
    // a drained one), then any account. Only the overlay exclusion is new.
    let eligible = |_: &AccountId, a: &RuntimeAccount| !a.overlay_managed;
    largest(portfolio, |id, a| {
        eligible(id, a) && taxable(a.account_type)
    })
    .or_else(|| largest(portfolio, eligible))
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::CurrencyFacet;

    fn rate() -> domain::currency::ExchangeRate<domain::currency::CAD, domain::currency::USD> {
        domain::currency::ExchangeRate::new(
            rust_decimal::Decimal::new(8, 1), // 0.80 USD per CAD
            domain::time::Timestamp::from_date(domain::time::Date::from_ymd(2026, 1, 1).unwrap()),
        )
    }

    fn bucket_portfolio(taxable_balance: f64, bucket_usd_in: f64) -> PortfolioState {
        let mut ps = PortfolioState::new(taxable_balance, 0.5);
        // credit_cad_cash_bucket is a NO-OP for the CAD arm without a rate.
        ps.set_cad_to_usd(Some(rate()));
        ps.credit_cad_cash_bucket(AccountId::new(), bucket_usd_in, CurrencyFacet::Cad);
        assert!(
            ps.accounts()
                .any(|(_, a)| a.overlay_managed && a.balance() > 0.0),
            "fixture sanity: the bucket must actually exist and be funded"
        );
        ps
    }

    #[test]
    fn premium_funding_never_picks_the_hedge_bucket() {
        // Depleted taxable + funded bucket: pre-mr9h the any-type-positive
        // tier landed the premium on the bucket (USD magnitude debited from a
        // native-CAD balance, mutating the overlay's fixed sleeve).
        let ps = bucket_portfolio(0.0, 40_000.0);
        assert_eq!(premium_funding_account(&ps), None);
    }

    #[test]
    fn premium_funding_prefers_taxable_over_a_larger_bucket() {
        let ps = bucket_portfolio(10_000.0, 400_000.0);
        let picked = premium_funding_account(&ps).expect("taxable is funded");
        let acct = ps.account(&picked).unwrap();
        assert!(!acct.overlay_managed);
        assert_eq!(acct.account_type, AccountType::Taxable);
    }

    #[test]
    fn usd_control_arm_bucket_is_equally_excluded() {
        // sa3m Part B: the USD control bucket is Cash+Usd — by-currency or
        // by-type filters miss it; the overlay_managed marker must not.
        let mut ps = PortfolioState::new(0.0, 0.5);
        ps.credit_cad_cash_bucket(AccountId::new(), 40_000.0, CurrencyFacet::Usd);
        assert_eq!(
            premium_funding_account(&ps),
            None,
            "arm symmetry: excluding only the CAD bucket would distort CAD−USD"
        );
    }

    #[test]
    fn proceeds_deposit_never_lands_on_the_bucket() {
        // Only the bucket exists: proceeds have nowhere legitimate to land.
        let mut ps = PortfolioState::default();
        ps.set_cad_to_usd(Some(rate()));
        ps.credit_cad_cash_bucket(AccountId::new(), 40_000.0, CurrencyFacet::Cad);
        assert!(ps.accounts().any(|(_, a)| a.overlay_managed));
        assert_eq!(proceeds_deposit_account(&ps), None);
        // A drained taxable still wins over a funded bucket (tax-free
        // proceeds belong in taxable, even an empty one).
        let ps = bucket_portfolio(0.0, 40_000.0);
        let picked = proceeds_deposit_account(&ps).expect("taxable exists");
        assert!(!ps.account(&picked).unwrap().overlay_managed);
    }
}
