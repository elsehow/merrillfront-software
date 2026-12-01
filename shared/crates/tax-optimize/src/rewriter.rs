//! `SequencerRewriter` — adapter from [`WithdrawalSequencer`] to sim's
//! generic [`ActionRewriter`] hook.
//!
//! Intercepts [`Action::Withdrawal`] envelopes between strategy
//! emission and event-log materialization, and rewrites the
//! per-account attribution via the wrapped sequencer. All other
//! action variants pass through unchanged.
//!
//! Sim is deliberately tax-blind (ADR 0034 + arch doc): the
//! [`ActionRewriter`] trait lives in `sim` but knows nothing about
//! tax; `SequencerRewriter` lives here and supplies the tax-aware
//! implementation. The same `WithdrawalSequencer` policy code is
//! therefore reusable from a future non-sim orchestrator (e.g. a
//! real-life broker-execution path that consumes IBKR data instead
//! of MC samples).
//!
//! **Year-to-date returns (merrillfront-fke).** On each
//! [`Action::Withdrawal`] rewrite, the adapter folds the path-so-far's
//! `CashflowEvent`s through [`tax::projection::TaxReturnProjection`] —
//! one projection per jurisdiction (US + CA) — and hands the wrapped
//! sequencer the real, year-to-date [`AnnualReturn`] for the *current
//! turn's* tax year. "Up to the current turn" means every log envelope
//! whose `occurred_at <=` the turn timestamp (via
//! [`events::EventLog::iter_until`]); the turn timestamp comes from the
//! runner's authoritative `now` parameter (the loop variable `t` from
//! `MCRunner::run_path_with_rewriter`) — NOT from `max(occurred_at)`,
//! which would be poisoned by future-dated planned cashflow events
//! in a realistic prior log (merrillfront-4fo). The tax year is derived
//! from that timestamp, never hardcoded.
//!
//! [`crate::sequencing::ProportionalSequencer`] and
//! [`crate::sequencing::TaxAwareSequencer`] don't read [`AnnualReturn`],
//! so their adapter skips that projection altogether. Income-sensitive
//! implementations keep the projection by default; their declared accounting
//! contract must match the units they consume.

use crate::sequencer_cache::SequencerProjectionCache;
use crate::sequencing::WithdrawalSequencer;
use cashflow::codec;
use domain::AccountType;
use domain::currency::{CAD, USD};
use domain::id::AccountId;
use domain::time::Timestamp;
use sim::{Action, ActionRewriter, SimView};
use std::collections::BTreeMap;
pub mod archive;
use tax::annual::{AnnualReturn, Jurisdiction, TaxYear};
use tax::projection::TaxReturnProjection;

/// Adapter: wraps a [`WithdrawalSequencer`] and implements sim's
/// [`ActionRewriter`].
///
/// Construction-time inputs:
/// - `sequencer`: the tax-aware policy implementation.
/// - `account_types`: the per-`AccountId` → [`AccountType`] lookup the
///   sequencer needs to decide drainage order. Stays stable for the
///   lifetime of one simulation path.
pub struct SequencerRewriter<W: WithdrawalSequencer> {
    sequencer: W,
    reserve_pre_fold_trades: bool,
    #[allow(dead_code)]
    account_types: BTreeMap<AccountId, AccountType>,
    /// Optional per-path incremental year-to-date projection cache (vlhy.1).
    /// Absent for balance-only policies, which do not consume these returns.
    /// Replaces the per-withdrawal whole-log re-fold ([`year_to_date_returns`])
    /// with a single incremental cursor advance: each `Action::Withdrawal`
    /// consumes only the log envelopes appended since the previous turn. Fresh
    /// per path (the rewriter is rebuilt per MC seed — see
    /// `score.rs::make_rewriter`), so nothing leaks across paths.
    cache: Option<SequencerProjectionCache>,
}

impl<W: WithdrawalSequencer> SequencerRewriter<W> {
    pub fn new(sequencer: W, account_types: BTreeMap<AccountId, AccountType>) -> Self {
        let cache = sequencer
            .needs_year_to_date_returns()
            .then(SequencerProjectionCache::new);
        Self {
            sequencer,
            reserve_pre_fold_trades: false,
            account_types,
            cache,
        }
    }

    /// Sequence consumption against balances remaining after this turn's
    /// product purchases. Opt-in for the fixed-plan capacity experiment;
    /// existing strategy families keep their current execution convention.
    pub fn with_trade_reservations(mut self) -> Self {
        self.reserve_pre_fold_trades = true;
        self
    }

    /// Borrow the wrapped sequencer. Lets callers (and tests) inspect the
    /// policy after a rewrite — e.g. a spy sequencer that recorded the
    /// year-to-date [`AnnualReturn`]s it was handed.
    pub fn sequencer(&self) -> &W {
        &self.sequencer
    }
}

/// Fold every `CashflowEvent` in the log up to (and including) `now` into
/// per-jurisdiction [`TaxReturnProjection`]s, then extract the
/// year-to-date [`AnnualReturn`] for the tax year of `now`.
///
/// This is the *sequencer-facing* view (fke): it folds only what is literally
/// in the log, so a `WithdrawalSequencer` sees the realized position. It does
/// NOT materialize recurring/planned income — the wealth-debit settlement
/// path uses [`crate::per_member_returns`] (which includes wage/SE income)
/// since the 9zk.71 unification.
///
/// **Spec, not hot path (vlhy.1).** `rewrite()` no longer calls this each turn
/// — it reads the incremental
/// [`crate::sequencer_cache::SequencerProjectionCache`] instead (the O(Y²)
/// whole-log re-fold was ~86% of per-path CPU). This function is retained as
/// the single BEHAVIORAL ORACLE the cache reproduces incrementally: the
/// exhaustive replay parity test (`sequencer_cache_parity`, vlhy.2) calls THIS
/// function directly (no local copy → no drift) and locks the cache's
/// `(us, ca)` `AnnualReturn`s against it at every turn. It takes a raw
/// `&events::EventLog` rather than a `&SimView` because it touches nothing but
/// the log (`rewrite()` previously called `view.log().iter_until(now)`), and a
/// `SimView` is heavy to construct in a unit test; production reads the cache,
/// so this signature has no production callers.
///
/// `cfg_attr(not(test), allow(dead_code))`: the sole caller is the
/// `#[cfg(test)]` parity module, so in the plain (non-test) lib build this
/// oracle is legitimately unreferenced. The allowance is scoped to `not(test)`
/// so the test build still gets dead-code coverage of it.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn year_to_date_returns(
    log: &events::EventLog,
    now: Timestamp,
) -> (AnnualReturn<USD>, AnnualReturn<CAD>) {
    let year = TaxYear(now.year());
    let mut us = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    let mut ca = TaxReturnProjection::<CAD>::new(Jurisdiction::Ca);
    for env in log.iter_until(now) {
        if let Ok(event) = codec::decode(env) {
            us.observe(&event);
            ca.observe(&event);
        }
    }
    (us.return_for_year(year), ca.return_for_year(year))
}

impl<W: WithdrawalSequencer> ActionRewriter for SequencerRewriter<W> {
    fn rewrite(&mut self, actions: Vec<Action>, view: &SimView<'_>, now: Timestamp) -> Vec<Action> {
        let reserved = if self.reserve_pre_fold_trades
            && actions.iter().any(|a| matches!(a, Action::Trade(_)))
        {
            let mut portfolio = view.portfolio().state().clone();
            for action in &actions {
                if let Action::Trade(trade) = action
                    && let Some(sale) = portfolio.pre_fold_sale_plan(trade, now.date())
                {
                    portfolio.apply_pre_fold_sale_debit(
                        &sale.account,
                        sale.asset_class,
                        sale.proceeds,
                    );
                }
            }
            Some(portfolio)
        } else {
            None
        };
        let shadow = reserved.as_ref().map(|p| view.with_portfolio(p));
        let view = shadow.as_ref().unwrap_or(view);
        actions
            .into_iter()
            .map(|action| match action {
                Action::Withdrawal(d) => {
                    // Fold the path-so-far into real year-to-date returns,
                    // one aggregate projection per jurisdiction, up to the
                    // current turn — incrementally (vlhy.1): advance the cache
                    // over only the envelopes appended since the previous turn,
                    // then read the current tax year's aggregate returns. This
                    // is byte-identical to the old per-turn whole-log
                    // `year_to_date_returns(view, now)` (the spec it mirrors):
                    // `observe` buckets by `at.year()` and `return_for_year`
                    // reads only the current-year bucket, so future-dated
                    // envelopes the old `iter_until(now)` excluded land in a
                    // future-year slot the current-year read ignores
                    // (merrillfront-4fo).
                    let (us, ca) = if let Some(cache) = &mut self.cache {
                        cache.advance(view.log());
                        cache.returns_for_year(now.year())
                    } else {
                        // Current proportional/hierarchy policies ignore
                        // these inputs. Do not re-project nominal facts into
                        // the legacy real-dollar model merely to discard them.
                        (
                            AnnualReturn::empty(TaxYear(now.year()), Jurisdiction::Us),
                            AnnualReturn::empty(TaxYear(now.year()), Jurisdiction::Ca),
                        )
                    };
                    let portfolio = view.portfolio();
                    let new_decision =
                        self.sequencer
                            .sequence(d, portfolio.state(), &us, &ca, view);
                    Action::Withdrawal(new_decision)
                }
                other => other,
            })
            .collect()
    }
}
