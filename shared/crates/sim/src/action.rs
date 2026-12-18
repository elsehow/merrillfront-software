//! `Action` — typed decision emitted by a `Strategy`; payload of a
//! materialized event envelope.
//!
//! Per [ADR 0002](../../../docs/architecture/decisions/0002-sampler-strategy-per-turn-unbundle-tpaw.md),
//! strategies return `Vec<Action>` from `act()`. The `MCRunner` calls
//! `materialize(action, t, actor)` on each emitted Action to wrap it in
//! an `EventEnvelope` with the strategy's `Actor::System(Strategy(...))`
//! provenance, then appends to the path log.
//!
//! **Open enum.** New `Action` variants are added as new decision domains
//! arrive; never edit existing variants in place when production data
//! lives on disk. Greenfield discipline applies to the current rewrite:
//! `Action` envelopes are runtime-only, so when a variant's shape changes
//! we bump `SCHEMA_VERSION` and audit every construction site in lockstep
//! (no frozen shadow struct, no upcaster). See
//! `docs/conventions/codec-and-schema-evolution.md`.
//!
//! Phase 1d.6 adds `Allocation` alongside `Withdrawal`. v2.0.0 adds
//! `Trade(TradeDecision)` for per-account / per-lot buy & sell decisions
//! consumed by the multi-account portfolio runtime + tax engine. Further
//! variants (`Tax`, `Rebalance`, `Insurance`) land when their consumers
//! earn them.
//!
//! v1.3.2 adds `AllocationByWeights(AllocationWeights)`: per-`Symbol`
//! fractional weights for strategies (Deguest) that need to address
//! distinct asset classes the binary `AllocationDecision` cannot encode
//! (e.g. STOCKS-vs-SYNTH_TIPS instead of stocks-vs-non-stocks). It is an
//! addition, not a replacement — TPAW/SPAW continue to emit
//! `AllocationDecision`.
//!
//! **`Eq` dropped:** `AllocationDecision.stock_fraction` is `f32`, which is
//! not `Eq`. Consumers compare via `PartialEq`.

use cashflow::{TaxJurisdiction, TaxYear};
use domain::currency::{Currency, USD};
use domain::id::AccountId;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A single per-jurisdiction tax obligation settled by an
/// [`Action::ExogenousDebit`]. The debit dollars live on the action's
/// `per_account_attribution` as a proposed funding estimate. The obligation is
/// assessed once; the runner emits [`cashflow::CashflowEvent::TaxPaid`] only for
/// actual funded amounts and carries the remainder as a liability.
/// `amount` is in real USD at the payment stage. The unpaid ledger preserves
/// its nominal principal and re-expresses it at each later payment stage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaxObligation {
    pub jurisdiction: TaxJurisdiction,
    pub year: TaxYear,
    pub amount: Currency<USD>,
}

/// A withdrawal decision — three typed amounts.
///
/// **Vocabulary** (load-bearing; differs from upstream TPAW):
/// - `essential` — must-spend, fixed input
/// - `flexible` — cuttable wants, scaled by wealth elasticity
///   (= upstream TPAW's `discretionary`)
/// - `discretionary` — policy-derived bonus, the NPV-scan leftover at the
///   user's discretion (= upstream TPAW's `general`)
///
/// Total withdrawal = `essential + flexible + discretionary` (derived).
///
/// Naming follows the Python alpha (see `merrillfront` Python tree on
/// `main`, plan.py + report.py just before commit 8455f04). Cross-check
/// against upstream TPAW handles the rename at the boundary.
///
/// `Currency<USD>` is Decimal-backed; conversion from `f64` (the simulator
/// hot-path form) happens at the construction site inside the strategy's
/// `act()` (per [ADR 0006](../../../docs/architecture/decisions/0006-decimal-at-edges-f64-in-hot-path.md)).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WithdrawalDecision {
    pub essential: Currency<USD>,
    pub flexible: Currency<USD>,
    pub discretionary: Currency<USD>,
    /// The discretionary spend the strategy *prescribed* — the NPV-constrained
    /// target BEFORE the floor/ceiling clamp (and before any funding shortfall)
    /// adjusted it to the realized [`discretionary`](Self::discretionary) above
    /// (uvzl.11 / Big-Study Design §5.2/§9).
    ///
    /// For TPAW this is the NPV-constrained discretionary collapsed by the
    /// `(1 + spending_tilt)/(1 + r)` schedule — the *pre-clamp* target. A
    /// binding `discretionary_spending_ceiling` makes the prescribed value
    /// exceed the realized `discretionary` (the surplus-spend capacity the cap
    /// hides); a binding `discretionary_spending_floor` makes it fall below
    /// `discretionary` (the floor spends above the NPV-sustainable target). The
    /// upside surplus-capacity axis reads the prescribed (NPV-sustainable) value
    /// so an intervention (e.g. an annuity) can register a *benefit* — more
    /// sustainable lifetime spend — not only its cost.
    ///
    /// **Telemetry, not a cashflow.** It is NOT part of the total withdrawal
    /// (`essential + flexible + discretionary`) and so is excluded from the
    /// `per_account_attribution` invariant below. For strategies with no
    /// discretionary clamp (and any well-funded month) it equals the realized
    /// `discretionary`; [`WithdrawalDecision::new`] defaults it to exactly that,
    /// and a strategy with a clamp opts into the true pre-clamp value via
    /// [`WithdrawalDecision::with_prescribed_discretionary`].
    pub prescribed_discretionary: Currency<USD>,
    /// Income available this turn to fund consumption *before* any portfolio
    /// sale (rtc6sq). A real household funds spending from its paycheck and only
    /// liquidates investments for the shortfall; the simulator credits income to
    /// the portfolio balance but the realization layer must NOT sell appreciated
    /// lots to fund consumption a paycheck already covers (that manufactures
    /// capital gains — and the lumpy tax that starves goal funding). The
    /// realization channel (`runner::realize_net_flow`) nets this offset against
    /// the gross withdrawal so only `max(0, total − income_offset)` is sourced
    /// from the portfolio.
    ///
    /// **Telemetry, not a cashflow.** Like `prescribed_discretionary`, it is NOT
    /// part of the total withdrawal and so is excluded from the
    /// `per_account_attribution` invariant — `essential`/`flexible`/
    /// `discretionary` stay GROSS (the consumption signal the per-path record
    /// reads). [`WithdrawalDecision::new`] defaults it to zero (no offset →
    /// pre-rtc6sq behavior); the strategy opts in via
    /// [`WithdrawalDecision::with_income_offset`].
    pub income_offset: Currency<USD>,
    /// Per-account source attribution of the total withdrawal.
    ///
    /// **Invariant:** when non-empty,
    /// `sum(per_account_attribution.values()) <= essential + flexible + discretionary`
    /// to within ADR 0006 epsilon (1e-6 Decimal absolute). Enforced by
    /// [`WithdrawalDecision::new`] via `debug_assert!`. Every strategy names
    /// the whole total. What an attribution names no account for no account
    /// may pay, and the fold reports it unpaid
    /// (`PortfolioState::unpaid_spending_usd`): a sequencer that ranks none of
    /// the accounts it is offered names them with nothing.
    ///
    /// **Empty map semantics:** "use the runtime's default-account routing".
    /// This is the back-compat construction path during the v2.0.0 portfolio
    /// migration window — call sites that don't yet emit real per-account
    /// attribution use [`WithdrawalDecision::single_account_default`] and
    /// leave this empty. Strategies populate it in tasks 15–17.
    pub per_account_attribution: BTreeMap<AccountId, Currency<USD>>,
    /// Portion of this turn's `flexible` spend funded as an IN-KIND charitable
    /// gift of appreciated securities (ADR 0094) rather than a cash sale. The
    /// realization layer (`runner::realize_attribution`) transfers this FMV from
    /// the taxable equity sleeve's highest-gain lots with NO realized gain and
    /// emits the `CharitableContribution` deduction base; the remaining
    /// withdrawal sells normally. Default zero (no in-kind gift) → byte-identical
    /// to the pre-0094 realization. Telemetry, not part of the
    /// `per_account_attribution` invariant (it is a slice of `flexible`, already
    /// counted in the total).
    pub charitable_inkind: Currency<USD>,
}

impl WithdrawalDecision {
    /// Construct with per-account attribution; validates the invariant.
    ///
    /// Empty `per_account_attribution` is allowed (single-account default
    /// routing). When populated, the sum must be at most
    /// `essential + flexible + discretionary`, to within ADR 0006 epsilon.
    pub fn new(
        essential: Currency<USD>,
        flexible: Currency<USD>,
        discretionary: Currency<USD>,
        per_account_attribution: BTreeMap<AccountId, Currency<USD>>,
    ) -> Self {
        if !per_account_attribution.is_empty() {
            let total = essential + flexible + discretionary;
            let attrib_sum: Currency<USD> = per_account_attribution
                .values()
                .copied()
                .fold(Currency::zero(), |acc, x| acc + x);
            let diff = attrib_sum.amount() - total.amount();
            debug_assert!(
                diff <= rust_decimal::Decimal::new(1, 6),
                "per_account_attribution sum {:?} exceeds total {:?} by {:?}",
                attrib_sum,
                total,
                diff
            );
        }
        Self {
            essential,
            flexible,
            // Default: prescribed == realized. Correct for any strategy with no
            // discretionary clamp; a clamping strategy (TPAW/SPAW) overrides via
            // `with_prescribed_discretionary`.
            prescribed_discretionary: discretionary,
            discretionary,
            // Default: no income offset → realization sources the full gross
            // withdrawal (pre-rtc6sq behavior). Strategies that fund consumption
            // from income opt in via `with_income_offset`.
            income_offset: Currency::zero(),
            per_account_attribution,
            // Default: no in-kind charitable gift (ADR 0094). The runner sets
            // this from the funded charitable-tagged flex via
            // `with_charitable_inkind` before realization.
            charitable_inkind: Currency::zero(),
        }
    }

    /// Total withdrawal across all three categories.
    pub fn total(&self) -> Currency<USD> {
        self.essential + self.flexible + self.discretionary
    }
}

/// An allocation decision — sets the total-portfolio stock fraction
/// effective immediately after this turn's withdrawals are applied.
///
/// Phase 1d.6 ships the minimum-viable shape: a single f32 fraction.
/// `merrillfront-eo6` extends it with an optional per-account override map
/// so strategies can express asset location (e.g. RothIra → 100% equities,
/// Taxable → balance to hit global target). Absent a per-account entry the
/// global `stock_fraction` applies uniformly to that account.
///
/// `stock_fraction` and per-account values are f32 native (no Decimal
/// roundtrip) per the walkthrough's Decimal/f64-boundary table: allocation
/// fractions are dimensionless ratios on the hot path. ADR 0006's "Decimal
/// at boundaries" applies to *monetary amounts*; fractions stay native.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AllocationDecision {
    /// Total-portfolio stock allocation fraction, 0..1.
    pub stock_fraction: f32,
    /// Optional per-account stock fraction overrides.
    ///
    /// When non-empty, accounts whose `AccountId` appears here use the
    /// mapped fraction instead of the global `stock_fraction`. Accounts not
    /// present in this map fall back to `stock_fraction`.
    ///
    /// **Empty map semantics:** "apply `stock_fraction` uniformly to every
    /// account." This is the migration-window default — existing strategies
    /// (TPAW/SPAW/DasDP) emit `BTreeMap::new()` and behaviour is unchanged.
    pub per_account: BTreeMap<AccountId, f32>,
}

// ---- Codec ----------------------------------------------------------------

// ---- Materialize ----------------------------------------------------------

#[cfg(test)]
mod tests {

    // ---- zrxu / ADR 0058: ExogenousCredit + InsurancePremium kind ----------

    // ---- 7iky cash-value spike: CashValueDraw + CashValueAccretion kinds -----
}

#[cfg(test)]
mod invariant_tests {
    use super::*;
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    proptest! {
        /// When `per_account_attribution` is populated to exactly the total,
        /// `WithdrawalDecision::new` accepts it (no debug_assert! fires) — the
        /// happy-path branch of the invariant check.
        #[test]
        fn invariant_holds_with_explicit_attribution(
            e in 0i64..1_000_000,
            f in 0i64..1_000_000,
            d in 0i64..1_000_000,
        ) {
            let acct = AccountId::new();
            let total = e + f + d;
            let mut attrib = BTreeMap::new();
            attrib.insert(acct, Currency::new(Decimal::from(total)));
            let _wd = WithdrawalDecision::new(
                Currency::new(Decimal::from(e)),
                Currency::new(Decimal::from(f)),
                Currency::new(Decimal::from(d)),
                attrib,
            );
        }
    }
}
