//! Withdrawal sourcing policy — which sleeve funds the turn's net withdrawal,
//! and whether the month's rebalance at its opening fires (tk mj9r9k).
//!
//! The default [`WithdrawalSourcing::ProRata`] is the model as it stood before
//! this module: `reconcile_to` scales BOTH sleeves by the same factor, so the
//! withdrawal comes out of equity and bonds in proportion, and the band-0
//! monthly rebalancer then returns the account to target. Every golden and
//! Layer-1 parity fixture runs this arm, so it must stay byte-identical.
//!
//! [`WithdrawalSourcing::EstradaT1`] is Estrada's T1 rule (JWM 2016), adapted
//! from annual to the monthly sim exactly as the bake-off spec states it
//! (`docs/studies/2026-07-12-flat-optimum-tpaw-vs-fixed-9010.md`, § "The
//! Estrada-twist arm"):
//!
//! > track the trailing-12-month return of the equity leg. If it is
//! > **negative**, fund the month's net withdrawal from the safe sleeve and
//! > **skip rebalancing** (let equities recover); if **non-negative**, fund
//! > from equities and rebalance back to W.
//!
//! Both legs of that rule matter, and neither is pro-rata: T1 sources from
//! equity in a non-down year and from bonds in a down one, so this arm differs
//! from the default in EVERY market state, not only in drawdowns.
//!
//! The down-year leg carries the economic content (don't sell equities into a
//! drawdown, and let the resulting drift stand). The up/flat-year leg is more
//! subtle than it looks: under the production defaults (band 0, monthly
//! cadence) the rebalancer restores the exact target within the same turn, so
//! equity-first sourcing CANNOT move the allocation — it only changes which
//! lots were sold to get there. Outside a drawdown the twist is therefore a
//! pure realization/tax lever, and it costs turnover: from a portfolio sitting
//! at target, pro-rata scaling causes no drift and no rebalance, while
//! equity-first pulls the account off target every turn and the band-0
//! rebalancer trades it straight back.
//!
//! That is faithful to the spec, and to Estrada — whose setting has no monthly
//! rebalance to fight. It does mean this rule interacts with ADR 0043 §6's
//! band/cadence in a way the annual formulation never had to consider, which
//! is worth settling before the arm becomes policy-of-record. See
//! `scoring/tests/estrada_twist_through_runner.rs`, which pins all three
//! regimes.
//!
//! ## Why this is a runner policy, not a strategy decorator
//!
//! Sourcing is invisible to the strategy: it emits one scalar withdrawal and
//! one target allocation, and `fold_accounts` decides which sleeve the dollars
//! leave from (ADR 0043 §5). A decorator over `Strategy` could not express
//! "skip the rebalance" at all — that gate lives in the runner's post-fold
//! net-flow step. So the knob rides alongside the rebalance band/cadence
//! (`MCRunner::with_rebalance_policy`), which is the same kind of
//! sim-mechanics policy.

/// Which sleeve a single turn's withdrawal draws from first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub enum SleevePriority {
    /// Both sleeves scale by the same factor.
    #[default]
    ProRata,
    /// Drain bonds, then spill the shortfall to equity.
    BondFirst,
    /// Drain equity, then spill the shortfall to bonds.
    EquityFirst,
}

#[cfg(test)]
mod tests {}
