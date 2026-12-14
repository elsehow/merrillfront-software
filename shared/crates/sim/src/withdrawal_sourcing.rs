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

/// Which sleeve funds the turn's net withdrawal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, serde::Serialize)]
pub enum WithdrawalSourcing {
    /// Scale both sleeves by the same factor (the pre-tk-mj9r9k model).
    #[default]
    ProRata,
    /// Estrada T1: bonds + no rebalance after a down equity year, equity +
    /// rebalance otherwise.
    EstradaT1,
}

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

/// The number of trailing monthly equity returns Estrada's rule looks back
/// over. Twelve months = the "down year" test, adapted from the annual rule.
pub const TRAILING_MONTHS: usize = 12;

/// Rolling window of the equity leg's realized monthly returns, per path.
///
/// Estrada's rule keys off a trailing YEAR, so the window deliberately reports
/// "not a down year" until a full 12 months have accumulated: with fewer
/// samples there is no trailing year to be down. That makes the sim's first
/// year behave exactly like the pro-rata arm, which is also what keeps the
/// twist from firing on the plan epoch's partial history.
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct TrailingEquityWindow {
    buf: [f64; TRAILING_MONTHS],
    /// Next write position (the window is a ring).
    next: usize,
    /// Samples pushed so far, saturating at [`TRAILING_MONTHS`].
    filled: usize,
}

impl TrailingEquityWindow {
    pub(crate) fn valid_checkpoint(&self, completed_turns: usize) -> bool {
        self.next == completed_turns % TRAILING_MONTHS
            && self.filled == completed_turns.min(TRAILING_MONTHS)
            && self.buf.iter().all(|r| r.is_finite() && *r >= -1.)
    }
    pub fn new() -> Self {
        Self::default()
    }

    /// Record one month's equity-leg return (as a fraction, e.g. `-0.03`).
    pub fn push(&mut self, monthly_return: f64) {
        self.buf[self.next] = monthly_return;
        self.next = (self.next + 1) % TRAILING_MONTHS;
        if self.filled < TRAILING_MONTHS {
            self.filled += 1;
        }
    }

    /// Compounded return over the window, or `None` before it is full.
    pub fn trailing_return(&self) -> Option<f64> {
        if self.filled < TRAILING_MONTHS {
            return None;
        }
        let growth: f64 = self.buf.iter().map(|r| 1.0 + r).product();
        Some(growth - 1.0)
    }

    /// Whether the trailing year is a DOWN year (strictly negative compounded
    /// return). `false` while the window is still filling — see the type doc.
    pub fn is_down_year(&self) -> bool {
        self.trailing_return().is_some_and(|r| r < 0.0)
    }
}

impl WithdrawalSourcing {
    /// The sleeve priority this policy wants for the turn.
    pub fn priority(&self, window: &TrailingEquityWindow) -> SleevePriority {
        match self {
            Self::ProRata => SleevePriority::ProRata,
            Self::EstradaT1 => {
                if window.is_down_year() {
                    SleevePriority::BondFirst
                } else {
                    SleevePriority::EquityFirst
                }
            }
        }
    }

    /// Whether the month's rebalance at its opening is SUPPRESSED, read
    /// from the trailing year to the month before.
    ///
    /// Only Estrada's down-year leg suppresses it — that suppression IS the
    /// "let equities recover" half of the rule. Pro-rata never suppresses, so
    /// the default arm keeps ADR 0043 §6's cadence/band gating untouched.
    pub fn skips_rebalance(&self, window: &TrailingEquityWindow) -> bool {
        matches!(self, Self::EstradaT1) && window.is_down_year()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn window_reports_no_down_year_until_full() {
        let mut w = TrailingEquityWindow::new();
        for _ in 0..(TRAILING_MONTHS - 1) {
            w.push(-0.10); // catastrophic, but not yet a full trailing year
            assert_eq!(w.trailing_return(), None);
            assert!(
                !w.is_down_year(),
                "partial window must not report a down year"
            );
        }
        w.push(-0.10);
        assert!(w.trailing_return().is_some(), "window full after 12 pushes");
        assert!(w.is_down_year());
    }

    #[test]
    fn trailing_return_compounds_not_sums() {
        let mut w = TrailingEquityWindow::new();
        for _ in 0..TRAILING_MONTHS {
            w.push(0.01);
        }
        let expected = 1.01_f64.powi(TRAILING_MONTHS as i32) - 1.0;
        let got = w.trailing_return().expect("full window");
        assert!(
            (got - expected).abs() < 1e-12,
            "expected compounded {expected}, got {got}"
        );
        // The naive sum (0.12) is materially different — this is the guard
        // against a future refactor summing the legs.
        assert!(
            got > 0.1268,
            "compounding must beat the 0.12 sum, got {got}"
        );
    }

    #[test]
    fn window_is_a_ring_only_last_12_count() {
        let mut w = TrailingEquityWindow::new();
        // A terrible year, then a full good year that must evict it entirely.
        for _ in 0..TRAILING_MONTHS {
            w.push(-0.05);
        }
        assert!(w.is_down_year());
        for _ in 0..TRAILING_MONTHS {
            w.push(0.05);
        }
        assert!(
            !w.is_down_year(),
            "the stale down year must have been evicted by the ring"
        );
    }

    #[test]
    fn flat_year_is_not_a_down_year() {
        // Estrada's trigger is strictly negative: exactly-flat funds from
        // equity and rebalances, same as an up year.
        let mut w = TrailingEquityWindow::new();
        for _ in 0..TRAILING_MONTHS {
            w.push(0.0);
        }
        assert_eq!(w.trailing_return(), Some(0.0));
        assert!(!w.is_down_year());
        assert_eq!(
            WithdrawalSourcing::EstradaT1.priority(&w),
            SleevePriority::EquityFirst
        );
        assert!(!WithdrawalSourcing::EstradaT1.skips_rebalance(&w));
    }

    #[test]
    fn pro_rata_is_inert_in_both_regimes() {
        let mut down = TrailingEquityWindow::new();
        for _ in 0..TRAILING_MONTHS {
            down.push(-0.02);
        }
        let empty = TrailingEquityWindow::new();
        for w in [&down, &empty] {
            assert_eq!(
                WithdrawalSourcing::ProRata.priority(w),
                SleevePriority::ProRata,
                "pro-rata must never change sourcing"
            );
            assert!(
                !WithdrawalSourcing::ProRata.skips_rebalance(w),
                "pro-rata must never suppress the rebalance"
            );
        }
    }

    #[test]
    fn estrada_down_year_sources_bonds_and_skips_rebalance() {
        let mut w = TrailingEquityWindow::new();
        for _ in 0..TRAILING_MONTHS {
            w.push(-0.01);
        }
        assert_eq!(
            WithdrawalSourcing::EstradaT1.priority(&w),
            SleevePriority::BondFirst
        );
        assert!(WithdrawalSourcing::EstradaT1.skips_rebalance(&w));
    }

    #[test]
    fn estrada_up_year_sources_equity_and_rebalances() {
        let mut w = TrailingEquityWindow::new();
        for _ in 0..TRAILING_MONTHS {
            w.push(0.01);
        }
        assert_eq!(
            WithdrawalSourcing::EstradaT1.priority(&w),
            SleevePriority::EquityFirst
        );
        assert!(!WithdrawalSourcing::EstradaT1.skips_rebalance(&w));
    }

    #[test]
    fn mixed_year_nets_out_by_compounding() {
        // Six +4% months and six -4% months compound to (1.04·0.96)^6 - 1 < 0
        // — a down year even though the arithmetic mean is exactly zero. This
        // is the case a sum-based implementation would get wrong.
        let mut w = TrailingEquityWindow::new();
        for _ in 0..6 {
            w.push(0.04);
            w.push(-0.04);
        }
        let r = w.trailing_return().expect("full window");
        assert!(
            r < 0.0,
            "volatility drag must make this a down year, got {r}"
        );
        assert!(w.is_down_year());
    }
}
