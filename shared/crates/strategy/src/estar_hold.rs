//! `WithEstarHold` — hold the robust E\* equity until the household's open
//! decisions resolve, then defer entirely to the inner strategy (ADR 0103).
//!
//! ## Why
//!
//! The cross-scenario ensemble ([ADR 0099](../../../docs/architecture/decisions/0099-robust-cross-scenario-equity.md))
//! runs each FULLY-RESOLVED corner (retirement year, family size, tenure fixed)
//! at its own optimum from t0, so today's equity is each world's OWN allocation
//! (baseline 100%, both-retire 76%) — allocation chosen *with hindsight* about a
//! decision you have not actually made yet. But at t0 you hold ONE allocation
//! because the decisions are unresolved; the honest "plan we're on" pins today's
//! equity to the single robust hold and only diverges as decisions land.
//!
//! ## What
//!
//! [`EstarHoldPolicy`] — an [`OverlayPolicy`] (ADR 0111: composition runs
//! through the one [`WithOverlay`] combinator) — caps the emitted equity
//! allocation at `e_star` (the `finplan robust-equity` minimax t0 hold) for
//! every turn strictly before `resume_year` via its `post_act` hook, then is
//! fully transparent once the decisions have resolved on the calendar
//! (retirement / family size by ~2030). The portfolio step reads
//! `stock_fraction` from the emitted `Action::Allocation`
//! ([ADR 0043](../../../docs/architecture/decisions/0043-emergent-stock-fraction.md)
//! emergent allocation), so overriding the *emission* is exactly "rebalance to
//! E\* this turn." The inner TPAW Merton math (the sacred core) is untouched —
//! only its emitted allocation is capped pre-resolution. The policy is
//! [`ID_TRANSPARENT`](OverlayPolicy::ID_TRANSPARENT): the composed
//! [`StrategyId`](events::StrategyId) stays the base's verbatim, exactly as the
//! pre-0111 hand-rolled wrapper behaved.
//!
//! ## v1 limitation
//!
//! Only the ALLOCATION is held to E\*; the inner strategy's emitted WITHDRAWAL is
//! left as-is, so pre-resolution *spending* still reflects the resolved corner's
//! cashflow schedule (a second-order hindsight). The principled fix (feed TPAW
//! the probability-weighted mixture human capital pre-resolution so allocation
//! AND spending go robust together) is the deferred Tier-2 build in ADR 0103.

use domain::time::Timestamp;
use events::StrategyId;
use sim::StrategyView;
use sim::action::Action;
use sim::strategy::Strategy;

use crate::overlay::{OverlayPolicy, WithOverlay};

/// Base strategy + the E\*-hold rewrite component: pins the base's emitted
/// equity allocation to `e_star` for every turn whose calendar year is
/// strictly less than `resume_year`. At/after `resume_year`, fully
/// transparent. Construct with `WithEstarHold::new(base,
/// [EstarHoldPolicy::new(e_star, resume_year)])`.
pub type WithEstarHold<Base> = WithOverlay<Base, EstarHoldPolicy>;

/// The E\*-hold overlay component (ADR 0103): a pure act()-time allocation
/// rewrite — emits nothing itself, wraps no fold, and keeps the composed id
/// the base's ([`ID_TRANSPARENT`](OverlayPolicy::ID_TRANSPARENT)).
pub struct EstarHoldPolicy {
    /// The robust equity to hold pre-resolution, real fraction in `0..=1`.
    e_star: f32,
    /// First calendar year the inner strategy resumes; E\* is held for every
    /// year strictly before it.
    resume_year: i32,
}

impl EstarHoldPolicy {
    pub fn new(e_star: f32, resume_year: i32) -> Self {
        Self {
            e_star,
            resume_year,
        }
    }
}

impl Strategy for EstarHoldPolicy {
    type PathState = ();

    fn id(&self) -> StrategyId {
        StrategyId("estar_hold".into())
    }

    fn init_path<V: StrategyView>(&self, _view: &V, _seed: u64) -> Self::PathState {}

    /// Emits nothing — the whole behavior is the `post_act` rewrite.
    fn act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &Self::PathState,
        _t: Timestamp,
        _seed: u64,
    ) -> Vec<Action> {
        Vec::new()
    }
}

impl OverlayPolicy for EstarHoldPolicy {
    /// Never used: the family is id-transparent (below). Kept for the trait's
    /// manifest-string contract.
    const ID_PREFIX: &'static str = "with_estar_hold";
    /// The composed id is the BASE's verbatim — the hold is a rewrite of the
    /// base's own emission, invisible in path logs / manifests (ADR 0103).
    const ID_TRANSPARENT: bool = true;
    /// Pure act()-time rewrite — never wraps the fold.
    type FoldMemo = ();

    fn post_act<V: StrategyView>(
        &self,
        _view: &V,
        _state: &Self::PathState,
        t: Timestamp,
        actions: &mut Vec<Action>,
    ) {
        // Pre-resolution: cap the emitted equity allocation at E*. The portfolio
        // step reads stock_fraction from this Action (ADR 0043), so this is the
        // whole of "hold E* today". A uniform hold ⇒ drop per-account overrides.
        // The runner hands `fold_portfolio` the actions `act` just emitted (the
        // E*-capped ones), so the base's fold rebalances to E*.
        if t.year() < self.resume_year {
            for a in actions.iter_mut() {
                if let Action::Allocation(d) = a {
                    d.stock_fraction = self.e_star;
                    d.per_account.clear();
                }
            }
        }
    }
}
