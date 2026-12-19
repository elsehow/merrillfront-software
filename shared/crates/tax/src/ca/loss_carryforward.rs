//! CA net-capital-loss carryforward bank (ITA §111(8)).
//!
//! An *allowable*-level (50%-included, ITA §38(a)) balance that shelters a
//! future year's taxable capital gains before CA tax. Net capital losses can
//! only offset taxable capital gains (ITA §3(b)) — never ordinary income —
//! and carry forward indefinitely (ITA §111(1)(b)). The bank is the engine's
//! first cross-year tax state (ADR 0044). Seeded from the household's CRA
//! "net capital losses of other years" balance.

use domain::currency::{CAD, Currency};
use rust_decimal::Decimal;

/// Allowable-level CA net-capital-loss carryforward balance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct CaLossCarryforward(Currency<CAD>);

impl CaLossCarryforward {
    /// Construct from an allowable-level (50%-included) balance, clamped to
    /// >= 0. Net capital losses are tracked at the allowable level (ITA §111(8)).
    pub fn new(allowable: Currency<CAD>) -> Self {
        Self(Currency::new(allowable.amount().max(Decimal::ZERO)))
    }

    /// Current allowable-level balance (the ITA §111(8) net-capital-loss pool).
    pub fn balance(self) -> Currency<CAD> {
        self.0
    }

    /// Apply the bank to one year's *included* (taxable) capital gain.
    /// Returns `(taxable capital gain after carryforward, updated bank)`.
    ///
    /// - Net-gain year (`included > 0`): deduct `min(bank, included)`; the
    ///   bank shrinks by what it absorbs.
    /// - Net-loss year (`included <= 0`): the `|loss|` *grows* the bank and the
    ///   year contributes **0** taxable capital gain (a CA net capital loss
    ///   cannot offset ordinary income — ITA §3(b)). Gains enter at the
    ///   50%-included allowable level (ITA §38(a)).
    pub fn apply(self, included_gain: Currency<CAD>) -> (Currency<CAD>, Self) {
        let (taxable, bank) = crate::income::ca_loss_bank(included_gain.amount(), self.0.amount());
        (Currency::new(taxable), Self(Currency::new(bank)))
    }
}
