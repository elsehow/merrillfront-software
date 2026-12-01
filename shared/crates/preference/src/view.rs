//! `PreferenceView` — typed read-only facade over `PreferenceSnapshot`.
//!
//! Exposed by `SimView::preference()`. Accessors return `Option<T>` —
//! strategies decide whether a missing field is required (γ, floor) or has
//! a usable default (ceiling = unbounded, tilts = 0).
//!
//! Constructor is `pub` so `crates/sim/src/view.rs` can construct it
//! cross-crate. Same convention as `MarketView`.

use crate::snapshot::{Gamma, PreferenceSnapshot, SpendingTilt, TimePreference};
use domain::currency::{Currency, USD};

pub struct PreferenceView<'a> {
    snapshot: &'a PreferenceSnapshot,
}

impl<'a> PreferenceView<'a> {
    pub fn new(snapshot: &'a PreferenceSnapshot) -> Self {
        Self { snapshot }
    }

    pub fn gamma(&self) -> Option<Gamma> {
        self.snapshot.gamma
    }
    pub fn discretionary_spending_floor(&self) -> Option<Currency<USD>> {
        self.snapshot.discretionary_spending_floor
    }
    pub fn discretionary_spending_ceiling(&self) -> Option<Currency<USD>> {
        self.snapshot.discretionary_spending_ceiling
    }
    pub fn time_preference(&self) -> Option<TimePreference> {
        self.snapshot.time_preference
    }
    pub fn additional_spending_tilt(&self) -> Option<SpendingTilt> {
        self.snapshot.additional_spending_tilt
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    #[test]
    fn default_snapshot_yields_none_everywhere() {
        let s = PreferenceSnapshot::default();
        let v = PreferenceView::new(&s);
        assert!(v.gamma().is_none());
        assert!(v.discretionary_spending_floor().is_none());
        assert!(v.discretionary_spending_ceiling().is_none());
        assert!(v.time_preference().is_none());
        assert!(v.additional_spending_tilt().is_none());
    }

    #[test]
    fn populated_snapshot_yields_values() {
        let s = PreferenceSnapshot {
            gamma: Some(Gamma(2.5)),
            discretionary_spending_floor: Some(Currency::<USD>::new(Decimal::new(150_000, 2))),
            ..PreferenceSnapshot::default()
        };
        let v = PreferenceView::new(&s);
        assert_eq!(v.gamma(), Some(Gamma(2.5)));
        assert_eq!(
            v.discretionary_spending_floor().unwrap().amount(),
            Decimal::new(150_000, 2)
        );
    }
}
