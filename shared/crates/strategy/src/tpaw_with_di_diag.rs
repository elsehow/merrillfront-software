//! vgthrv diagnostic DI variants — TPAW + the configured DI products with the
//! CASH AMOUNTS transformed (premium scaled, benefit zeroed), terms untouched.
//!
//! Built to decompose the DI no-claim wealth anomaly
//! (`docs/architecture/notes/2026-06-12-pc7pxa-hazard-conditional-di.md` §2):
//! at matched params + CRN seeds, `tpaw-with-di` ends materially richer than
//! bare `tpaw` on paths where the policy only ever DEBITS premiums. The four
//! variants form a premium dose-response with the benefit zeroed everywhere:
//!
//! - [`TpawWithDiDiagNull`] (×0): the policy's emission gates (`premium > 0`,
//!   `benefit > 0`) mean it emits NOTHING — wrapper presence only. Expected
//!   bitwise-identical to bare `tpaw`; any diff is a composition-seam bug.
//! - [`TpawWithDiDiagEps`] (×1e-4): the FULL
//!   premium-debit action stream with negligible dollars — isolates the
//!   log/structural side-effects of emitting the debit from its cash.
//! - [`TpawWithDiDiagPremium`] (×1): production premium, no benefit — on
//!   no-claim paths this is exactly what `tpaw-with-di` does, so (this − bare)
//!   reproduces the anomaly if it is premium-driven.
//! - [`TpawWithDiDiagPremium10x`] (×10): dose probe — a cash-mechanical
//!   channel (debit-forced realization / tax timing) scales with the debit;
//!   a structural artifact does not.
//!
//! DIAGNOSTIC ONLY: registered with `KernelEligibility::No`, never part of a
//! BO search space (parameter space is exactly TPAW's — still no `di.*` dims,
//! the transforms are fixed per variant), and not for production studies.

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::disability_insurance::WithDisabilityInsurance;
use crate::disability_insurance::build::di_policies_from_log_diag;
use crate::tpaw::{TpawParams, TpawStrategy};

/// Declare one diag variant: a newtype over `WithDisabilityInsurance<Tpaw>`
/// whose policies are the configured products with `premium ×$scale` and the
/// benefit zeroed.
macro_rules! di_diag_variant {
    ($(#[$doc:meta])* $name:ident, $scale:expr) => {
        $(#[$doc])*
        pub struct $name(WithDisabilityInsurance<TpawStrategy>);

        impl_strategy_newtype!($name, WithDisabilityInsurance<TpawStrategy>);

        impl OptimizableStrategy for $name {
            type Params = TpawParams;
            fn parameter_space() -> ParameterSpace {
                TpawStrategy::parameter_space()
            }
            fn from_params(
                params: TpawParams,
                plan: &EventLog,
                prefs: &PreferenceSnapshot,
            ) -> Result<Self, StrategyConstructionError> {
                let base = TpawStrategy::from_params(params, plan, prefs)?;
                let di = di_policies_from_log_diag(plan, $scale, true)?;
                Ok($name(WithDisabilityInsurance::new(base, di)))
            }
        }
    };
}

di_diag_variant!(
    /// Premium ×0, benefit ×0 — wrapper presence only (emits nothing).
    TpawWithDiDiagNull,
    0.0
);
di_diag_variant!(
    /// Premium ×1e-4, benefit ×0 — full debit action
    /// stream, negligible cash.
    TpawWithDiDiagEps,
    1e-4
);
di_diag_variant!(
    /// Premium ×1 (production), benefit ×0 — the no-claim-path cash mechanics
    /// of `tpaw-with-di`.
    TpawWithDiDiagPremium,
    1.0
);
di_diag_variant!(
    /// Premium ×10, benefit ×0 — dose probe for cash-mechanical channels.
    TpawWithDiDiagPremium10x,
    10.0
);

#[cfg(test)]
mod tests {
    use super::*;

    /// All four diag variants expose exactly TPAW's space — the transforms are
    /// fixed per variant, never search dims (ADR 0070 still holds).
    #[test]
    fn diag_parameter_spaces_are_exactly_tpaw() {
        let base = TpawStrategy::parameter_space();
        for space in [
            TpawWithDiDiagNull::parameter_space(),
            TpawWithDiDiagEps::parameter_space(),
            TpawWithDiDiagPremium::parameter_space(),
            TpawWithDiDiagPremium10x::parameter_space(),
        ] {
            assert_eq!(space.dims.len(), base.dims.len());
            assert!(!space.dims.iter().any(|d| d.name.starts_with("di.")));
        }
    }
}
