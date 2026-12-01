//! `boundary_cases!` — emit per-threshold ±$1 tests for any tax function.
//!
//! Each emitted test asserts, for a given statutory threshold `t`:
//!   1. monotonicity at the boundary: `tax(t-$1) ≤ tax(t)` and
//!      `tax(t) ≤ tax(t+$1)`
//!   2. continuity at the boundary: `tax(t+$1) - tax(t-$1) < $1`
//!      (bounded by `Δincome × top_marginal_rate ≤ $2 × 0.37 = $0.74`)
//!
//! Catches off-by-one threshold bugs and `<` vs `≤` inversions in the
//! bracket fold.
//!
//! # Usage
//!
//! ```ignore
//! use rust_decimal::Decimal;
//! use tax::us::federal::{compute_ordinary_tax, FilingStatus};
//!
//! tax::boundary_cases!(
//!     us_mfj_2026,
//!     |income: Decimal| compute_ordinary_tax(income, FilingStatus::MarriedJoint, 2026).unwrap(),
//!     thresholds = [
//!         (1, Decimal::new(24_800, 0)),
//!         (2, Decimal::new(100_800, 0)),
//!         // ...
//!     ],
//!     invariant = |below: Decimal, at: Decimal, above: Decimal| {
//!         assert!(below <= at);
//!         assert!(at <= above);
//!         assert!(above - below < Decimal::new(1, 0));
//!     },
//! );
//! ```
//!
//! # Why the literal-index prefix?
//!
//! Each threshold entry is a `(literal_index, expr)` tuple, e.g.
//! `(1, Decimal::new(24_800, 0))`. The literal index is used to generate
//! a unique test name via `paste::paste!`.
//!
//! Why not concat the threshold expression itself? `paste!` can only
//! concat single tokens, not multi-token expressions like
//! `Decimal::new(24_800, 0)`. The literal index sidesteps that —
//! callers number their thresholds 1..N at the call site, and the macro
//! emits `<name>_boundary_<idx>` test functions.

/// Emit per-threshold ±$1 boundary tests for a tax function.
///
/// See the module-level docs for usage. The first argument is the test
/// group name (used as a prefix); the second is the tax function (any
/// `FnOnce(Decimal) -> Decimal` works, including closures that `.unwrap()`
/// a `Result`); `thresholds` is a list of `(literal_index, threshold_expr)`
/// tuples; `invariant` is a closure of three `Decimal`s (below, at, above)
/// containing the assertions.
#[macro_export]
macro_rules! boundary_cases {
    (
        $name:ident,
        $fn:expr,
        thresholds = [$(($idx:literal, $t:expr)),* $(,)?],
        invariant = $inv:expr $(,)?
    ) => {
        $(
            ::paste::paste! {
                #[test]
                fn [<$name _boundary_ $idx>]() {
                    let t: ::rust_decimal::Decimal = $t;
                    let one = ::rust_decimal::Decimal::new(1, 0);
                    let f = $fn;
                    let inv = $inv;
                    let below = f(t - one);
                    let at = f(t);
                    let above = f(t + one);
                    inv(below, at, above);
                }
            }
        )*
    };
}
