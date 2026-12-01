//! Shared plumbing for hazard samplers (disability, unemployment, …): envelope
//! emission, the canonical first-of-month event date, and the f64 → `Decimal`
//! currency boundary. Deliberately NOT a hazard-process trait — the hazard
//! models are genuinely different processes and `Sampler` is already the
//! abstraction; this is only the byte-identical glue they all need.

use cashflow::CashflowEvent;
use domain::id::EventId;
use domain::time::{Date, Timestamp};
use domain::year_month::YearMonth;
use events::{Actor, EventEnvelope, SamplerId, SystemActor};

/// Encode a `CashflowEvent` into an envelope stamped by `sampler_id`, minting
/// the path-local event id from `(seed, counter)` and advancing the counter.
pub(crate) fn emit(
    sampler_id: &SamplerId,
    ev: &CashflowEvent,
    t: Timestamp,
    seed: u64,
    event_id_counter: &mut u64,
) -> EventEnvelope {
    let id = EventId::from_path_local(seed, *event_id_counter);
    *event_id_counter += 1;
    cashflow::codec::encode(
        ev,
        id,
        t,
        t,
        Actor::System(SystemActor::Sampler(sampler_id.clone())),
    )
}

/// `t`'s `Date` at the first of the month — the canonical `at`/`start` date
/// for sampler-emitted recurring cashflow events (proration is monthly).
pub(crate) fn first_of_month(t: Timestamp) -> Date {
    let ym = YearMonth::from_date(t.date());
    Date::from_ymd(ym.year(), ym.month(), 1).expect("year-month is always a valid first-of-month")
}

/// f64 → Decimal at the currency boundary (ADR 0006).
///
/// Invalid money must fail in production as well as tests. Replacing NaN,
/// infinity or an out-of-range amount with zero can turn a failed simulation
/// into an apparently valid household recommendation. Finite representable
/// values retain the existing conversion.
pub(crate) fn decimal_from_f64(v: f64) -> rust_decimal::Decimal {
    assert!(
        v.is_finite(),
        "decimal_from_f64: non-finite money value {v} at the f64 → Decimal boundary \
         (would silently become $0)"
    );
    rust_decimal::Decimal::from_f64_retain(v)
        .expect("decimal_from_f64: money value exceeds Decimal range")
}

#[cfg(test)]
mod tests {
    use super::*;
    use rust_decimal::Decimal;

    // A finite money value converts as expected — the release-path / common
    // case is byte-identical to the historical `from_f64_retain` boundary.
    #[test]
    fn finite_f64_converts_not_silently_zeroed() {
        assert_eq!(decimal_from_f64(0.0), Decimal::ZERO);
        assert_eq!(
            decimal_from_f64(1234.56),
            Decimal::from_f64_retain(1234.56).unwrap()
        );
        assert_eq!(
            decimal_from_f64(-42.0),
            Decimal::from_f64_retain(-42.0).unwrap()
        );
    }

    // Invalid money is rejected in both debug and optimized production runs.
    #[test]
    #[should_panic(expected = "non-finite money value")]
    fn non_finite_f64_trips_assert_not_silent_zero() {
        let _ = decimal_from_f64(f64::NAN);
    }

    #[test]
    #[should_panic(expected = "non-finite money value")]
    fn infinity_f64_trips_assert_not_silent_zero() {
        let _ = decimal_from_f64(f64::INFINITY);
    }

    #[test]
    #[should_panic(expected = "money value exceeds Decimal range")]
    fn finite_overflow_cannot_become_zero_money() {
        let _ = decimal_from_f64(1e100);
    }
}
