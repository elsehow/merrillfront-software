//! Present value of a cashflow schedule under a discount curve and a
//! survival probability function.
//!
//! Per ADR 0030 §"GHP target construction": the GHP target at time t is
//! PV(essential schedule, curve_at_t, survival), filtered to flows where
//! `t' > t`.
//!
//! Deguest et al. 2015 Eq. 6:
//!     PV_essential(t) = Σ_{t' > t} c_essential(t') · p_survive(t' | t) · D(t, t')

use crate::discount_curve::DiscountCurve;
use crate::schedule::{CashflowSchedule, YearMonth};
use domain::time::{Date, Timestamp};
use rust_decimal::Decimal;
use rust_decimal::prelude::FromPrimitive;

/// Survival probability of receiving cashflows at `target`, conditional on
/// being alive at `at`. Wraps the existing `MortalitySampler` per-path-state
/// (in consumers) behind a trait, so `pv_of_cashflows` stays purely
/// functional and decoupled from sampler types.
pub trait SurvivalProbability {
    fn survive(&self, at: Timestamp, target: YearMonth) -> f64;
}

/// Always-1.0 survival (no mortality discount). Useful for testing and
/// for cashflow schedules that aren't conditional on anyone being alive.
pub struct AlwaysSurvives;

impl SurvivalProbability for AlwaysSurvives {
    fn survive(&self, _at: Timestamp, _target: YearMonth) -> f64 {
        1.0
    }
}

/// Convert a `YearMonth` to the first-of-month `Timestamp` used by
/// `DiscountCurve::discount_factor`. Mirrors the convention used in
/// `discount_curve.rs` tests (`Date::from_ymd(y, m, 1)`).
fn ym_to_timestamp(ym: YearMonth) -> Timestamp {
    Timestamp::from_date(
        Date::from_ymd(ym.year(), ym.month(), 1).expect("YearMonth invariants imply valid Date"),
    )
}

/// Present value of `schedule` evaluated at `at_time` under `discount` and
/// `survival`. Sums realized flows for each future `YearMonth` strictly
/// after `at_time`'s `(year, month)`.
///
/// Math:
///     PV = Σ flow.amount × D(at_time, ym_as_timestamp) × S(at_time, ym)
///          over all (ym, flow) where ym > YearMonth(at_time)
pub fn pv_of_cashflows<S: SurvivalProbability + ?Sized>(
    schedule: &CashflowSchedule,
    discount: &impl DiscountCurve,
    survival: &S,
    at_time: Timestamp,
) -> Decimal {
    let at_ym = YearMonth::from_date(at_time.date());
    let mut pv = Decimal::ZERO;
    for (ym, flows) in schedule.by_month.iter() {
        if *ym <= at_ym {
            continue;
        }
        let ts = ym_to_timestamp(*ym);
        let d_f64 = discount.discount_factor(at_time, ts);
        let s_f64 = survival.survive(at_time, *ym);
        let d = Decimal::from_f64(d_f64).expect("discount factor in Decimal range");
        let s = Decimal::from_f64(s_f64).expect("survival probability in [0,1]");
        for flow in flows {
            pv += flow.amount.amount() * d * s;
        }
    }
    pv
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::discount_curve::FlatRealRateCurve;
    use crate::facet::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use crate::schedule::{Direction, RealizedCashflow};
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId};
    use domain::rate::ReturnRate;
    use test_support::ts;

    fn flow(amount: Decimal) -> RealizedCashflow {
        RealizedCashflow {
            source_event: EventId::new(),
            member: MemberId::new(),
            direction: Direction::Out,
            amount: Currency::<USD>::new(amount),
            facets: FacetBag {
                category: CategoryFacet::Essential,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::TaxFree,
                social_insurance: crate::facet::SocialInsuranceFacet::None,
                currency: crate::facet::CurrencyFacet::Usd,
            },
            condition: crate::condition::Condition::Always,
        }
    }

    #[test]
    fn pv_zero_schedule_is_zero() {
        let schedule = CashflowSchedule::new();
        let curve = FlatRealRateCurve::new(ReturnRate::new(Decimal::new(3, 2)));
        let at = ts(2030, 1);
        let pv = pv_of_cashflows(&schedule, &curve, &AlwaysSurvives, at);
        assert_eq!(pv, Decimal::ZERO);
    }

    #[test]
    fn pv_single_future_flow_at_known_rate() {
        // $100 in 12 months at 5% annual = $95.238...
        let mut schedule = CashflowSchedule::new();
        let target_ym = YearMonth::new(2031, 1).unwrap();
        schedule.append(target_ym, flow(Decimal::new(100, 0)));
        let curve = FlatRealRateCurve::new(ReturnRate::new(Decimal::new(5, 2)));
        let at = ts(2030, 1);
        let pv = pv_of_cashflows(&schedule, &curve, &AlwaysSurvives, at);
        let pv_f64 = pv.to_string().parse::<f64>().unwrap();
        assert!((pv_f64 - 100.0 / 1.05).abs() < 0.01, "got {pv_f64}");
    }

    #[test]
    fn pv_ignores_flows_at_or_before_at_time() {
        let mut schedule = CashflowSchedule::new();
        let past_ym = YearMonth::new(2029, 1).unwrap();
        schedule.append(past_ym, flow(Decimal::new(100, 0)));
        let curve = FlatRealRateCurve::new(ReturnRate::new(Decimal::new(5, 2)));
        let at = ts(2030, 1);
        let pv = pv_of_cashflows(&schedule, &curve, &AlwaysSurvives, at);
        assert_eq!(pv, Decimal::ZERO);
    }

    #[test]
    fn pv_applies_survival() {
        struct HalfSurvival;
        impl SurvivalProbability for HalfSurvival {
            fn survive(&self, _at: Timestamp, _target: YearMonth) -> f64 {
                0.5
            }
        }
        let mut schedule = CashflowSchedule::new();
        let target_ym = YearMonth::new(2031, 1).unwrap();
        schedule.append(target_ym, flow(Decimal::new(100, 0)));
        let curve = FlatRealRateCurve::new(ReturnRate::new(Decimal::new(5, 2)));
        let at = ts(2030, 1);
        let pv = pv_of_cashflows(&schedule, &curve, &HalfSurvival, at);
        let pv_f64 = pv.to_string().parse::<f64>().unwrap();
        assert!((pv_f64 - 0.5 * 100.0 / 1.05).abs() < 0.01, "got {pv_f64}");
    }
}
