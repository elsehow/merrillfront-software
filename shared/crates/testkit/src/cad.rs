//! CAD-hedge probe fixtures (sa3m / ADR 0068 family): the CAD-essential
//! market+cashflow log, the CAD-essential facet bag, and the level→rate
//! conversion the per-arm fills/draws share.

use cashflow::event::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{CAD, Currency, ExchangeRate, USD};
use domain::id::{EventId, MemberId, RecurringId};
use domain::time::Timestamp;
use events::{Actor, EventLog};
use rust_decimal::Decimal;

use crate::log_builders::append_returns_observed;

/// Essential / Independent / TaxFree / no-SI / CAD — the CAD-tagged essential
/// expense the hedge bucket defends.
pub fn cad_essential_facets() -> FacetBag {
    FacetBag {
        category: CategoryFacet::Essential,
        path_dependence: PathDependenceFacet::Independent,
        tax: TaxFacet::TaxFree,
        social_insurance: SocialInsuranceFacet::None,
        currency: CurrencyFacet::Cad,
    }
}

/// CAD→USD `ExchangeRate` from a `SYNTH_CADUSD` LEVEL (USD/CAD). rate = 1/level.
pub fn exchange_rate_from_level(cadusd_level: f64, at: Timestamp) -> ExchangeRate<CAD, USD> {
    let rate = Decimal::from_f64_retain(1.0 / cadusd_level).unwrap();
    ExchangeRate::new(rate, at)
}

/// A market+cashflow log for the CAD-hedge probes: a `SYNTH_CADUSD` level, a
/// one-shot CAD essential `ExpenseObserved` (`essential_cad` at the start
/// month), and an optional monthly USD income stream (the dvfc
/// depleted-but-earning arm).
pub fn cad_hedge_log(
    cadusd_level: f64,
    essential_cad: i64,
    monthly_income_usd: Option<i64>,
    at: Timestamp,
    actor: &Actor,
) -> EventLog {
    let mut log = EventLog::in_memory();
    append_returns_observed(&mut log, "SYNTH_CADUSD", cadusd_level, at, actor);
    let exp = CashflowEvent::ExpenseObserved {
        id: "cad-essentials".into(),
        category: "essentials".into(),
        payer: MemberId::new(),
        amount: Currency::new(Decimal::from(essential_cad)),
        at: at.date(),
        facets: cad_essential_facets(),
    };
    log.append(cashflow::codec::encode(
        &exp,
        EventId::new(),
        at,
        at,
        actor.clone(),
    ))
    .unwrap();
    if let Some(income) = monthly_income_usd {
        let inc = CashflowEvent::RecurringIncomeStarted {
            id: RecurringId::new(),
            category: "salary".into(),
            member: MemberId::new(),
            amount_per_period: Currency::new(Decimal::from(income)),
            period: cashflow::event::Period::Monthly,
            start: at.date(),
            end: None,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: SocialInsuranceFacet::None,
                currency: CurrencyFacet::Usd,
            },
        };
        log.append(cashflow::codec::encode(
            &inc,
            EventId::new(),
            at,
            at,
            actor.clone(),
        ))
        .unwrap();
    }
    log
}
