//! Completed-path scoring must not request invented prices after household death.
use cashflow::accounting::{AccountingValuation, CashflowValuation};
use cashflow::facet::{CategoryFacet, FacetBag};
use cashflow::{CashflowEvent, CashflowState, Condition, Period, YearMonth};
use domain::{
    currency::{Currency, USD},
    id::{EventId, HouseholdId, MemberId, RecurringId},
    sex::Sex,
    time::{Date, TimeRange, Timestamp},
};
use events::{Actor, EventLog, SystemActor};
use market::MarketState;
use plan::{HouseholdEvent, PersonEvent};
use preference::PreferenceSnapshot;
use rust_decimal::Decimal;
use sim::{HouseholdSnapshot, PortfolioState, TaxState, view::SimView};
use std::collections::BTreeMap;

#[test]
fn essentials_profiles_and_goals_read_only_lived_occurrence_prices() {
    for cap in [0, 6, 12] {
        let start = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let origin = YearMonth::new(2026, 1).unwrap();
        let mut log = EventLog::in_memory();
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let member = MemberId::new();
        let household = HouseholdId::new();
        log.append(plan::build_event(
            &HouseholdEvent::Founded {
                id: household,
                founding_member: member,
            },
            EventId::new(),
            start,
            actor.clone(),
        ))
        .unwrap();
        log.append(plan::build_person_event(
            &PersonEvent::Birthed {
                id: member,
                dob: Date::from_ymd(1940, 1, 1).unwrap(),
                citizenship: vec![],
                sex: Sex::Female,
            },
            EventId::new(),
            start,
            actor.clone(),
        ))
        .unwrap();
        for (name, category, amount) in [
            ("rent", CategoryFacet::Essential, 100),
            ("travel", CategoryFacet::Discretionary, 50),
        ] {
            log.append(cashflow::codec::encode(
                &CashflowEvent::RecurringExpenseStarted {
                    id: RecurringId::new(),
                    category: name.into(),
                    payer: member,
                    amount_per_period: Currency::<USD>::new(Decimal::from(amount)),
                    period: Period::Monthly,
                    start: start.date(),
                    end: Some(Date::from_ymd(2027, 12, 31).unwrap()),
                    condition: Condition::Always,
                    facets: FacetBag {
                        category,
                        path_dependence: cashflow::facet::PathDependenceFacet::Independent,
                        tax: cashflow::facet::TaxFacet::TaxFree,
                        social_insurance: cashflow::SocialInsuranceFacet::None,
                        currency: cashflow::CurrencyFacet::Usd,
                    },
                },
                EventId::new(),
                start,
                start,
                actor.clone(),
            ))
            .unwrap();
        }
        let death = origin.add_months(cap);
        let death = Timestamp::from_date(Date::from_ymd(death.year(), death.month(), 1).unwrap());
        log.append(plan::build_event(
            &HouseholdEvent::MemberDeceased {
                household,
                member,
                wealth_at_death: Currency::from_f64(1000.),
            },
            EventId::new(),
            death,
            actor,
        ))
        .unwrap();
        let cashflow = CashflowState::from_log(&log);
        // These unconditioned schedules really extend beyond death; only the
        // scoring read window, not a mutation of the plan, should exclude them.
        assert!(!cashflow.schedule.flows_at(origin.add_months(12)).is_empty());
        let portfolio = PortfolioState::new(1000., 0.6);
        let market = MarketState::empty();
        let preference = PreferenceSnapshot::default();
        let household = HouseholdSnapshot::from_log(&log).unwrap();
        let tax = TaxState::default();
        let horizon = TimeRange::new(start, 12);
        let prices: BTreeMap<_, _> = (0..cap)
            .map(|m| {
                (
                    origin.add_months(m),
                    CashflowValuation::local_cad(
                        AccountingValuation::new(Decimal::ONE, Decimal::new(73, 2)).unwrap(),
                        Decimal::ONE,
                    )
                    .unwrap(),
                )
            })
            .collect();
        let view = SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        )
        .with_occurrence_prices(Some(&prices));
        let score = scoring::score_path(&view);
        assert_eq!(score.lifespan_months, cap as u32);
        assert_eq!(score.essential_shortfall, cap as f64 * 100.);
        let profile = scoring::score::monthly_profile_from_view(&view);
        assert_eq!(profile.planned_flex, vec![50.; cap]);
        let spec: plan_loader::schema::GoalSpec = serde_json::from_value(serde_json::json!({
            "id":"travel","priority":1,"jnd":0.05,"unit":{"kind":"fraction_of_cost_funded"},"binds":[{"lines":["travel"]}]
        })).unwrap();
        let goals = scoring::goal_funding::goal_plans_from_specs(&[spec]);
        let funding = scoring::goal_funding::goal_funding_for_path(&view, &goals, cap as u32);
        assert_eq!(
            funding[0].iter().map(|p| p.planned).sum::<f64>(),
            cap as f64 * 50.
        );
        assert_eq!(funding[0].iter().map(|p| p.funded).sum::<f64>(), 0.);
        if cap > 0 {
            let mut incomplete = prices.clone();
            incomplete.remove(&origin);
            let incomplete_view = SimView::new(
                &log,
                &portfolio,
                &market,
                &cashflow,
                &preference,
                &household,
                &tax,
                &horizon,
            )
            .with_occurrence_prices(Some(&incomplete));
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| scoring::score_path(
                    &incomplete_view
                )))
                .is_err(),
                "a missing lived month must still fail"
            );
        }
    }
}
