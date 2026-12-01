use sim::{PortfolioState, action::Action};
use strategy::conditional_plan::{
    Assumptions, Forecast, ForecastPolicy, detailed,
    schedule::{Actor, Schedule, Stretch},
};

fn forecast(later_cost: f64) -> Forecast {
    let mut f = Forecast {
        income: vec![1000.; 120],
        essential: vec![1000.; 120],
        flexible: vec![500.; 120],
    };
    f.essential[60] = later_cost;
    f
}
fn prepared(f: Forecast) -> ForecastPolicy {
    ForecastPolicy::new(
        f,
        500_000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
    )
    .unwrap()
}
fn policy<'a>(
    shared: &'a ForecastPolicy,
    resolved: &'a ForecastPolicy,
    until: usize,
    held: f32,
) -> Result<Schedule<'a>, strategy::conditional_plan::PolicyError> {
    Schedule::new(
        Actor {
            policy: resolved,
            housing: None,
        },
        vec![Stretch {
            until,
            held: Some(held),
            actor: Actor {
                policy: shared,
                housing: None,
            },
        }],
    )
}

#[test]
fn detailed_actions_match_preview_decisions_at_forks_and_under_stress() {
    let shared = prepared(forecast(100_000.));
    let resolved = prepared(forecast(1000.));
    let policy = policy(&shared, &resolved, 60, 0.6).unwrap();
    for planned in [false, true] {
        for m in [0, 58, 59, 60, 61, 119] {
            for wealth in [0., 100., 1500., 10_000., 500_000., 2_000_000.] {
                let book = PortfolioState::new(wealth, 0.8);
                let actions =
                    detailed::actions(&policy, &mut policy.initial(), m, &book, planned).unwrap();
                let Action::Withdrawal(w) = &actions[0] else {
                    panic!("withdrawal")
                };
                let Action::Allocation(a) = &actions[1] else {
                    panic!("allocation")
                };
                for (sr, br) in [(-0.4, 0.05), (0.0, 0.0), (0.3, -0.1)] {
                    let d = policy
                        .step(&mut policy.initial(), m, wealth, sr, br, planned)
                        .unwrap();
                    let p = d.outcome.month_result;
                    assert!((w.essential.to_f64_lossy() - p.withdrawals_essential).abs() < 1e-8);
                    assert!((w.flexible.to_f64_lossy() - p.withdrawals_flexible).abs() < 1e-8);
                    assert!(
                        (w.discretionary.to_f64_lossy() - p.withdrawals_discretionary).abs() < 1e-8
                    );
                    assert_eq!(
                        a.stock_fraction,
                        p.after_withdrawals_allocation_savings_portfolio
                    );
                }
                if m < 60 {
                    assert_eq!(a.stock_fraction, 0.6);
                }
            }
        }
    }
}

#[test]
fn unknown_personal_choice_cannot_change_common_history() {
    let shared = prepared(forecast(100_000.));
    let af = prepared(forecast(1000.));
    let bf = prepared(forecast(200_000.));
    let a = policy(&shared, &af, 60, 0.6).unwrap();
    let b = policy(&shared, &bf, 60, 0.6).unwrap();
    for m in [0, 12, 59] {
        for wealth in [1000., 50_000., 500_000.] {
            let x = a
                .step(&mut a.initial(), m, wealth, -0.02, 0.01, false)
                .unwrap();
            let y = b
                .step(&mut b.initial(), m, wealth, -0.02, 0.01, false)
                .unwrap();
            assert_eq!(x.outcome.balance_ending, y.outcome.balance_ending);
            assert_eq!(
                x.outcome.month_result.withdrawals_total,
                y.outcome.month_result.withdrawals_total
            );
        }
    }
    assert_ne!(
        a.step(&mut a.initial(), 60, 500_000., 0., 0., false)
            .unwrap()
            .outcome
            .month_result
            .withdrawals_total,
        b.step(&mut b.initial(), 60, 500_000., 0., 0., false)
            .unwrap()
            .outcome
            .month_result
            .withdrawals_total
    );
}

#[test]
fn malformed_or_clairvoyant_chains_are_rejected() {
    let shared = prepared(forecast(100_000.));
    let resolved = prepared(forecast(1000.));
    let make = |until, held| policy(&shared, &resolved, until, held);
    let clairvoyant = make(61, 0.6).unwrap();
    assert!(
        clairvoyant
            .step(&mut clairvoyant.initial(), 60, 500_000., 0., 0., true)
            .is_err()
    );
    assert!(make(120, 0.6).is_err());
    assert!(make(0, 0.6).is_err());
    assert!(make(60, f32::NAN).is_err());
    let policy = make(60, 0.6).unwrap();
    assert!(
        detailed::actions(
            &policy,
            &mut policy.initial(),
            120,
            &PortfolioState::new(1000., 0.6),
            true
        )
        .is_err()
    );
}

#[test]
fn held_share_changes_returns_without_changing_the_source_forecast() {
    let shared = prepared(forecast(100_000.));
    let resolved = prepared(forecast(1000.));
    let a = policy(&shared, &resolved, 60, 0.2).unwrap();
    let b = policy(&shared, &resolved, 60, 0.8).unwrap();
    let x = a
        .step(&mut a.initial(), 0, 500_000., 0.1, 0.0, true)
        .unwrap();
    let y = b
        .step(&mut b.initial(), 0, 500_000., 0.1, 0.0, true)
        .unwrap();
    assert_eq!(
        x.outcome.month_result.withdrawals_total,
        y.outcome.month_result.withdrawals_total
    );
    assert!(y.outcome.balance_ending > x.outcome.balance_ending);
    // Future income belongs to economic wealth, not the account's held share.
    // Both allocation summaries must describe the same actual stock dollars.
    let ax = x
        .outcome
        .month_result
        .after_withdrawals_allocation_total_portfolio;
    let ay = y
        .outcome
        .month_result
        .after_withdrawals_allocation_total_portfolio;
    assert!(ax < 0.2 && ay < 0.8);
    assert!((ay - 4. * ax).abs() < 1e-6);
}

fn housing_engine(f: &Forecast) -> strategy::conditional_plan::housing::Engine {
    housing_engine_at_price(f, 100_000.)
}
fn housing_engine_at_price(
    f: &Forecast,
    price: f64,
) -> strategy::conditional_plan::housing::Engine {
    use strategy::conditional_plan::housing::{Choice, Engine, Home, Phase, Purchase};
    let home = Home {
        beds: 3,
        price_percentile: 50,
        neighbourhood: "test".into(),
        property_type: "condo".into(),
    };
    let floor = |start, end| Choice {
        home: home.clone(),
        priority: 0,
        rent: (0..120)
            .map(|m| if (start..end).contains(&m) { 100. } else { 0. })
            .collect(),
        purchase: None,
    };
    let mut buy = floor(12, 72);
    buy.priority = 1;
    buy.purchase = Some(Purchase {
        price,
        carrying: 50.,
        down: 0.2,
        closing: 0.03,
        selling: 0.05,
        amortization: 300,
    });
    Engine::new(
        f,
        vec![
            Phase {
                id: "family".into(),
                start: 12,
                end: 72,
                choices: vec![floor(12, 72), buy],
            },
            Phase {
                id: "empty_nest".into(),
                start: 72,
                end: 120,
                choices: vec![floor(72, 120)],
            },
        ],
        &[],
        500_000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.004,
            bond_monthly: 0.001,
            stock_annual_log_variance: 0.03,
        },
    )
    .unwrap()
}

#[test]
fn housing_decisions_precede_returns_and_distress_sale_survives_a_fork() {
    let f = Forecast {
        income: vec![0.; 120],
        essential: vec![1000.; 120],
        flexible: vec![500.; 120],
    };
    let own = prepared(f.clone());
    let shared = prepared(f.clone());
    let own_housing = housing_engine(&f);
    let shared_housing = housing_engine(&f);
    let policy = Schedule::new(
        Actor {
            policy: &own,
            housing: Some(&own_housing),
        },
        vec![Stretch {
            until: 24,
            held: Some(0.6),
            actor: Actor {
                policy: &shared,
                housing: Some(&shared_housing),
            },
        }],
    )
    .unwrap();
    assert!(
        detailed::actions(
            &policy,
            &mut policy.initial(),
            0,
            &PortfolioState::new(500_000., 0.6),
            true
        )
        .unwrap_err()
        .to_string()
        .contains("capital/consumption")
    );
    let mut fast = policy.initial();
    let mut detailed = policy.initial();
    let mut sales = 0;
    for m in 0..30 {
        // A liquidity shock after purchase forces sale. Both adapters receive
        // identical observed state; taxes and market calibration are separate.
        let balance = if m == 20 { 0. } else { 500_000. };
        let step = policy
            .step(&mut fast, m, balance, -0.2, 0.03, true)
            .unwrap();
        let decision = policy
            .step(&mut detailed, m, balance, 0., 0., true)
            .unwrap();
        assert_eq!(step.opening_cash_movement, decision.opening_cash_movement);
        assert_eq!(
            step.outcome.month_result.withdrawals_essential,
            decision.outcome.month_result.withdrawals_essential
        );
        policy.observe(
            &mut fast,
            m,
            step.outcome.month_result.withdrawals_essential,
        );
        policy.observe(
            &mut detailed,
            m,
            decision.outcome.month_result.withdrawals_essential,
        );
        assert_eq!(
            fast.housing.as_ref().unwrap().index,
            detailed.housing.as_ref().unwrap().index
        );
        if m == 12 {
            assert_eq!(fast.housing.as_ref().unwrap().entry[0], 1);
        }
        if step.opening_cash_movement != 0. {
            sales += 1;
            assert_eq!(m, 20);
        }
        if m >= 20 {
            assert_eq!(fast.housing.as_ref().unwrap().index, 0);
        }
    }
    assert_eq!(sales, 1);
    assert_eq!(fast.housing.as_ref().unwrap().owned[0], 8);
}

#[test]
fn expected_returns_follow_dated_account_shares_and_common_fork_history() {
    let shared = prepared(forecast(100_000.));
    let mut later = forecast(1000.);
    later.income[60..].fill(6000.);
    let resolved = prepared(later);
    let schedule = Schedule::new(
        Actor {
            policy: &resolved,
            housing: None,
        },
        vec![
            Stretch {
                until: 24,
                actor: Actor {
                    policy: &shared,
                    housing: None,
                },
                held: Some(0.2),
            },
            Stretch {
                until: 60,
                actor: Actor {
                    policy: &shared,
                    housing: None,
                },
                held: Some(0.85),
            },
        ],
    )
    .unwrap();
    for planned in [false, true] {
        let mut state = schedule.initial();
        let mut balance = 500_000.;
        for m in 0..120 {
            assert!(
                (schedule.reference_wealth(m, planned).unwrap() - balance).abs() < 1e-7,
                "false market surprise at month {m}, planned={planned}"
            );
            let outcome = schedule
                .step(&mut state, m, balance, 0.004, 0.001, planned)
                .unwrap()
                .outcome;
            if m < 60 {
                assert_eq!(
                    outcome
                        .month_result
                        .after_withdrawals_allocation_savings_portfolio,
                    if m < 24 { 0.2 } else { 0.85 }
                );
            }
            let income = if m < 60 {
                shared.forecast().income[m]
            } else {
                resolved.forecast().income[m]
            };
            let after_spending =
                (balance + income - outcome.month_result.withdrawals_total).max(0.);
            let share = f64::from(
                outcome
                    .month_result
                    .after_withdrawals_allocation_savings_portfolio,
            );
            let independently_advanced = after_spending * share * (1. + f64::from(0.004_f32))
                + after_spending * (1. - share) * (1. + f64::from(0.001_f32));
            assert!((outcome.balance_ending - independently_advanced).abs() < 1e-7);
            balance = independently_advanced;
        }
    }
    assert_ne!(
        schedule.reference_wealth(24, false),
        schedule.reference_wealth(24, true)
    );

    // A future personal choice cannot alter the shared reference before its
    // fork. Afterward it inherits the same expected account balance, rather
    // than the alternative's independent "own life from month zero" baseline.
    let alternative = prepared(forecast(300_000.));
    let other = Schedule::new(
        Actor {
            policy: &alternative,
            housing: None,
        },
        vec![
            Stretch {
                until: 24,
                actor: Actor {
                    policy: &shared,
                    housing: None,
                },
                held: Some(0.2),
            },
            Stretch {
                until: 60,
                actor: Actor {
                    policy: &shared,
                    housing: None,
                },
                held: Some(0.85),
            },
        ],
    )
    .unwrap();
    for planned in [false, true] {
        for m in 0..=60 {
            assert_eq!(
                schedule.reference_wealth(m, planned),
                other.reference_wealth(m, planned)
            );
        }
        assert_ne!(
            schedule.reference_wealth(61, planned),
            other.reference_wealth(61, planned)
        );
    }
}

#[test]
fn scheduled_reference_survives_losses_and_observed_forecast_revisions() {
    let shared = prepared(forecast(100_000.));
    let resolved = prepared(forecast(1000.));
    let schedule = policy(&shared, &resolved, 60, 0.6).unwrap();
    let m = 60;
    let expected = schedule.reference_wealth(m, false).unwrap();
    let at_reference = schedule
        .step(&mut schedule.initial(), m, expected, 0., 0., false)
        .unwrap()
        .outcome
        .month_result;
    let after_loss = schedule
        .step(&mut schedule.initial(), m, expected * 0.7, 0., 0., false)
        .unwrap()
        .outcome
        .month_result;
    assert!(after_loss.withdrawals_flexible < at_reference.withdrawals_flexible);
    assert_eq!(schedule.reference_wealth(m, false), Some(expected));

    let mut revised = resolved.forecast().clone();
    revised.essential[0] += 300_000.; // Past cashflows cannot rewrite the anchor.
    let f = resolved.forecast();
    let budget = strategy::conditional_plan::CurrentBudget {
        income: f.income[m],
        essential: f.essential[m],
        flexible: f.flexible[m],
    };
    let outcome = schedule
        .step_revised(
            &mut schedule.initial(),
            m,
            expected * 0.7,
            revised,
            budget,
            false,
        )
        .unwrap();
    assert_eq!(
        outcome.month_result.withdrawals_total,
        after_loss.withdrawals_total
    );
}

#[test]
fn shared_mortgage_math_matches_native_amortization_and_keeps_rate_conventions_explicit() {
    use domain::{
        currency::{CAD, Currency},
        time::Date,
    };
    use strategy::housing::mortgage::{level_payment, remaining_balance};
    use strategy::housing::{Mortgage, RateConvention};
    for annual in [0., 0.01, 0.045, 0.12] {
        let rate = (1.0_f64 + annual).powf(1. / 12.) - 1.;
        // Monthly convention expects a nominal annual quote, hence 12*rate.
        let native = Mortgage::new(
            Currency::<CAD>::from_f64(500_000.),
            300,
            300,
            RateConvention::Monthly,
            Date::from_ymd(2026, 1, 1).unwrap(),
        )
        .schedule(&[rate * 12.]);
        assert!(
            (native.payment_at(0).to_f64_lossy() - level_payment(500_000., rate, 300)).abs() < 1e-6
        );
        for month in [0, 1, 60, 299, 300, 400] {
            assert!(
                (native.balance_at(month).to_f64_lossy()
                    - remaining_balance(500_000., rate, 300, month))
                .abs()
                    < 1e-5
            );
        }
    }
}

#[test]
fn a_decision_cannot_be_applied_twice_or_rewound() {
    let f = prepared(forecast(1000.));
    let schedule = policy(&f, &f, 60, 0.6).unwrap();
    let mut state = schedule.initial();
    schedule
        .step(&mut state, 0, 500_000., 0., 0., true)
        .unwrap();
    assert!(
        schedule
            .step(&mut state, 0, 500_000., 0., 0., true)
            .is_err()
    );
    schedule
        .step(&mut state, 1, 500_000., 0., 0., true)
        .unwrap();
    assert!(
        schedule
            .step(&mut state, 0, 500_000., 0., 0., true)
            .is_err()
    );
    // Rejection leaves the next decision usable.
    schedule
        .step(&mut state, 2, 500_000., 0., 0., true)
        .unwrap();
}

#[test]
fn a_fork_may_change_future_housing_but_cannot_reprice_an_existing_commitment() {
    use strategy::conditional_plan::housing::State;
    let f = forecast(1000.);
    let old = housing_engine_at_price(&f, 100_000.);
    let changed = housing_engine_at_price(&f, 200_000.);
    let mut state = State::new(&old);
    assert!(changed.carry_from(&old, &state, 12).is_ok());
    old.select_accounted(&mut state, 12, |_, _, _| Ok(true), |_| Ok(true))
        .unwrap();
    assert_eq!(state.entry[0], 1);
    assert!(changed.carry_from(&old, &state, 13).is_err());
}

#[test]
fn observed_budget_and_forecast_revisions_keep_the_original_anchor() {
    let p = prepared(forecast(1000.));
    let f = p.forecast();
    let observed = strategy::conditional_plan::CurrentBudget {
        income: f.income[40],
        essential: f.essential[40],
        flexible: f.flexible[40],
    };
    let ordinary = p.step(40, 250_000., 0., 0., false).month_result;
    let actual = p
        .step_observed(40, 250_000., 0., 0., false, observed)
        .month_result;
    assert_eq!(actual.withdrawals_total, ordinary.withdrawals_total);
    assert_eq!(
        actual.after_withdrawals_allocation_savings_portfolio,
        ordinary.after_withdrawals_allocation_savings_portfolio
    );
    let revised = p.revised(f.clone()).unwrap();
    assert_eq!(
        revised
            .step(40, 250_000., 0., 0., false)
            .month_result
            .withdrawals_total,
        ordinary.withdrawals_total
    );
    // Altering an already-past entry may alter a freshly computed expected
    // trajectory, but cannot rewrite the anchor of this existing policy.
    let mut history = f.clone();
    history.essential[0] = 300_000.;
    let revised = p.revised(history.clone()).unwrap();
    assert_eq!(
        revised
            .step(40, 250_000., 0., 0., false)
            .month_result
            .withdrawals_total,
        ordinary.withdrawals_total
    );
    let reset = prepared(history);
    assert_ne!(
        reset
            .step(40, 250_000., 0., 0., false)
            .month_result
            .withdrawals_total,
        ordinary.withdrawals_total
    );
}

#[test]
fn invalid_observed_budget_cannot_advance_the_fork_cursor() {
    let p = prepared(forecast(1000.));
    let schedule = policy(&p, &p, 60, 0.6).unwrap();
    let mut state = schedule.initial();
    assert!(
        schedule
            .step_observed(
                &mut state,
                0,
                500_000.,
                0.,
                0.,
                true,
                Some(strategy::conditional_plan::CurrentBudget {
                    income: f64::NAN,
                    essential: 1000.,
                    flexible: 500.
                })
            )
            .is_err()
    );
    assert!(schedule.step(&mut state, 0, 500_000., 0., 0., true).is_ok());
}

#[test]
fn accounted_housing_uses_observed_costs_and_failed_quotes_do_not_commit() {
    let f = Forecast {
        income: vec![5000.; 120],
        essential: vec![1000.; 120],
        flexible: vec![0.; 120],
    };
    let h = housing_engine(&f);
    let p = h.policy(h.initial);
    let schedule = Schedule::new(
        Actor {
            policy: p,
            housing: Some(&h),
        },
        vec![],
    )
    .unwrap();
    let planned = schedule
        .step_accounted_housing(&mut schedule.initial(), 0, 500_000., true, |e, i| {
            Ok(e.life(i).clone())
        })
        .unwrap()
        .month_result;
    let allowance = schedule
        .step_accounted_housing(&mut schedule.initial(), 0, 500_000., false, |e, i| {
            Ok(e.life(i).clone())
        })
        .unwrap()
        .month_result;
    assert!(
        allowance.withdrawals_flexible + allowance.withdrawals_discretionary
            > planned.withdrawals_flexible + planned.withdrawals_discretionary
    );
    let mut state = schedule.initial();
    // An invalid quote is not a completed month; a corrected observation at the
    // same turn must still be admissible.
    assert!(
        schedule
            .step_accounted_housing(&mut state, 0, 500_000., true, |_, _| Err(
                strategy::conditional_plan::PolicyError("missing rent")
            ))
            .is_err()
    );
    for m in 0..12 {
        schedule
            .step_accounted_housing(&mut state, m, 500_000., true, |e, i| Ok(e.life(i).clone()))
            .unwrap();
    }
    schedule
        .step_accounted_housing(&mut state, 12, 500_000., true, |e, i| {
            let mut f = e.life(i).clone();
            if i > 0 {
                f.essential[12] = 1_000_000.;
            }
            Ok(f)
        })
        .unwrap();
    assert_eq!(state.housing.as_ref().unwrap().entry[0], 0); // actual quote blocks purchase
}
