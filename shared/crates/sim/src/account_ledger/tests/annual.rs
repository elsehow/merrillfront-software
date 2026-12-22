use super::*;
use crate::account_ledger::income::retirement;
use rust_decimal::prelude::ToPrimitive;
use tax::engine::{
    Household,
    account::{self, Filer, Retirement, Year},
};

fn book(o: &Opening, rules: &Rules, facts: &OwnerOpening) -> Ledger {
    configured(o, rules, facts).unwrap()
}

fn due(filers: [Filer; 2]) -> f64 {
    let o = opening(vec![]);
    let ids = joint().filers;
    let household = Household::citizens_in_canada(&[
        (ids[0], o.dates_of_birth[0], None),
        (ids[1], o.dates_of_birth[1], None),
    ]);
    account::assess(
        &household,
        &Year {
            year: 2030,
            table: 2026,
            joint: true,
            joint_before: true,
            usd_per_cad: Decimal::ONE,
            filers: &filers,
        },
    )
    .unwrap()
    .total_tax
    .to_f64()
    .unwrap()
}

fn dollars(x: i32) -> (Decimal, Decimal) {
    (x.into(), x.into())
}

#[test]
fn payroll_pension_dividends_and_interest_settle_even_without_sales() {
    let o = opening(vec![
        lot(Asset::Stock, 1_200_000., 1_200_000., 1_200_000.),
        lot(Asset::Bond, 600_000., 600_000., 600_000.),
    ]);
    let mut b = book(
        &o,
        &Rules {
            stock_payout_yield: 0.06,
            bond_payout_yield: 0.04,
            ..rules()
        },
        &owner_opening(&[Some(0), Some(1)]),
    );
    let taxes = due([
        Filer {
            wages: dollars(94000),
            dividends: dollars(6000),
            ..Filer::default()
        },
        Filer {
            interest: dollars(2000),
            retirement: Retirement {
                social_security: 19000.into(),
                cpp: 8000.into(),
                oas: 7000.into(),
                governmental: 47000.into(),
            },
            ..Filer::default()
        },
    ]);
    assert!(taxes > 10000.);
    let gross = 94000. + 19000. + 8000. + 7000. + 47000.;
    b.record_wages(
        0,
        1.,
        Some([
            Wages {
                usd: 0.,
                cad: 94000.,
            },
            Wages::default(),
        ]),
    );
    // Same income with no withholding, or with an overpayment and a refund.
    for (mut path, held) in [(b.clone(), 0.), (b, 60000.)] {
        path.record_income(
            1.,
            Some([
                IncomeTax {
                    withheld: Withheld {
                        canada: Wages { usd: 0., cad: held },
                        ..Withheld::default()
                    },
                    ..IncomeTax::default()
                },
                IncomeTax {
                    cpp_cad: 8000.,
                    oas_cad: 7000.,
                    social_security_usd: 19000.,
                    governmental_usd: 47000.,
                    ..IncomeTax::default()
                },
            ]),
        );
        path.pay(0, gross - held, 0., 0., 0.).unwrap();
        path.grow([0.005, 0.04 / 12.]);
        let before_bill = path.total();
        let estate = path.close_tax_year(0, 1., true);
        near(path.assessed_tax, taxes);
        near(path.realized_gain_tax, 0.);
        near(path.pending(), taxes - held);
        near(path.resources(), 1_800_000. + gross + 8000. - taxes);
        near(estate, path.resources());
        let levy = path.pending();
        path.pay(1, 0., 0., 0., 0.).unwrap();
        near(path.total(), before_bill - levy);
        path.pay(2, 0., 0., 0., 0.).unwrap();
        near(path.total(), before_bill - levy);
        path.close_tax_year(11, 1., false);
        near(path.pending(), 0.);
    }
}

#[test]
fn a_sale_changes_the_full_return_exactly_once() {
    let o = opening(vec![lot(Asset::Stock, 200_000., 80_000., 80_000.)]);
    let mut b = book(&o, &rules(), &owner_opening(&[Some(0)]));
    b.record_wages(
        0,
        1.,
        Some([
            Wages {
                usd: 100_000.,
                cad: 0.,
            },
            Wages::default(),
        ]),
    );
    b.record_income(
        1.,
        Some([
            IncomeTax {
                withheld: Withheld {
                    us: Wages {
                        usd: 28_000.,
                        cad: 0.,
                    },
                    ..Withheld::default()
                },
                ..IncomeTax::default()
            },
            IncomeTax::default(),
        ]),
    );
    raise(&mut b, 0, [172_000., 0., 0.], 72_000.);
    b.pay(0, 72_000., 172_000., 0., 0.).unwrap();
    let salary = Filer {
        wages: dollars(100000),
        ..Filer::default()
    };
    let baseline = due([salary, Filer::default()]);
    let total = due([
        Filer {
            us_long: 60000.into(),
            canada_gain: 60000.into(),
            ..salary
        },
        Filer::default(),
    ]);
    assert!(total > baseline);
    near(b.tax_on_gains_to_date(1.), total - baseline);
    let estate = b.close_tax_year(0, 1., true);
    near(b.realized_gain_tax, total - baseline);
    near(b.assessed_tax, total);
    near(b.pending(), total - 28_000.);
    near(b.resources(), 128_000. - total);
    assert!(estate < b.resources());
}

#[test]
fn gross_plan_draws_are_taxable_whatever_is_withheld() {
    let taxes = due([
        Filer {
            retirement: Retirement {
                governmental: 100000.into(),
                ..Retirement::default()
            },
            ..Filer::default()
        },
        Filer::default(),
    ]);
    assert!(taxes > 0.);
    // Each plan withholds what the law requires from it, whatever the
    // planning estimate of the tax on a pretax dollar (a quarter here).
    for (plan, rate) in [
        (Plan::Ira, 0.1),
        (Plan::Governmental, 0.2),
        (Plan::RrspOutside, 0.3),
    ] {
        let o = Opening {
            account_plans: vec![None, Some(plan), None],
            ..opening(vec![held(1, Asset::Cash, 100_000.)])
        };
        let mut b = book(&o, &rules(), &owner_opening(&[None]));
        let take = 100_000. * (1. - rate);
        raise(&mut b, 0, [take, 0., 0.], 0.);
        near(b.pay(0, 0., take, 0., 0.).unwrap().essential, take);
        b.close_tax_year(11, 1., false);
        near(b.total(), 0.);
        near(b.pretax_withdrawal_tax, 100_000. * rate);
        near(take - b.pending(), 100_000. - taxes);
        // The year's balance, its tax less what was withheld, falls due in
        // April; until then only the next year's instalments do, left unpaid.
        // An instalment is paid toward the next year, which has no tax so
        // far: it moves from the year so far to the bill, and what is pending
        // is the year's balance throughout.
        let balance = taxes - 100_000. * rate;
        for month in 12..16 {
            b.pay(month, 0., 0., 0., 0.).unwrap();
            let left = ledger::outstanding(&b.state.owing).unwrap() as f64 / 100.;
            near(left, if month < 15 { balance } else { 0. });
            let instalments = b.state.owing.this.demanded.iter().sum::<u64>() as f64 / 100.;
            assert_eq!(b.year_so_far() as f64 / 100., -instalments);
            near(b.pending() - b.total(), balance);
        }
    }
}

#[test]
fn benefits_follow_the_months_exchange_rate_and_survivor_in_a_fork() {
    let o = opening(vec![held(1, Asset::Cash, 200_000.)]);
    let mut b = book(&o, &rules(), &owner_opening(&[None]));
    b.record_income(
        0.5,
        Some([
            IncomeTax {
                cpp_cad: 6000.,
                withheld: Withheld {
                    us: Wages { usd: 120., cad: 0. },
                    canada: Wages { usd: 0., cad: 500. },
                },
                ..IncomeTax::default()
            },
            IncomeTax::default(),
        ]),
    );
    let mut fork = b.clone();
    fork.set_first_death(Some(FirstDeath {
        month: 0,
        died: joint().filers[0],
        elects_out_of_rollover: false,
    }))
    .unwrap();
    fork.pass_at_death(0, 0.5);
    for (mut branch, who) in [(fork, 1), (b, 0)] {
        // The governmental plan withholds a fifth of the gross.
        raise(&mut branch, 1, [30_000., 0., 0.], 0.);
        branch.pay(1, 0., 30_000., 0., 0.).unwrap();
        let y = &branch.state.annual;
        assert_eq!(retirement(y, 0).cpp, 3000.into());
        assert_eq!(retirement(y, who).governmental, 37500.into());
        assert_eq!(retirement(y, 1 - who).governmental, 0.into());
        near(
            y.withheld.iter().flatten().sum::<u64>() as f64 / 100.,
            7870.,
        );
    }
}

#[test]
fn annual_tax_requires_an_explicit_plan_owner() {
    let facts = owner_opening(&[]);
    let (o, r) = (opening(vec![]), rules());
    let open = |plans: &[Option<MemberId>]| open_configured(&o, &r, &facts, plans, None);
    assert!(open(&[None; 3]).is_err());
    assert!(open(&[Some(facts.filers[1]), None, None]).is_err());
    assert!(open(&[None, Some(MemberId::from_path_local(9, 9)), None]).is_err());
    assert!(open(&[None, Some(facts.filers[0]), None]).is_ok());
}

#[test]
fn terminal_tax_gap_is_reported_once_even_without_a_january_turn() {
    use crate::runner::accounts::{Allocation, Market, Spending, run};
    use std::ops::ControlFlow;
    let facts = owner_opening(&[None]);
    let o = opening(vec![held(1, Asset::Cash, 100_000.)]);
    let mut b = configured(
        &o,
        &Rules {
            pretax_withdrawal_tax_rate: 0.2,
            ..rules()
        },
        &facts,
    )
    .unwrap();
    let mut observations = Vec::new();
    run(
        &mut b,
        &mut observations,
        0..1,
        |_, _, _| {
            Ok::<_, ()>(Allocation {
                level: 1.,
                target: 0.,
                decision: (),
            })
        },
        |_, _, _, _| {
            (
                Spending {
                    wages: Some([Wages::default(); 2]),
                    income_tax: Some([IncomeTax::default(); 2]),
                    income: 0.,
                    expected_income: 0.,
                    essential: 80_000.,
                    flexible: 0.,
                    extra: 0.,
                },
                (),
            )
        },
        |_, _| Market {
            returns: [0., 0.],
            closing_level: 1.,
        },
        |obs, _, r, _| {
            obs.push(r.paid.unfunded);
            Ok(ControlFlow::Continue(()))
        },
    )
    .unwrap();
    // The whole $100,000 is drawn, a fifth of it withheld; the rest of the
    // year's bill is the gap.
    near(b.pretax_withdrawal_tax, 20_000.);
    let gap = b.assessed_tax - b.pretax_withdrawal_tax;
    assert!(gap > 1.);
    assert_eq!(observations.len(), 1);
    near(observations[0], gap);
    // With prior arrears the last bill is all that is new.
    b.set_overdue(900.);
    b.set_pending(b.pending() + 900.);
    near(b.terminal_shortfall(), gap);
    b.set_pending(800.);
    near(b.terminal_shortfall(), 0.);
}

#[test]
fn midyear_history_changes_the_return_once_without_redepositing_cash() {
    let mut o = opening(vec![]);
    o.start = YearMonth::new(2030, 3).unwrap();
    let facts = owner_opening(&[]);
    let plans = [None, Some(facts.filers[0]), None];
    let month = PriorIncome {
        level: 0.5,
        wages: [
            Wages {
                usd: 0.,
                cad: 84000.,
            },
            Wages::default(),
        ],
        income: [
            IncomeTax {
                withheld: Withheld {
                    canada: Wages {
                        usd: 0.,
                        cad: 20000.,
                    },
                    ..Withheld::default()
                },
                ..IncomeTax::default()
            },
            IncomeTax {
                cpp_cad: 5000.,
                ..IncomeTax::default()
            },
        ],
    };
    let open =
        |history: &[PriorIncome]| open_configured(&o, &rules(), &facts, &plans, Some(history));
    assert!(open(&[month]).is_err());
    assert!(
        open(&[
            month,
            PriorIncome {
                level: f64::NAN,
                ..month
            }
        ])
        .is_err()
    );
    let mut b = open(&[month; 2]).unwrap();
    assert_eq!(b.total(), 0.);
    assert_eq!(b.income_withheld, 20000.);
    let mut full = book(&opening(vec![]), &rules(), &facts);
    for _ in 0..2 {
        full.record_wages(0, month.level, Some(month.wages));
        full.record_income(month.level, Some(month.income));
    }
    for (path, end) in [(&mut full, 11), (&mut b, 9)] {
        path.close_tax_year(end, 1., false);
        assert!(path.assessed_tax > 0.);
        near(path.pending(), path.assessed_tax - 20000.);
        let first = path.pending();
        // A year of months that pay nothing: the first year's balance and
        // the second's instalments fall due unpaid.
        for month in end + 1..end + 12 {
            path.pay(month, 0., 0., 0., 0.).unwrap();
        }
        path.close_tax_year(end + 12, 1., false);
        near(path.pending(), first);
    }
    near(b.pending(), full.pending());
}

#[test]
fn the_estate_uses_the_exemption_without_changing_the_living_bill() {
    let o = opening(vec![lot(Asset::Stock, 1_000_000., 1_000_000., 0.)]);
    let living = due([
        Filer {
            canada_gain: 1_000_000.into(),
            ..Filer::default()
        },
        Filer::default(),
    ]);
    let mut ledger = book(&o, &rules(), &owner_opening(&[Some(0)]));
    let estate = ledger.close_tax_year(11, 1., true);
    let final_tax = 1_000_000. - estate;
    assert!(
        final_tax > 0. && final_tax < living,
        "{final_tax} vs {living}"
    );
    assert_eq!(ledger.pending(), 0.);
}

#[test]
fn leave_is_reported_by_owner_and_net_cash_is_not_deposited_twice() {
    let o = opening(vec![lot(Asset::Bond, 100_000., 100_000., 100_000.)]);
    let mut b = book(&o, &rules(), &owner_opening(&[Some(0)]));
    let leave = Filer {
        wages: dollars(10_000),
        parental_ei: 30_000.into(),
        qualifying_top_up: 10_000.into(),
        ..Filer::default()
    };
    let annual = |f| due([Filer::default(), f]);
    let tax = annual(leave);
    assert!(
        tax > annual(Filer {
            parental_ei: Decimal::ZERO,
            ..leave
        })
    );
    assert!(
        tax < annual(Filer {
            wages: dollars(20_000),
            qualifying_top_up: Decimal::ZERO,
            ..leave
        })
    );
    b.record_wages(
        0,
        1.,
        Some([
            Wages::default(),
            Wages {
                cad: 10_000.,
                usd: 0.,
            },
        ]),
    );
    b.record_income(
        1.,
        Some([
            IncomeTax::default(),
            IncomeTax {
                parental_ei_cad: 30_000.,
                qualifying_top_up_cad: 10_000.,
                withheld: Withheld {
                    canada: Wages {
                        usd: 0.,
                        cad: 8_000.,
                    },
                    ..Withheld::default()
                },
                ..IncomeTax::default()
            },
        ]),
    );
    near(b.available(), 100_000.);
    b.close_tax_year(11, 1., false);
    near(b.pending(), tax - 8_000.);
    // The year's balance falls due in April, a refund here, deposited once.
    for month in 12..23 {
        b.pay(month, 0., 0., 0., 0.).unwrap();
    }
    b.close_tax_year(23, 1., false);
    near(b.pending() - (b.total() - 100_000.), tax - 8_000.);
}
