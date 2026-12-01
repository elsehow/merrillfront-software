//! Fund growth → source-valued income → nominal annual tax → paid cash.
//! Independent annual inputs; no household data, market calibration or MC study.
use cashflow::{CashflowEvent, TaxFacet};
use domain::{
    AccountType, YearMonth,
    currency::{CAD, Currency, CurrencyFacet, ExchangeRate, USD},
    id::{AccountId, EventId, HouseholdId, MemberId},
    rate::ReturnRate,
    sex::Sex,
    symbol::Symbol,
};
use events::EventLog;
use market::historical::fund_history::{FundMonth, ReinvestedMonth};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use sim::{
    Column, MCRunner, PortfolioState,
    account_market::{AccountMarkets, BondCoverage, CapitalDistributionTax, IncomeKind, Route},
    dated_market::DatedMarket,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use strategy::conditional_plan::{
    Assumptions, Forecast, ForecastPolicy,
    native::NativePolicy,
    schedule::{Actor, Schedule},
};
use tax::{
    AnnualReturn, Jurisdiction, TaxYear,
    ca::CaLossCarryforward,
    lines,
    numeraire::{NominalAnnualReturn, TableIndices},
    us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover},
};
use tax_optimize::{
    TaxSettlementRewriter,
    nominal_report::{NominalReportPolicy, replay},
    settlement_rewriter::AnnualOpeningTableIndex,
    threader::NominalYearThreader,
};
use testkit::{append_birthed, append_founded, ingest_actor, ts, ymd};

#[track_caller]
fn close(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() < 0.0001,
        "actual={actual}, expected={expected}"
    );
}

#[test]
fn fund_distributions_reconcile_nominal_tax_carries_and_cash_across_two_years() {
    fund_scenario(false, false);
}

#[test]
fn fund_liquidation_preserves_reinvested_basis_and_both_loss_banks() {
    fund_scenario(true, false);
}

#[test]
fn retained_pension_total_returns_preserve_household_tax_and_reservation() {
    for liquidate in [false, true] {
        fund_scenario(liquidate, true);
    }
}

fn fund_scenario(liquidate: bool, retained_pension: bool) {
    let start = ts(2026, 1);
    let member = MemberId::new();
    let mut prior = EventLog::in_memory();
    append_founded(
        &mut prior,
        HouseholdId::new(),
        member,
        start,
        &ingest_actor(),
    );
    append_birthed(
        &mut prior,
        member,
        ymd((1971, 1, 1)),
        Sex::Male,
        start,
        &ingest_actor(),
    );
    if liquidate {
        prior
            .append(cashflow::codec::encode(
                &CashflowEvent::ExpensePlanned {
                    id: "liquidation".into(),
                    category: "essential".into(),
                    payer: member,
                    amount: Currency::from_f64(1_000_000.),
                    planned_for: ymd((2028, 1, 1)),
                    facets: cashflow::FacetBag {
                        category: cashflow::CategoryFacet::Essential,
                        path_dependence: cashflow::PathDependenceFacet::Independent,
                        tax: TaxFacet::TaxFree,
                        social_insurance: cashflow::SocialInsuranceFacet::None,
                        currency: CurrencyFacet::Usd,
                    },
                },
                EventId::new(),
                start,
                start,
                ingest_actor(),
            ))
            .unwrap();
    }
    let [cash, fund, pension] = [0, 1, 2].map(|i| AccountId::from_path_local(0, i));
    let types = BTreeMap::from([
        (cash, AccountType::Cash),
        (fund, AccountType::Taxable),
        (pension, AccountType::Plan457b),
    ]);
    let mut accounts = BTreeMap::new();
    let mut holdings = portfolio::Holdings::default();
    for (&id, &kind) in &types {
        let opened = portfolio::AccountEvent::Opened {
            id,
            legal_owners: BTreeSet::from([member]),
            tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
            account_type: kind,
            brokerage: None,
            opened_at: start.date(),
            currency: CurrencyFacet::Usd,
        };
        prior
            .append(portfolio::build_account_event(
                &opened,
                EventId::new(),
                start,
                ingest_actor(),
            ))
            .unwrap();
        accounts.insert(
            id,
            portfolio::Account {
                id,
                legal_owners: BTreeSet::from([member]),
                tax_attribution: domain::tax_attribution::TaxAttribution::SoleOwner(member),
                account_type: kind,
                brokerage: None,
                closed_at: None,
                opened_at: start.date(),
                currency: CurrencyFacet::Usd,
            },
        );
        holdings.per_account.insert(
            id,
            portfolio::AccountHoldings {
                balance: Currency::from_f64(if id == cash { 500_000. } else { 100_000. }),
                lots: vec![],
            },
        );
    }
    let mut book = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
    // The synthetic purchases happen at the declared opening FX, not parity.
    book.set_cad_to_usd(Some(ExchangeRate::new(Decimal::new(8, 1), start)));
    let mut counter = 0;
    for id in [fund, pension] {
        book.apply_rebalance(&id, 100_000., 0., start.date(), 19, &mut counter);
        close(book.account(&id).unwrap().bond.value(), 100_000.);
    }
    // Each calendar year has inflation followed by an equal reversal. A fund's
    // nominal total return is zero, with 3% ordinary and 0.5% capital cash each
    // month. Reinvestment is already included in total return: no extra wealth.
    let calendar: Vec<_> = (1..=12).map(|m| YearMonth::new(2020, m).unwrap()).collect();
    let inflation: Vec<_> = (1..=12)
        .map(|m| match m {
            1 => 0.25,
            12 => -0.2,
            _ => 0.,
        })
        .collect();
    let columns = [
        ("SYNTH_STOCKS", vec![0.; 12]),
        ("SYNTH_BONDS", vec![0.; 12]),
        ("SYNTH_BOND_INTEREST", vec![0.; 12]),
        (sim::inflation::US_CONTRACT, inflation.clone()),
        (sim::inflation::CA_CONTRACT, inflation),
        // SYNTH_CADUSD is CAD per USD, so 1.25 means USD 0.80 per CAD.
        ("SYNTH_CADUSD", vec![1.25; 12]),
    ]
    .into_iter()
    .map(|(symbol, values)| Column::Sampled {
        symbol: Symbol::new(symbol),
        series: values
            .into_iter()
            .map(|v| ReturnRate::new(Decimal::try_from(v).unwrap()))
            .collect(),
    })
    .collect();
    let history: Vec<_> = calendar
        .iter()
        .map(|month| FundMonth {
            month: *month,
            nominal_total_return: 0.,
            distribution_yield: 0.03,
            capital_gain_distribution_yield: 0.005,
            quoted_price_return: -0.035,
        })
        .collect();
    let deck = DatedMarket::new(calendar, columns)
        .unwrap()
        .with_observed_fund("TEST", &history)
        .unwrap();
    let deck = if retained_pension {
        deck.with_reinvested_months(
            "PENSION",
            &history
                .iter()
                .map(|r| ReinvestedMonth {
                    month: r.month,
                    nominal_total_return: r.nominal_total_return,
                })
                .collect::<Vec<_>>(),
        )
        .unwrap()
    } else {
        // Distinct synthetic securities: the reserved account's purchases are
        // not replacement shares of the taxable fund. Identical realized
        // returns in this deterministic path do not establish tax identity.
        deck.with_observed_fund("PENSION", &history).unwrap()
    };
    let markets = Arc::new(
        AccountMarkets::new(
            &deck,
            BTreeMap::from([
                (
                    fund,
                    Route::BondFund {
                        fund: "TEST".into(),
                        income: IncomeKind::OrdinaryDividendUs,
                        capital_distributions: Some(
                            CapitalDistributionTax::UsRicLongTermCaForeignIncome,
                        ),
                    },
                ),
                (
                    pension,
                    if retained_pension {
                        Route::ReinvestingBondFund {
                            fund: "PENSION".into(),
                        }
                    } else {
                        Route::ReinvestingFund {
                            fund: "PENSION".into(),
                        }
                    },
                ),
            ]),
        )
        .unwrap()
        .with_bond_coverage(BondCoverage::RequireNamed),
    );
    let months = if liquidate { 37 } else { 25 };
    let turns = test_support::monthly_turns((2026, 1), months);
    // A deterministic replay of the joined columns isolates accounting from
    // random sampling. The production sampler consumes these same fund legs.
    let emissions = turns
        .iter()
        .enumerate()
        .flat_map(|(i, at)| {
            deck.columns().iter().map(move |column| {
                let Column::Sampled { symbol, series } = column else {
                    unreachable!()
                };
                market::codec::encode(
                    &market::MarketEvent::ReturnsObserved {
                        symbol: symbol.clone(),
                        return_: series[i % 12],
                    },
                    EventId::new(),
                    *at,
                    *at,
                    ingest_actor(),
                )
            })
        })
        .collect();
    let mut essential = vec![0.; months];
    if liquidate {
        essential[24] = 1_000_000.;
    }
    let forecast = ForecastPolicy::new(
        Forecast {
            income: vec![0.; months],
            essential,
            flexible: vec![0.; months],
        },
        700_000.,
        Assumptions {
            gamma: 0.79,
            stock_monthly: 0.,
            bond_monthly: 0.,
            stock_annual_log_variance: 0.03,
        },
    )
    .unwrap();
    let schedule = Schedule::new(
        Actor {
            policy: &forecast,
            housing: None,
        },
        vec![],
    )
    .unwrap();
    let policy = NativePolicy::new(schedule, start)
        .unwrap()
        .with_account_markets(markets)
        .with_observed_forecast(true)
        .unwrap();
    let banks = BTreeMap::from([(member, CaLossCarryforward::new(Currency::from_f64(8_000.)))]);
    let carry = UsCapitalLossCarryover::new(Currency::from_f64(20_000.), Currency::zero());
    let tables = AnnualOpeningTableIndex {
        bc_indexation: Default::default(),
        opening_year: 2026,
        opening_index: TableIndices::BASE,
    };
    let make_rewriter = || {
        TaxSettlementRewriter::new_nominal(types.clone(), banks.clone(), carry, tables)
            .with_tax_forecast(true)
    };
    let runner = MCRunner::with_strategy_and_portfolio(
        sim::MockSampler::new(emissions),
        policy,
        turns,
        book,
    )
    .with_rebalance_policy(1., 1)
    .with_currency_policy(sim::currency_accounting::CurrencyPolicy {
        initial_cad_to_usd: 0.8,
        expected_us_inflation_annual: 0.,
        expected_ca_inflation_annual: 0.,
    });
    let result = runner.run_path_with_rewriter(&prior, 19, &mut make_rewriter());
    let mut continued_rewriter = make_rewriter();
    let mut session = runner.begin_path_with_rewriter(&prior, 19, &mut continued_rewriter);
    // Pause before/after the January settlement and at the liquidation month.
    // Inflation, loss banks, tax debt and the policy must survive unchanged.
    for chunk in [0, 1, 11, 1, 11, 1] {
        session.advance(chunk);
    }
    let continued = session.finish().0;
    assert_eq!(
        continued.log.iter().collect::<Vec<_>>(),
        result.log.iter().collect::<Vec<_>>()
    );
    assert_eq!(continued.portfolio_state, result.portfolio_state);
    assert_eq!(continued.currency, result.currency);
    assert_eq!(
        continued.realized_price_level_by_month,
        result.realized_price_level_by_month
    );
    let compact_runner = runner.with_compact_trade_log();
    let compact = compact_runner.run_path_with_rewriter(&prior, 19, &mut make_rewriter());
    assert!(result.forensic_sales);
    assert!(!compact.forensic_sales);
    assert_eq!(compact.portfolio_state, result.portfolio_state);
    assert_eq!(compact.currency, result.currency);
    assert_eq!(
        compact.realized_price_level_by_month,
        result.realized_price_level_by_month
    );
    let retained = result
        .log
        .iter()
        .filter(|env| {
            !matches!(
                portfolio::codec::trade::decode(env),
                Ok(portfolio::TradeEvent::Sell { .. })
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(compact.log.iter().collect::<Vec<_>>(), retained);
    if liquidate {
        assert!(
            compact.log.len() < result.log.len(),
            "exercise actual omitted sales"
        );
    }
    let mut full_scratch = sim::runner::CompletedPathScratch::new();
    let mut compact_scratch = sim::runner::CompletedPathScratch::new();
    assert_eq!(
        scoring::score_path(
            &compact_runner.view_for_completed_path(&compact, &mut compact_scratch)
        ),
        scoring::score_path(&compact_runner.view_for_completed_path(&result, &mut full_scratch)),
    );
    let report = replay(
        &result,
        &NominalReportPolicy {
            table_index: tables,
            withholding_rates: BTreeMap::new(),
            initial_ca_loss_banks: banks.clone(),
            initial_us_carryover: carry,
            tax_fx_pinned: false,
        },
    )
    .unwrap();
    let compact_report = replay(
        &compact,
        &NominalReportPolicy {
            table_index: tables,
            withholding_rates: BTreeMap::new(),
            initial_ca_loss_banks: banks.clone(),
            initial_us_carryover: carry,
            tax_fx_pinned: false,
        },
    )
    .unwrap();
    assert_eq!(format!("{report:?}"), format!("{compact_report:?}"));
    let observe = |path| {
        let mut scratch = sim::runner::CompletedPathScratch::new();
        let view = compact_runner.view_for_completed_path(path, &mut scratch);
        serde_json::to_value(scoring::trade_value::observe(&view, 0.02, &[], &[]).unwrap()).unwrap()
    };
    assert_eq!(observe(&compact), observe(&result));
    // The opening January also settles the empty preceding tax year. It must
    // not consume a loss bank when there is no income to offset.
    assert_eq!(
        report.years.iter().map(|y| y.year).collect::<Vec<_>>(),
        if liquidate {
            vec![2025, 2026, 2027, 2028]
        } else {
            vec![2025, 2026, 2027]
        }
    );
    let opening = &report.years[0];
    close(opening.assessed.as_nominal().total().to_f64_lossy(), 0.);
    close(opening.cash_paid_nominal_usd.to_f64_lossy(), 0.);
    close(
        opening
            .us_loss_carryover_nominal
            .short_term()
            .to_f64_lossy(),
        20_000.,
    );
    close(
        opening.ca_loss_banks_nominal[&member]
            .balance()
            .to_f64_lossy(),
        8_000.,
    );
    let mut reference = NominalYearThreader::new(banks, carry);
    let mut expected_tax = 0.;
    for (i, observed) in report.years.iter().skip(1).take(2).enumerate() {
        let year = 2026 + i as i32;
        let mut us = AnnualReturn::<USD>::empty(TaxYear(year), Jurisdiction::Us);
        us.line_items.insert(
            lines::US_1040_LINE_3B_DOMESTIC.into(),
            Currency::from_f64(36_000.),
        );
        us.line_items.insert(
            lines::US_1040_SCH_D_LONG_TERM.into(),
            Currency::from_f64(6_000.),
        );
        let mut ca = AnnualReturn::<CAD>::empty(TaxYear(year), Jurisdiction::Ca);
        ca.line_items.insert(
            lines::CA_T1_LINE_12100_FOREIGN.into(),
            Currency::new(Decimal::from(42_000) / Decimal::new(8, 1)),
        );
        let expected = reference
            .settle(
                &NominalAnnualReturn::from_nominal(us),
                &BTreeMap::from([(member, NominalAnnualReturn::from_nominal(ca))]),
                &BTreeSet::new(),
                FilingStatus::Single,
                tax::fx::cad_to_usd_rate_from_level(Decimal::new(125, 2)),
                TableIndices::BASE,
            )
            .unwrap();
        close(
            observed.assessed.as_nominal().total().to_f64_lossy(),
            expected.as_nominal().total().to_f64_lossy(),
        );
        for (actual, wanted) in [
            (
                observed.assessed.as_nominal().us_paid,
                expected.as_nominal().us_paid,
            ),
            (
                observed.assessed.as_nominal().ca_paid,
                expected.as_nominal().ca_paid,
            ),
            (
                observed.assessed.as_nominal().ftc,
                expected.as_nominal().ftc,
            ),
        ] {
            close(actual.to_f64_lossy(), wanted.to_f64_lossy());
        }
        assert_eq!(observed.year, year);
        assert_eq!(observed.settlement_cad_to_usd, Decimal::new(8, 1));
        close(
            observed
                .us_loss_carryover_nominal
                .short_term()
                .to_f64_lossy(),
            if i == 0 { 11_000. } else { 2_000. },
        );
        close(
            observed.ca_loss_banks_nominal[&member]
                .balance()
                .to_f64_lossy(),
            8_000.,
        );
        if liquidate {
            // The deliberately unaffordable expense may leave tax debt. It
            // must remain owed, not become a tax saving or a pension draw.
            close(
                observed.cash_paid_nominal_usd.to_f64_lossy()
                    + observed.unpaid_nominal_usd.to_f64_lossy(),
                expected.as_nominal().total().to_f64_lossy(),
            );
        } else {
            close(
                observed.cash_paid_nominal_usd.to_f64_lossy(),
                expected.as_nominal().total().to_f64_lossy(),
            );
            close(observed.unpaid_nominal_usd.to_f64_lossy(), 0.);
        }
        expected_tax += expected.as_nominal().total().to_f64_lossy();
    }
    let payouts: Vec<_> = result
        .log
        .iter()
        .filter_map(|e| cashflow::codec::decode_with_valuation(e).ok())
        .filter_map(|(event, valuation)| match event {
            CashflowEvent::IncomeObserved {
                amount, facets, at, ..
            } if matches!(
                facets.tax,
                TaxFacet::OrdinaryDividendUS | TaxFacet::CapitalGainDistributionUS
            ) =>
            {
                Some((
                    at,
                    facets.tax,
                    amount.to_f64_lossy() * valuation.unwrap().usd_price_level().to_f64().unwrap(),
                ))
            }
            _ => None,
        })
        .collect();
    // Only the taxable fund emits these observations. The tax reserve keeps a
    // small remainder invested through January growth before settlement sells
    // it, so liquidation also has a final partial distribution pair.
    assert_eq!(payouts.len(), 50);
    let mut final_ordinary = 0.;
    let mut final_capital = 0.;
    for &(at, facet, nominal) in &payouts {
        if liquidate && at.year() == 2028 {
            assert_eq!(at, ymd((2028, 1, 1)));
            assert!(nominal > 0. && nominal < 500.);
            if facet == TaxFacet::OrdinaryDividendUS {
                final_ordinary += nominal;
            } else {
                final_capital += nominal;
            }
        } else {
            close(
                nominal,
                if facet == TaxFacet::OrdinaryDividendUS {
                    3_000.
                } else {
                    500.
                },
            );
        }
    }
    if liquidate {
        close(final_ordinary, 6. * final_capital); // Declared 3% / 0.5% cash yields.
    }
    // No double-counted distributions, wrapper leakage or real-dollar tax
    // subtraction from nominal wealth. January closes at a 1.25 price level.
    // The existing cash-account contract has zero REAL return; both funds have
    // zero NOMINAL total return. Tax payments occur at the January price.
    if liquidate {
        close(result.portfolio_state.account(&fund).unwrap().balance(), 0.);
        close(result.portfolio_state.total_balance(), 100_000. / 1.25);
        close(
            result.portfolio_state.net_worth_f64(),
            (100_000. - report.unpaid_nominal_usd.to_f64_lossy()) / 1.25,
        );
        // Zero nominal total return: aggregate proceeds still equal the
        // $100,000 purchase. Hence the loss must equal ALL reinvested cash,
        // including the tax reserve's last partial distribution. This checks
        // basis conservation against cash income, not another lot-tax fold.
        let reinvested = 84_000. + final_ordinary + final_capital;
        let mut us_gain = 0.;
        let mut ca_gain = 0.;
        for event in result.log.iter() {
            if let Ok((
                CashflowEvent::IncomeObserved {
                    amount, facets, at, ..
                },
                valuation,
            )) = cashflow::codec::decode_with_valuation(event)
                && matches!(
                    facets.tax,
                    TaxFacet::RealizedLTCGUS | TaxFacet::RealizedSTCGUS | TaxFacet::RealizedGainCA
                )
            {
                assert_eq!(at, ymd((2028, 1, 1)));
                let valuation = valuation.expect("sale must retain its source valuation");
                // Spending sales precede January growth; settlement funding
                // follows it. Both receipts must reconstruct nominal losses
                // at their own source price level, not the final snapshot's.
                assert!(matches!(valuation.usd_price_level(), level
                    if level == Decimal::ONE || level == Decimal::new(125, 2)));
                let nominal = amount.to_f64_lossy() * valuation.usd_price_level().to_f64().unwrap();
                if facets.tax == TaxFacet::RealizedGainCA {
                    ca_gain += nominal;
                } else {
                    us_gain += nominal;
                }
            }
        }
        close(us_gain, -reinvested);
        close(ca_gain, -reinvested / 0.8);
        let settled = report.years.last().unwrap();
        close(settled.assessed.as_nominal().total().to_f64_lossy(), 0.);
        close(
            settled
                .us_loss_carryover_nominal
                .short_term()
                .to_f64_lossy()
                + settled.us_loss_carryover_nominal.long_term().to_f64_lossy(),
            // The final capital distribution consumes loss; ordinary income
            // remains below the standard deduction, consuming no loss bank.
            2_000. + reinvested - final_capital,
        );
        close(
            settled.ca_loss_banks_nominal[&member]
                .balance()
                .to_f64_lossy(),
            8_000. + 0.5 * reinvested / 0.8,
        );
    } else {
        close(
            result.portfolio_state.total_balance(),
            500_000. + (200_000. - expected_tax) / 1.25,
        );
    }
    close(
        result.portfolio_state.account(&pension).unwrap().balance() * 1.25,
        100_000.,
    );
    assert!(!result.portfolio_state.can_fund(&pension));
}
