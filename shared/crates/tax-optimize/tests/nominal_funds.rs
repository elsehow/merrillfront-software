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

/// Within the cents the proved books round to: each of the 25 lots a sale
/// takes (the purchase and 24 reinvested distributions) has its proceeds
/// rounded to a cent and its cost rounded down to one.
#[track_caller]
fn close_to_cents(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() <= 25. * 0.02,
        "actual={actual}, expected={expected}"
    );
}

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
                cash: Currency::from_f64(if id == cash { 500_000. } else { 100_000. }),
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
        sim::MockSampler::by_phase(emissions),
        policy,
        turns,
        book,
    )
    .with_rebalance_policy(1., 1)
    // On the proved books, which keep nominal cents while the lots are
    // re-expressed in each month's purchasing power.
    .with_proved_books(true)
    .with_currency_policy(sim::currency_accounting::CurrencyPolicy {
        initial_cad_to_usd: 0.8,
        expected_us_inflation_annual: 0.,
        expected_ca_inflation_annual: 0.,
    });
    let result = runner
        .run_path_with_rewriter(&prior, 19, &mut make_rewriter())
        .unwrap();
    let mut continued_rewriter = make_rewriter();
    let mut session = runner.begin_path_with_rewriter(&prior, 19, &mut continued_rewriter);
    // Pause before/after the January settlement and at the liquidation month.
    // Inflation, loss banks, tax debt and the policy must survive unchanged.
    for chunk in [0, 1, 11, 1, 11, 1] {
        session.advance(chunk).unwrap();
    }
    let continued = session.finish().unwrap().0;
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
    let compact = compact_runner
        .run_path_with_rewriter(&prior, 19, &mut make_rewriter())
        .unwrap();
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
        serde_json::to_value(scoring::trade_value::observe(&view).unwrap()).unwrap()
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
    let mut reference = NominalYearThreader::new(banks, carry)
        .with_household(tax_optimize::household_from_log(&prior).unwrap());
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
        tax::engine::tally_form_lines(&mut us, member);
        tax::engine::tally_form_lines(&mut ca, member);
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
    // The liquidation month, January 2028, is decided before its 25%
    // inflation is drawn, at December's price level 1.0. Each earlier year's
    // tax is the same nominal `tax` (2026's, paid at January 2027's 1.25, left
    // the cash account its real 500,000 less tax / 1.25). The decision keeps
    // 2027's tax back, projected at 1.0, and spends the rest of the cash and
    // the fund (100,000 nominal, 100,000 real at 1.0). The withdrawal is
    // drawn from the two in proportion, so each keeps its share of the
    // reserve: the fund keeps tax * 100,000 / spendable ($979.82 nominal).
    // January's inflation leaves the cash its real value and the fund its
    // nominal one; the settlement pays 2027's tax at 1.25 from the cash
    // alone, which keeps tax * (cash / spendable - 0.8) real ($186.82). The
    // fund's remainder stays invested, paying its 3% and 0.5% each month to
    // the horizon, January 2029.
    //
    // Each year's tax, from the law: the member, 55 and 56, files alone.
    // US: 36,000 of a US fund's dividends; its 6,000 of capital gain
    // distributions (§852(b)(3)) are absorbed by the 20,000 short-term loss
    // carried in, which leaves 3,000 for §1211(b): AGI 33,000, taxable
    // income 33,000 - 16,100 = 16,900; 12,400 * 10% + 4,500 * 12% = 1,780.
    // Canada: all 42,000 is income from a US fund (s. 12(1)(k)), CAD 52,500
    // at USD 0.80: federal 52,500 * 14% - 16,452 * 14% = 5,046.72; BC
    // 2,820.328 + 2,137 * 7.7% - 13,216 * 5.6% = 2,244.781; CAD 7,291.501,
    // USD 5,833.19 in the engine's cents.
    // Canada credits the US tax on the US fund's dividends, at most 15% of
    // them (Art. XXIV(4)(a), X(2)(b)), and none on the capital gain
    // distributions, which the US could not tax a resident who is not a
    // citizen (Art. XIII(4)); the US credits nothing back (XXIV(4)(b)), its
    // tax being under that 15%. The US tax an item bears is its share of the
    // regular tax by its income, of gross income with the gains net of the
    // capital losses that absorb them: s. 126(1)(b)(i) measures a country's
    // income as the qualifying incomes in excess of the qualifying losses,
    // and (7)(d) leaves out of non-business-income tax the tax due only by
    // citizenship that "cannot reasonably be regarded as attributable to
    // income from a source outside Canada". The loss carried in
    // absorbs all 6,000 of the distributions, which bear none: all 1,780 is
    // the dividends' (1,780 * 36,000 / (42,000 - 6,000)). That is under 15%
    // of them (5,400) and Canada's federal limit (4,037.38 of federal tax,
    // USD, times 36,000 / 42,000 = 3,460.61), so Canada credits all of it:
    // 1,780 + 5,833.19 - 1,780 = 5,833.19. (Split by gross income, as
    // before, the dividends bore 1,525.71 and the year 6,087.48.)
    let tax = expected_tax / 2.;
    close(tax, 5833.19);
    let cash_at_liquidation = 500_000. - tax / 1.25;
    let spendable = cash_at_liquidation + 100_000.;
    let kept_in_fund = tax * 100_000. / spendable;
    let kept_in_cash = tax * (cash_at_liquidation / spendable - 0.8);
    if liquidate {
        close(kept_in_fund, 979.8190);
        close(kept_in_cash, 186.8190);
    }
    // Only the taxable fund emits these observations: 24 months on its
    // 100,000, and, liquidated, 13 more on the remainder.
    assert_eq!(payouts.len(), if liquidate { 74 } else { 50 });
    for &(at, facet, nominal) in &payouts {
        let (ordinary, capital) = if liquidate && at.year() >= 2028 {
            (0.03 * kept_in_fund, 0.005 * kept_in_fund)
        } else {
            (3_000., 500.)
        };
        close(
            nominal,
            if facet == TaxFacet::OrdinaryDividendUS {
                ordinary
            } else {
                capital
            },
        );
    }
    // No double-counted distributions, wrapper leakage or real-dollar tax
    // subtraction from nominal wealth. January closes at a 1.25 price level.
    // The existing cash-account contract has zero REAL return; both funds have
    // zero NOMINAL total return. Tax payments occur at the January price.
    if liquidate {
        close(
            result.portfolio_state.account(&fund).unwrap().balance(),
            kept_in_fund / 1.25,
        );
        close(
            result.portfolio_state.total_balance(),
            (100_000. + kept_in_fund) / 1.25 + kept_in_cash,
        );
        close(
            result.portfolio_state.net_worth_f64(),
            result.portfolio_state.total_balance()
                - report.unpaid_nominal_usd.to_f64_lossy() / 1.25,
        );
        // Zero nominal total return: the fund's value stayed its $100,000
        // purchase while its basis grew by the $84,000 of reinvested cash. The
        // spending sale sells all but `kept_in_fund` of it, at December's 1.0,
        // so it realizes that fraction of the reinvested loss. January's
        // reinvested distribution, bought the same day, replaces some of the
        // shares sold: that part of the loss is deferred into it, by the US
        // wash-sale rule and Canada's superficial-loss rule alike (its
        // reversal, read below). This checks basis conservation against cash
        // income, not another lot-tax fold.
        let sold = 1. - kept_in_fund / 100_000.;
        // The sale is priced at the whole-cent quote of a share, which the
        // synthetic fund prices at $100 to start (`proved`, `Step.priced`):
        // December's $42.526 a share (0.965^24) sells at $42.53.
        let price = 100. * 0.965_f64.powi(24);
        let quoted = sold * 100_000. / price * ((price * 100.).round() / 100. - price);
        let mut us_gain = 0.;
        let mut ca_gain = 0.;
        let mut us_deferred = 0.;
        let mut ca_deferred = 0.;
        for event in result.log.iter() {
            if let Ok((
                CashflowEvent::IncomeObserved {
                    id,
                    amount,
                    facets,
                    at,
                    ..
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
                // Spending sales are decided and made at December's 1.0; the
                // deferral is matched at January's close, 1.25. Both receipts
                // reconstruct nominal amounts at their own source price level.
                assert!(matches!(valuation.usd_price_level(), level
                    if level == Decimal::ONE || level == Decimal::new(125, 2)));
                let nominal = amount.to_f64_lossy() * valuation.usd_price_level().to_f64().unwrap();
                let deferred = if id == "wash_sale_reversal" {
                    nominal
                } else {
                    0.
                };
                if facets.tax == TaxFacet::RealizedGainCA {
                    ca_gain += nominal;
                    ca_deferred += deferred;
                } else {
                    us_gain += nominal;
                    us_deferred += deferred;
                }
            }
        }
        // The replacement is the January distribution, 3.5% of the remainder,
        // bought at its 0.965^25 price: fewer shares than that, each deferring
        // less than its $1 cost.
        let replaced = 0.035 * kept_in_fund / 0.965_f64.powi(25);
        assert!(us_deferred > 0. && us_deferred < replaced);
        assert!(ca_deferred > 0. && ca_deferred < replaced / 0.8);
        close_to_cents(us_gain, -sold * 84_000. + quoted + us_deferred);
        close_to_cents(ca_gain, -sold * 84_000. / 0.8 + quoted / 0.8 + ca_deferred);
        let settled = report.years.last().unwrap();
        close(settled.assessed.as_nominal().total().to_f64_lossy(), 0.);
        close_to_cents(
            settled
                .us_loss_carryover_nominal
                .short_term()
                .to_f64_lossy()
                + settled.us_loss_carryover_nominal.long_term().to_f64_lossy(),
            // 2028's capital distributions, twelve on the remainder, consume
            // loss; its ordinary income remains below the standard deduction,
            // consuming no loss bank.
            2_000. + sold * 84_000. - quoted - us_deferred - 12. * 0.005 * kept_in_fund,
        );
        close_to_cents(
            settled.ca_loss_banks_nominal[&member]
                .balance()
                .to_f64_lossy(),
            8_000. + 0.5 * (sold * 84_000. / 0.8 - quoted / 0.8 - ca_deferred),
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
