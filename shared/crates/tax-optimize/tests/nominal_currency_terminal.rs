//! Two synthetic turns through both runners: source cash -> final assessment
//! -> payment -> independently replayed post-tax estate. No study futures.
use cashflow::{CashflowEvent, TaxFacet, accounting::AccountingValuation};
use domain::{
    AccountType,
    currency::{CAD, Currency, CurrencyFacet, USD},
    id::{AccountId, EventId, HouseholdId, MemberId},
    rate::ReturnRate,
    sex::Sex,
    symbol::Symbol,
    tax_attribution::TaxAttribution,
};
use events::{EventLog, StrategyId};
use rust_decimal::Decimal;
use sim::{
    FrozenDriver, MCRunner, MockSampler, PortfolioState, ReplayChain, Strategy, StrategyView,
};
use std::collections::{BTreeMap, BTreeSet};
use tax::{
    AnnualReturn, Jurisdiction, TaxYear,
    ca::currency::usd_cash::{Book, Custody},
    engine::native::{Rate, TaxDates, TaxEvidence},
    lines,
    numeraire::{NominalAnnualReturn, NominalReturnProjection, PriceLevel},
    us::{federal::FilingStatus, loss_carryover::UsCapitalLossCarryover},
};
use tax_optimize::{
    TaxSettlementRewriter,
    nominal_report::{NominalReportPolicy, replay, replay_native},
    settlement_rewriter::AnnualOpeningTableIndex,
    threader::NominalYearThreader,
};
use testkit::{append_birthed, append_founded, ingest_actor, ts, ymd};

#[derive(Clone, Copy)]
struct Hold;
impl Strategy for Hold {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("terminal-currency-test".into())
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: StrategyView>(
        &self,
        _: &V,
        _: &(),
        _: domain::time::Timestamp,
        _: u64,
    ) -> Vec<sim::Action> {
        vec![]
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        mut state: PortfolioState,
        _: &(),
        _: &[sim::Action],
        view: &V,
        _: domain::time::Timestamp,
    ) -> PortfolioState {
        if view.household().n_alive_members() != 0 {
            state.grow_with_nominal_contracts(
                0.,
                0.,
                view.market().observed_inflation().unwrap(),
                &BTreeMap::new(),
            );
        }
        state
    }
}

#[test]
fn terminal_currency_gain_is_assessed_once_and_payment_reconciles_in_both_runners() {
    scenario(75_000, 325_000, 323_800, Family::Single, false);
}

#[test]
fn terminal_currency_loss_joins_the_same_annual_pool() {
    scenario(500_000, -100_000, -100_800, Family::Single, false);
}

#[test]
fn inherited_cash_is_taxed_to_survivor_without_inheriting_decedents_currency_loss() {
    scenario(75_000, 325_000, 324_800, Family::Spouses, false);
}

#[test]
#[should_panic(expected = "non-spousal currency inheritance requires beneficiary accounting")]
fn continuing_nonspousal_estate_is_not_silently_treated_as_the_decedent() {
    scenario(75_000, 325_000, 323_800, Family::Unmarried, false);
}

#[test]
fn bound_reserve_keeps_terminal_tax_and_inherited_cost_consistent() {
    scenario(75_000, 325_000, 323_800, Family::Single, true);
    scenario(500_000, -100_000, -100_800, Family::Single, true);
    scenario(75_000, 325_000, 324_800, Family::Spouses, true);
}

#[derive(Clone, Copy, PartialEq)]
enum Family {
    Single,
    Spouses,
    Unmarried,
}

fn scenario(cost_cad: i64, terminal_gain: i64, annual_net: i64, family: Family, reserve: bool) {
    scenario_native(
        cost_cad,
        terminal_gain,
        annual_net,
        family,
        reserve,
        CurrencyFacet::Usd,
        false,
    );
}

#[test]
fn cad_currency_terminal_and_spousal_inheritance_do_not_realize_us_gain() {
    for family in [Family::Single, Family::Spouses] {
        scenario_native(60_000, 0, 0, family, false, CurrencyFacet::Cad, false);
    }
}

#[test]
#[should_panic(expected = "non-spousal currency inheritance requires beneficiary accounting")]
fn cad_currency_cannot_continue_with_a_dead_tax_owner() {
    scenario_native(
        60_000,
        0,
        0,
        Family::Unmarried,
        false,
        CurrencyFacet::Cad,
        false,
    );
}

#[test]
fn dated_native_assessment_debits_terminal_cad_cash_and_replays_both_runners() {
    scenario_native(
        60_000,
        0,
        0,
        Family::Single,
        false,
        CurrencyFacet::Cad,
        true,
    );
}

fn scenario_native(
    cost_cad: i64,
    terminal_gain: i64,
    annual_net: i64,
    family: Family,
    reserve: bool,
    currency: CurrencyFacet,
    dated: bool,
) {
    // The January native opening has no assessed history for 2025.
    let (year, month) = if dated { (2026, 1) } else { (2027, 10) };
    let start = ts(year, month);
    let death = ts(year, month + 1);
    let owner = MemberId::new();
    let partner = MemberId::new();
    let terminal_owner = if family == Family::Spouses {
        partner
    } else {
        owner
    };
    let household = HouseholdId::new();
    let accounts = [AccountId::new(), AccountId::new()];
    let mut prior = EventLog::in_memory();
    append_founded(&mut prior, household, owner, start, &ingest_actor());
    append_birthed(
        &mut prior,
        owner,
        ymd((1970, 1, 1)),
        Sex::Male,
        start,
        &ingest_actor(),
    );
    if family != Family::Single {
        testkit::append_partner_added(&mut prior, household, partner, start, &ingest_actor());
        append_birthed(
            &mut prior,
            partner,
            ymd((1971, 1, 1)),
            Sex::Female,
            start,
            &ingest_actor(),
        );
        if family == Family::Spouses {
            testkit::append_marriage(
                &mut prior,
                household,
                (owner, partner),
                start,
                &ingest_actor(),
            );
        }
    }
    for (id, amount) in accounts.into_iter().zip([60_000, 40_000]) {
        for event in [
            portfolio::AccountEvent::Opened {
                id,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Cash,
                brokerage: None,
                opened_at: start.date(),
                currency,
            },
            portfolio::AccountEvent::Contributed {
                id,
                amount: Currency::new(Decimal::from(amount)),
                source: None,
            },
        ] {
            prior
                .append(portfolio::build_account_event(
                    &event,
                    EventId::new(),
                    start,
                    ingest_actor(),
                ))
                .unwrap();
        }
    }
    let valuation = AccountingValuation::new(Decimal::ONE, Decimal::new(8, 1)).unwrap();
    let prior_loss = tax::ca::currency::usd_cash::Disposition {
        account: accounts[0],
        owner,
        units: tax::quantity::ExactCurrency::new(tax::quantity::ExactUnits::from_decimal(
            Decimal::from(1000),
        )),
        proceeds: Currency::from_f64(1500.),
        cost: Currency::from_f64(2500.),
        gain: Currency::from_f64(-1000.),
    }
    .tax_observation("earlier-currency-loss".into(), start.date());
    if currency == CurrencyFacet::Usd {
        prior
            .append(cashflow::codec::encode_accounted(
                &prior_loss,
                valuation,
                EventId::new(),
                start,
                start,
                ingest_actor(),
            ))
            .unwrap();
    }
    if currency == CurrencyFacet::Cad {
        // An already-realized, nominal USD investment-currency gain creates a
        // real terminal bill. Death/payment must not realize the held CAD again.
        let gain = tax::us::currency::Disposition {
            account: accounts[0],
            owner,
            units: Currency::from_f64(100_000.),
            proceeds: Currency::from_f64(120_000.),
            cost: Currency::from_f64(20_000.),
            gain: Currency::from_f64(100_000.),
        }
        .investment_tax_observation("earlier-investment-currency-gain".into(), start.date());
        prior
            .append(cashflow::codec::encode_accounted(
                &gain,
                valuation,
                EventId::new(),
                start,
                start,
                ingest_actor(),
            ))
            .unwrap();
    }
    let holdings = portfolio::project_holdings(&prior).unwrap();
    let structure = events::project(&prior, &portfolio::AccountProjection, None).unwrap();
    let source = Book::from_opening(
        accounts
            .into_iter()
            .zip([60_000, 40_000])
            .map(|(id, units)| {
                (
                    id,
                    Custody {
                        owner,
                        units: Currency::new(Decimal::from(units)),
                    },
                )
            })
            .collect(),
        &BTreeMap::from([(owner, Currency::new(Decimal::from(cost_cad)))]),
    )
    .unwrap();
    let initial = sim::opening_sales::initial_state_routed(
        &prior,
        Some(start.date()),
        Some(sim::opening_sales::PooledOpening {
            fund_history: Default::default(),
            acquisition_history: Default::default(),
            cash_reserve: reserve.then_some(sim::opening_sales::BoundCashReserve {
                account: accounts[0],
                target_real_usd: 60_000.,
                coverage: Default::default(),
            }),
            custody: tax::custody::Custody::open(&structure, &holdings, &[]).unwrap(),
            valuation,
            purchase_policies: BTreeMap::new(),
            purchase_properties: BTreeMap::new(),
            cash_growth: accounts
                .into_iter()
                .map(|id| (id, sim::portfolio_state::cash::CashGrowth::ConstantNominal))
                .collect(),
            cad_cash: if currency == CurrencyFacet::Cad {
                Some(
                    sim::portfolio_state::cad_cash::InvestmentCash::section988_investment(
                        tax::us::currency::Book::from_opening(
                            tax::us::currency::BasisMethod::ConsistentProRataBankAccounts,
                            accounts
                                .into_iter()
                                .zip([60_000, 40_000])
                                .map(|(id, units)| {
                                    (
                                        id,
                                        tax::us::currency::Custody {
                                            owner,
                                            units: Currency::new(Decimal::from(units)),
                                            cost: Currency::new(
                                                Decimal::from(cost_cad) * Decimal::from(units)
                                                    / Decimal::from(100_000),
                                            ),
                                        },
                                    )
                                })
                                .collect(),
                        )
                        .unwrap(),
                    ),
                )
            } else {
                None
            },
            usd_cash: (currency == CurrencyFacet::Usd).then_some(source.clone()),
        }),
        &Default::default(),
    )
    .unwrap();
    assert!(initial.opened_from_custody());
    let turns = vec![start, death];
    let emissions: Vec<Vec<_>> = turns
        .iter()
        .enumerate()
        .map(|(i, at)| {
            let mut rows: Vec<_> = [
                (
                    sim::inflation::US_CONTRACT,
                    if i == 0 {
                        Decimal::new(25, 2)
                    } else {
                        Decimal::new(75, 2)
                    },
                ),
                (sim::inflation::CA_CONTRACT, Decimal::ZERO),
                (
                    "SYNTH_CADUSD",
                    if i == 0 || dated {
                        Decimal::from(2)
                    } else {
                        Decimal::from(4)
                    },
                ),
            ]
            .into_iter()
            .map(|(name, value)| {
                market::codec::encode(
                    &market::MarketEvent::ReturnsObserved {
                        symbol: Symbol::new(name),
                        return_: ReturnRate::new(value),
                    },
                    EventId::new(),
                    *at,
                    *at,
                    ingest_actor(),
                )
            })
            .collect();
            if i == 1 || family == Family::Spouses {
                rows.push(plan::codec::household::encode(
                    &plan::HouseholdEvent::MemberDeceased {
                        household,
                        member: if i == 0 { owner } else { terminal_owner },
                        wealth_at_death: Currency::from_f64(80_000.),
                    },
                    EventId::new(),
                    *at,
                    *at,
                    ingest_actor(),
                ));
            }
            rows
        })
        .collect();
    let index = AnnualOpeningTableIndex {
        bc_indexation: Default::default(),
        opening_year: year,
        opening_index: PriceLevel::BASE.into(),
    };
    let evidence = BTreeMap::from([(
        year,
        TaxEvidence {
            dates: BTreeMap::from([(
                owner,
                TaxDates {
                    us: death.date(),
                    canada: death.date(),
                    elects_payment_rate: false,
                },
            )]),
            spot_usd_per_cad: BTreeMap::from([(
                death.date(),
                Rate {
                    numerator: 1,
                    denominator: 2,
                },
            )]),
            average_usd_per_cad: Some(Rate {
                numerator: 3,
                denominator: 5,
            }),
        },
    )]);
    let make = || {
        let settlement = TaxSettlementRewriter::new_nominal(
            accounts
                .into_iter()
                .map(|id| (id, AccountType::Cash))
                .collect(),
            BTreeMap::new(),
            UsCapitalLossCarryover::default(),
            index,
        );
        if dated {
            settlement
                .with_native_tax_evidence(evidence.clone())
                .unwrap()
        } else {
            settlement
        }
    };
    let full = MCRunner::with_strategy_and_portfolio(
        MockSampler::by_phase(emissions.iter().flatten().cloned().collect()),
        Hold,
        turns.clone(),
        initial.clone(),
    )
    .run_path_with_rewriter(&prior, 29, &mut make())
    .unwrap();
    let replayed = MCRunner::with_strategy_and_portfolio(
        ReplayChain::new([FrozenDriver::by_phase(29, turns.clone(), emissions.clone())]),
        Hold,
        turns.clone(),
        initial.clone(),
    )
    .with_compact_trade_log()
    .run_path_with_rewriter(&prior, 29, &mut make())
    .unwrap();
    assert_eq!(full.portfolio_state, replayed.portfolio_state);
    if currency == CurrencyFacet::Usd {
        assert_eq!(initial.usd_cash_book().unwrap(), &source);
    } else {
        let expected_cost = if family == Family::Spouses {
            50_000
        } else {
            cost_cad
        };
        let held = full.portfolio_state.cad_cash_book().unwrap().book();
        let remaining_cost = held
            .accounts()
            .map(|(_, c)| c.cost.amount())
            .sum::<Decimal>();
        let remaining_units = held
            .accounts()
            .map(|(_, c)| c.units.amount())
            .sum::<Decimal>();
        assert!(
            (remaining_cost
                - remaining_units * Decimal::from(expected_cost) / Decimal::from(100_000))
            .abs()
                < Decimal::new(1, 20)
        );
        assert!(
            remaining_units < Decimal::from(100_000),
            "terminal tax must actually debit CAD"
        );
        assert!(held.accounts().all(|(_, c)| c.owner == terminal_owner));
    }
    let mut us_return = AnnualReturn::<USD>::empty(TaxYear(year), Jurisdiction::Us);
    if currency == CurrencyFacet::Cad {
        us_return.line_items.insert(
            lines::US_1040_LINE_8Z_CURRENCY.into(),
            Currency::from_f64(100_000.),
        );
    }
    tax::engine::tally_form_lines(&mut us_return, terminal_owner);
    let us = NominalAnnualReturn::from_nominal(us_return);
    let mut ca = AnnualReturn::<CAD>::empty(TaxYear(year), Jurisdiction::Ca);
    ca.line_items.insert(
        lines::CA_T1_LINE_12700.into(),
        Currency::new(Decimal::from(annual_net)),
    );
    tax::engine::tally_form_lines(&mut ca, terminal_owner);
    let mut returns = BTreeMap::from([(terminal_owner, NominalAnnualReturn::from_nominal(ca))]);
    let mut terminal_members = BTreeSet::from([terminal_owner]);
    if family == Family::Spouses {
        let mut first = AnnualReturn::<CAD>::empty(TaxYear(year), Jurisdiction::Ca);
        first.line_items.insert(
            lines::CA_T1_LINE_12700.into(),
            Currency::from_f64(if currency == CurrencyFacet::Usd {
                -800.
            } else {
                0.
            }),
        );
        tax::engine::tally_form_lines(&mut first, owner);
        returns.insert(owner, NominalAnnualReturn::from_nominal(first));
        terminal_members.insert(owner);
    }
    let expected = NominalYearThreader::new(BTreeMap::new(), UsCapitalLossCarryover::default())
        .with_household(tax_optimize::household_from_log(&prior).unwrap())
        .settle(
            &us,
            &returns,
            &terminal_members,
            if family == Family::Spouses {
                FilingStatus::MarriedJoint
            } else {
                FilingStatus::Single
            },
            domain::currency::ExchangeRate::new(
                if dated {
                    Decimal::new(5, 1)
                } else {
                    Decimal::new(25, 2)
                },
                death,
            ),
            PriceLevel::BASE,
        )
        .unwrap()
        .as_nominal()
        .total();
    for path in [&full, &replayed] {
        let mut nominal = NominalReturnProjection::new(
            tax::TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, terminal_owner),
        );
        let mut marks = vec![];
        for env in path.log.iter() {
            if let Ok((event, Some(at))) = cashflow::codec::decode_with_valuation(env) {
                nominal.observe_accounted(&event, at);
                if let CashflowEvent::IncomeObserved {
                    id, amount, facets, ..
                } = event
                {
                    if currency == CurrencyFacet::Cad
                        && facets.tax == TaxFacet::CurrencyInvestmentGainUS
                    {
                        assert_eq!(id, "earlier-investment-currency-gain");
                    }
                    if facets.tax == TaxFacet::CurrencyCapitalGainCA
                        && id.starts_with("terminal-currency-")
                    {
                        marks.push(amount.amount());
                    }
                }
            }
        }
        assert_eq!(
            marks.len(),
            if currency == CurrencyFacet::Usd { 2 } else { 0 }
        );
        assert_eq!(
            marks.into_iter().sum::<Decimal>(),
            Decimal::from(terminal_gain)
        );
        assert_eq!(
            nominal
                .return_for_year(TaxYear(year))
                .as_nominal()
                .line(lines::CA_T1_LINE_12700)
                .amount(),
            Decimal::from(annual_net)
        );
        let policy = NominalReportPolicy {
            table_index: index,
            withholding_rates: BTreeMap::new(),
            initial_ca_loss_banks: BTreeMap::new(),
            initial_us_carryover: UsCapitalLossCarryover::default(),
            tax_fx_pinned: false,
        };
        let report = if dated {
            replay_native(path, &policy, &evidence)
        } else {
            replay(path, &policy)
        }
        .unwrap();
        assert_eq!(report.years.len(), 1);
        assert_eq!(report.years[0].year, year);
        let year = &report.years[0];
        if dated {
            let native = year.assessed.native_taxes().unwrap();
            assert_eq!(native.us_due, expected);
            assert_eq!(native.canada_due, Currency::zero());
            assert!(replay_native(path, &policy, &BTreeMap::new()).is_err());
        }
        assert!(
            (year.assessed.as_nominal().total().amount() - expected.amount()).abs()
                < Decimal::new(1, 6),
            "actual {:?}, expected {:?}, currency {:?}, spouses {}",
            year.assessed.as_nominal(),
            expected,
            currency,
            family == Family::Spouses
        );
        assert!(
            (year.cash_paid_nominal_usd.amount() - expected.amount()).abs() < Decimal::new(1, 6)
        );
        assert!(report.unpaid_nominal_usd.amount().abs() < Decimal::new(1, 6));
        assert_eq!(
            path.portfolio_state
                .accounting_valuation()
                .usd_price_level(),
            Decimal::new(125, 2)
        );
        assert!(
            (path.portfolio_state.total_balance() + report.payments_real_usd.to_f64_lossy()
                - if currency == CurrencyFacet::Usd {
                    80_000.
                } else if dated {
                    40_000.
                } else {
                    20_000.
                })
            .abs()
                < 1e-7
        );
        if terminal_gain > 0 {
            assert!(expected.to_f64_lossy() > 1000.);
        }
    }
}
