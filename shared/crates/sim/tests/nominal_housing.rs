//! Nominal contracts across unequal inflation and moving nominal FX. Expected
//! values below are independently calculated cash/debt identities, not another
//! implementation of the amortization or residence-tax rules.
use domain::{currency::Currency, time::Date};
use sim::{
    housing_accounting::{Book, HomeChoice, HousingPrices, HousingValuation, World},
    mortgage::{Mortgage, RateConvention},
};
fn home() -> HomeChoice {
    HomeChoice {
        key: "family:r1".into(),
        price_cad: 100_000.,
        carrying_cad: 100.,
        closing_cad: 2000.,
        selling_fraction: 0.05,
        service_cad: 500.,
        rate_spread: 0.,
        mortgage: Mortgage::new(
            Currency::from_f64(80_000.),
            200,
            100,
            RateConvention::Monthly,
            Date::from_ymd(2026, 1, 1).unwrap(),
        ),
    }
}
fn prices(us: f64, ca: f64, fx: f64) -> HousingPrices {
    HousingPrices::new(us, ca, fx).unwrap()
}
fn valuation(us: f64, ca: f64, end_us: f64, end_ca: f64, fx: f64) -> HousingValuation {
    HousingValuation {
        opening: prices(us, ca, fx),
        closing: prices(end_us, end_ca, fx),
    }
}
fn world(fx: f64, growth: f64) -> World {
    World {
        cad_to_usd: fx,
        house_return: growth,
        government_annual_rate: 0.,
    }
}
fn restored(book: &Book) -> Book {
    let bytes = serde_json::to_vec(&book.archive()).unwrap();
    let archive: sim::housing_accounting::archive::Archive =
        serde_json::from_slice(&bytes).unwrap();
    let copy = archive.restore().unwrap();
    assert_eq!(copy, *book);
    assert_eq!(serde_json::to_vec(&copy.archive()).unwrap(), bytes);
    copy
}
fn close(a: f64, b: f64) {
    assert!((a - b).abs() < 1e-7, "{a} != {b}");
}

#[test]
fn inflation_does_not_index_mortgage_principal_and_sale_precedes_current_return() {
    let q = Book::default().prepare_nominal(
        0,
        world(0.8, 0.),
        Some(home()),
        valuation(1., 1., 1.25, 2., 0.8),
    );
    close(q.cash_due_usd(), 17_680.); // (20k down + 2k fees + 100 carrying) * .8
    close(q.acquisitions()[0].purchase_price_usd, 80_000.);
    let due = q.cash_due_usd();
    let (book, receipt) = q.settle(due);
    let book = restored(&book);
    close(receipt.home_value_cad, 200_000.); // local inflation, no real appreciation
    close(receipt.mortgage_balance_cad, 80_000.); // contractual face value retained
    close(receipt.service_usd, 400.); // opening services, not closing CPI
    let q = book.prepare_nominal(
        1,
        world(0.6, 0.1),
        Some(home()),
        valuation(1.25, 2., 1.5, 2.2, 0.6),
    );
    close(q.cash_due_usd(), 288.); // (400 fixed nominal payment + 200 indexed bills)*.6/1.25
    let due = q.cash_due_usd();
    let (book, receipt) = q.settle(due);
    let book = restored(&book);
    close(receipt.mortgage_balance_cad, 79_600.);
    close(receipt.home_value_cad, 242_000.); // 200k * real1.1 * CPI1.1
    close(receipt.service_usd, 480.);
    let q = book.prepare_nominal(2, world(0.9, 9.), None, valuation(1.5, 2.2, 3., 4.4, 0.9));
    // Sold before this month's tenfold real-price jump and CPI change.
    close(q.sales()[0].amount_realized_usd, 206_910.); // 242k*.95*.9 nominalUSD
    close(q.sales()[0].purchase_price_usd, 80_000.); // source-date FX retained
    close(q.sales()[0].purchase_costs_usd, 1600.);
    close(q.sale_proceeds_usd(), 90_180.); // (229900-79600)*.9/1.5 today'sUSD
    let (book, receipt) = q.settle(0.);
    let book = restored(&book);
    close(receipt.home_value_cad, 0.);
    close(receipt.mortgage_balance_cad, 0.);
    // A new purchase originates at today's local price level, including the loan.
    let q = book.prepare_nominal(
        3,
        world(0.75, 0.),
        Some(HomeChoice {
            key: "empty:r1".into(),
            ..home()
        }),
        valuation(3., 4.4, 3., 4.4, 0.75),
    );
    close(q.upfront_usd(), 24_200.); // 22k*4.4*.75/3
    close(q.acquisitions()[0].purchase_price_usd, 330_000.);
    let due = q.cash_due_usd();
    let (_, receipt) = q.settle(due);
    close(receipt.mortgage_balance_cad, 352_000.); // 80k*4.4, fixed from here
}

#[test]
fn unfunded_nominal_interest_and_bills_survive_deflation_and_sale() {
    let h = HomeChoice {
        rate_spread: 0.12,
        ..home()
    };
    let q = Book::default().prepare_nominal(
        0,
        world(1., 0.),
        Some(h.clone()),
        valuation(1., 1., 2., 2., 1.),
    );
    let due = q.cash_due_usd();
    let (book, _) = q.settle(due);
    let book = restored(&book);
    let q = book.prepare_nominal(1, world(1., -0.9), Some(h), valuation(2., 2., 1., 1., 1.));
    let (book, receipt) = q.settle(0.);
    let book = restored(&book);
    close(receipt.mortgage_balance_cad, 80_800.); // 1% interest, no cash paid
    close(receipt.unpaid_costs_cad, 200.);
    close(receipt.home_value_cad, 10_000.); // 200k*.1*.5
    let q = book.prepare_nominal(2, world(1., 0.), None, valuation(1., 1., 1., 1., 1.));
    close(q.sale_proceeds_usd(), 0.);
    let (_, receipt) = q.settle(1000.);
    // 80800*1.01 - 10000*.95 + 200 bills - 1000 actual cash.
    close(
        receipt.mortgage_balance_cad + receipt.unpaid_costs_cad,
        71_308.,
    );
}

#[test]
#[should_panic(expected = "housing USD price clock changed")]
fn opening_price_cannot_reset_a_nominal_book() {
    let q = Book::default().prepare_nominal(
        0,
        world(1., 0.),
        Some(home()),
        valuation(1., 1., 2., 2., 1.),
    );
    let due = q.cash_due_usd();
    let (book, _) = q.settle(due);
    let book = restored(&book);
    book.prepare_nominal(
        1,
        world(1., 0.),
        Some(home()),
        valuation(1., 2., 2., 2., 1.),
    );
}

#[test]
#[should_panic(expected = "housing accounting mode changed")]
fn legacy_book_cannot_silently_become_nominal() {
    let q = Book::default().prepare(0, world(1., 0.), Some(home()));
    let due = q.cash_due_usd();
    let (book, _) = q.settle(due);
    let book = restored(&book);
    book.prepare_nominal(
        1,
        world(1., 0.),
        Some(home()),
        valuation(1., 1., 1., 1., 1.),
    );
}

use domain::{YearMonth, id::MemberId, symbol::Symbol, time::Timestamp};
use events::{EventLog, SamplerId, StrategyId};
use market::MarketObservation;
use sim::{
    BlockBootstrapSampler, MCRunner, PortfolioState, StrategyView,
    action::{Action, AllocationDecision, WithdrawalDecision},
    housing_accounting::{self, HomeSaleTax, Month},
    strategy::Strategy,
};
use std::collections::BTreeMap;
use test_support::{monthly_turns, ts};

struct FundedNominalHome {
    owner: MemberId,
}
fn nominal_quote(book: &PortfolioState, t: Timestamp, owner: MemberId) -> Month {
    let month = t.months_since(ts(2026, 1)) as usize;
    let p = book.basis_price_level();
    let fx = book
        .cad_to_usd()
        .map(|r| Currency::<domain::currency::USD>::new(r.rate()).to_f64_lossy())
        .unwrap_or(1.);
    let q = book
        .housing_book()
        .map(restored)
        .unwrap_or_default()
        .prepare_nominal(
            month,
            world(fx, 0.),
            (month < 2).then(home),
            valuation(p, p, p * 2., p * 2., fx),
        );
    let assessments = q
        .sales()
        .iter()
        .map(|s| {
            // The same residence engine as the native controller, no test tax formula.
            let residence = tax::us::home_sale::Residence::purchase(
                0,
                s.purchase_price_usd + s.purchase_costs_usd,
                2,
            );
            let tax = residence.assess(month, s.amount_realized_usd, None);
            HomeSaleTax {
                key: s.key.clone(),
                member: owner,
                adjusted_basis_usd: tax.adjusted_basis_usd,
                exclusion_used_usd: tax.exclusion_used_usd,
                us_short_term_usd: tax.taxable_short_usd,
                us_long_term_usd: tax.taxable_long_usd,
            }
        })
        .collect();
    q.with_sale_tax(assessments)
}
impl Strategy for FundedNominalHome {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("nominal-home-cash-test".into())
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: StrategyView>(&self, view: &V, _: &(), t: Timestamp, _: u64) -> Vec<Action> {
        let q = nominal_quote(view.portfolio().state(), t, self.owner);
        vec![
            Action::Withdrawal(
                WithdrawalDecision::single_account_default(
                    Currency::from_f64(q.cash_due_usd()),
                    Currency::zero(),
                    Currency::zero(),
                )
                .with_income_offset(Currency::from_f64(q.sale_proceeds_usd())),
            ),
            Action::Allocation(AllocationDecision {
                stock_fraction: 0.6,
                per_account: BTreeMap::new(),
            }),
        ]
    }
    fn fold_portfolio<V: StrategyView>(
        &self,
        prior: PortfolioState,
        _: &(),
        actions: &[Action],
        _: &V,
        t: Timestamp,
    ) -> PortfolioState {
        let Action::Withdrawal(w) = &actions[0] else {
            panic!()
        };
        let Action::Allocation(a) = &actions[1] else {
            panic!()
        };
        let q = nominal_quote(&prior, t, self.owner);
        let due = q.cash_due_usd();
        let mut next = q.fold(prior, w, a, t, 0., due);
        next.grow_with_nominal_contracts(0., 0., 1., &BTreeMap::new());
        next
    }
}

#[test]
fn full_runner_reconciles_real_cash_nominal_home_gain_and_closing_estate() {
    let sampler = BlockBootstrapSampler::new(
        vec![MarketObservation::test_fixture(
            YearMonth::new(2026, 1).unwrap(),
            0.,
            0.,
            0.,
            1.,
        )],
        1,
        0,
        Symbol::new("SYNTH_STOCKS"),
        Symbol::new("SYNTH_BONDS"),
        Symbol::new("REAL_RATE"),
        Symbol::new("INFLATION"),
        Symbol::new("SYNTH_TIPS"),
        Symbol::new("SYNTH_CADUSD"),
        ts(2026, 1),
        SamplerId("nominal-housing-test".into()),
    );
    let runner = MCRunner::with_strategy_and_portfolio(
        sampler,
        FundedNominalHome {
            owner: MemberId::new(),
        },
        monthly_turns((2026, 1), 3),
        PortfolioState::new(500_000., 0.6),
    )
    .with_snapshot_months([0, 1, 2]);
    let result = runner.run_path(&EventLog::in_memory(), 12);
    let receipts: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == housing_accounting::VARIANT)
        .map(|e| {
            assert_eq!(e.schema_version, 2);
            housing_accounting::decode(e).unwrap()
        })
        .collect();
    assert_eq!(receipts.len(), 3);
    let fx = receipts[0].valuation.unwrap().opening.cad_to_usd();
    for h in &receipts {
        assert_eq!(h.valuation.unwrap().opening.cad_to_usd(), fx);
    }
    let mut scratch = sim::CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    close(
        view.net_worth_at_snapshot(0).unwrap(),
        500_000. - 22_100. * fx + (200_000. - 80_000.) * fx / 2.,
    );
    close(
        view.net_worth_at_snapshot(1).unwrap(),
        500_000. - 22_100. * fx - 300. * fx + (400_000. - 79_600.) * fx / 4.,
    );
    close(
        view.portfolio().state().net_worth_f64(),
        500_000. + 52_700. * fx,
    );
    let observations: Vec<_> = result
        .log
        .iter()
        .filter_map(|e| {
            let (ev, priced) = cashflow::codec::decode_with_valuation(e).ok()?;
            match ev {
                cashflow::CashflowEvent::IncomeObserved {
                    id, amount, facets, ..
                } if id == "principal_residence_sale" => Some((amount, facets, priced)),
                _ => None,
            }
        })
        .collect();
    assert_eq!(observations.len(), 1);
    let (amount, facets, price) = &observations[0];
    let price = price.expect("home gain must retain its source valuation");
    assert_eq!(facets.tax, cashflow::TaxFacet::RealizedSTCGUS);
    close(
        Currency::<domain::currency::USD>::new(price.usd_price_level()).to_f64_lossy(),
        4.,
    ); // not closing P8
    close(amount.to_f64_lossy(), 278_000. * fx / 4.);
    close(receipts[2].sale_tax[0].us_short_term_usd, 278_000. * fx);
}
