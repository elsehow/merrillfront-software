//! A real home/loan book supplies funded receipts through the native account
//! fold; the runner records them once before the net-worth snapshot.
use domain::{YearMonth, currency::Currency, symbol::Symbol, time::Timestamp};
use events::{EventLog, SamplerId, StrategyId};
use market::MarketObservation;
use sim::{
    BlockBootstrapSampler, CompletedPathScratch, MCRunner, PortfolioState, StrategyView,
    action::{Action, AllocationDecision, WithdrawalDecision},
    housing_accounting::{self, Book, HomeChoice, Month, World},
    mortgage::{Mortgage, RateConvention},
    strategy::Strategy,
};
use std::collections::BTreeMap;
use test_support::{monthly_turns, ts};

struct FundedHome;
fn fx(book: &PortfolioState) -> f64 {
    book.cad_to_usd()
        .map(|r| Currency::<domain::currency::USD>::new(r.rate()).to_f64_lossy())
        .unwrap_or(1.)
}
fn quote(book: &PortfolioState, t: Timestamp) -> Month {
    book.housing_book()
        .cloned()
        .unwrap_or_else(Book::default)
        .prepare(
            t.months_since(ts(2026, 1)) as usize,
            World {
                cad_to_usd: fx(book),
                house_return: 0.,
                government_annual_rate: 0.,
            },
            Some(HomeChoice {
                key: "family:r1".into(),
                price_cad: 100_000.,
                carrying_cad: 100.,
                closing_cad: 2000.,
                selling_fraction: 0.05,
                service_cad: 600.,
                rate_spread: 0.,
                mortgage: Mortgage::new(
                    Currency::from_f64(80_000.),
                    160,
                    80,
                    RateConvention::Monthly,
                    t.date(),
                ),
            }),
        )
}
impl Strategy for FundedHome {
    type PathState = ();
    fn id(&self) -> StrategyId {
        StrategyId("funded-home-fixture".into())
    }
    fn init_path<V: StrategyView>(&self, _: &V, _: u64) {}
    fn act<V: StrategyView>(&self, view: &V, _: &(), t: Timestamp, _: u64) -> Vec<Action> {
        let due = quote(view.portfolio().state(), t).cash_due_usd();
        vec![
            Action::Withdrawal(WithdrawalDecision::single_account_default(
                Currency::from_f64(due + 200.),
                Currency::zero(),
                Currency::zero(),
            )),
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
        let month = quote(&prior, t).with_observation(housing_accounting::HousingObservation {
            essential_demand_usd: w.essential.to_f64_lossy(),
            flexible_demand_usd: Some(0.),
            occupancy: Some(housing_accounting::Occupancy {
                phase: "family".into(),
                rung: 1,
                owned: true,
            }),
        });
        month.fold(prior, w, a, t, 0., w.essential.to_f64_lossy() - 200.)
    }
}

#[test]
fn runner_records_one_funded_receipt_per_month_without_another_cash_movement() {
    let sampler = BlockBootstrapSampler::new(
        vec![MarketObservation::test_fixture(
            YearMonth::new(2026, 1).unwrap(),
            0.,
            0.,
            0.,
            0.,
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
        SamplerId("housing-cash-test".into()),
    );
    let runner = MCRunner::with_strategy_and_portfolio(
        sampler,
        FundedHome,
        monthly_turns((2026, 1), 2),
        PortfolioState::new(50_000., 0.6),
    )
    .with_snapshot_months([1]);
    let result = runner.run_path(&EventLog::in_memory(), 42);
    let receipts: Vec<_> = result
        .log
        .iter()
        .filter(|e| e.variant == housing_accounting::VARIANT)
        .map(|e| housing_accounting::decode(e).unwrap())
        .collect();
    assert_eq!(receipts.len(), 2);
    assert_eq!(
        receipts[0]
            .observation
            .as_ref()
            .unwrap()
            .occupancy
            .as_ref()
            .unwrap()
            .rung,
        1
    );
    assert_eq!(receipts[0].mortgage_balance_cad, 80_000.);
    assert_eq!(receipts[1].mortgage_balance_cad, 79_500.);
    let mut scratch = CompletedPathScratch::new();
    let view = runner.view_for_completed_path(&result, &mut scratch);
    let portfolio = view.portfolio();
    let book = portfolio.state();
    assert!((book.total_balance() - (49_600. - 22_700. * fx(book))).abs() < 1e-6);
    assert!((view.net_worth_at_snapshot(1).unwrap() - book.net_worth_f64()).abs() < 0.01);
    assert!(book.housing_book().is_some());
}
