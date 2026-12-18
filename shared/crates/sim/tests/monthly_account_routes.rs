use domain::{YearMonth, currency::Currency, time::Date};
use portfolio::units;
use sim::{
    account_ledger::{Asset, Ledger, Opening, Position, Rules, Treatment},
    runner::accounts,
};
use std::ops::ControlFlow;

#[test]
fn the_scheduled_account_pays_before_marking_the_remaining_lot() {
    let date = |month, day| Date::from_ymd(2030, month, day).unwrap();
    let start = date(3, 1);
    let months = [start, date(4, 1)];
    let essential = [4_000, 2_400];
    let flexible = [1_000, 1_200];
    let mut ledger = Ledger::open(
        &Opening {
            start: YearMonth::from_date(start),
            accounts: vec![Treatment::Taxable],
            spending_order: vec![0],
            buy_stock_order: vec![],
            sell_stock_order: vec![],
            positions: vec![
                Position {
                    account: 0,
                    asset: Asset::Stock,
                    value: 80.,
                    pool: Some("INDEX".into()),
                    us_cost: 80.,
                    ca_cost: 80.,
                    acquired: Some(start),
                },
                Position {
                    account: 0,
                    asset: Asset::Cash,
                    value: 20.,
                    pool: None,
                    us_cost: 0.,
                    ca_cost: 0.,
                    acquired: None,
                },
            ],
            stock_purchase_pool: "INDEX".into(),
            bond_purchase_pool: "BONDS".into(),
            us_short_term_loss_carryforward: 0.,
            us_long_term_loss_carryforward: 0.,
            canadian_net_capital_loss: 0.,
            usd_per_cad: 1.,
            tax_year: tax::engine::figures::YEAR,
            us_filing_status: tax::us::federal::FilingStatus::Single,
            dates_of_birth: vec![Date::from_ymd(1970, 3, 1).unwrap()],
            wage_usd: 0.,
            wage_cad: 0.,
            working_months: 0,
        },
        &Rules {
            pretax_withdrawal_tax_rate: 0.,
            trade_cost_rate: 0.,
            cash_floor: 0.,
            tax_realized_gains: true,
            stock_payout_yield: 0.,
            bond_payout_yield: 0.,
            cash_interest: 0.,
            inflation: 0.,
            band: 0.,
            band_inside: 0.,
            review_months: vec![],
        },
    )
    .unwrap();
    let dollars =
        |cents| Currency::<domain::currency::USD>::new(units::from_cents(cents)).to_f64_lossy();
    let close_to = |actual: f64, expected: f64| {
        assert!((actual - expected).abs() < 1e-8, "{actual} vs {expected}");
    };
    assert_eq!(
        accounts::run(
            &mut ledger,
            &mut (),
            0..months.len(),
            |_, book, month| {
                close_to(book.resources(), [100., 60.][month]);
                Ok::<_, ()>(accounts::Allocation {
                    target: 1.,
                    level: 1.,
                    decision: (),
                })
            },
            |_, _, month, _| (
                accounts::Spending {
                    income_tax: None,
                    wages: None,
                    income: 0.,
                    essential: dollars(essential[month]),
                    flexible: dollars(flexible[month]),
                    extra: 0.,
                    payout_rate: 0.,
                },
                ()
            ),
            |_, month| accounts::Market {
                returns: [[0.2, 0.], [-0.25, 0.]][month],
                closing_level: 1.
            },
            |_, _, _, _| { Ok(ControlFlow::Continue(())) },
        ),
        Ok(2),
    );
    close_to(ledger.resources(), 18.);
}
