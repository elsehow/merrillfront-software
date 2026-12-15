use domain::{
    AccountType, YearMonth,
    currency::{Currency, CurrencyFacet},
    id::{AccountId, EventId, LotId, MemberId},
    quantity::Quantity,
    symbol::Symbol,
    tax_attribution::TaxAttribution,
    time::{Date, Timestamp},
};
use events::{Actor, EventLog, SystemActor};
use portfolio::{AccountEvent, TradeEvent, build_account_event, build_trade_event, units};
use rust_decimal::Decimal;
use sim::{
    MCRunner, MockSampler,
    account_ledger::{Asset, Ledger, Opening, Position, Rules, Treatment},
    runner::{accounts, dated},
};
use std::ops::ControlFlow;

#[test]
fn scheduled_and_dated_accounts_pay_before_marking_the_remaining_lot() {
    let date = |month, day| Date::from_ymd(2030, month, day).unwrap();
    let start = date(3, 1);
    let months = [start, date(4, 1)];
    let essential = [4_000, 2_400];
    let flexible = [1_000, 1_200];
    let account = AccountId::new();
    let lot = LotId::new();
    let owner = MemberId::new();
    let symbol = Symbol::new("INDEX");
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let mut log = EventLog::in_memory();
    for event in [
        AccountEvent::Opened {
            id: account,
            legal_owners: [owner].into(),
            tax_attribution: TaxAttribution::SoleOwner(owner),
            account_type: AccountType::Taxable,
            brokerage: None,
            opened_at: start,
            currency: CurrencyFacet::Usd,
        },
        AccountEvent::OpeningCash {
            id: account,
            amount: Currency::new(20.into()),
        },
    ] {
        log.append(build_account_event(
            &event,
            EventId::new(),
            Timestamp::from_date(start),
            actor.clone(),
        ))
        .unwrap();
    }
    log.append(build_trade_event(
        &TradeEvent::OpeningLot {
            account,
            symbol: symbol.clone(),
            lot_id: lot,
            quantity: Quantity::new(4.into()),
            us_basis: Currency::new(80.into()),
            ca_cost: Currency::new(80.into()),
            market_unit_price: Currency::new(20.into()),
        },
        EventId::new(),
        Timestamp::from_date(start),
        actor,
    ))
    .unwrap();
    let terms = dated::Terms {
        essentials: months.into_iter().zip(essential).collect(),
        allowed_sales: [(account, 0)].into(),
        quotes: [
            (start, 2_000),
            (date(3, 31), 2_400),
            (date(4, 1), 2_400),
            (date(4, 30), 1_800),
        ]
        .into_iter()
        .map(|(day, cents)| ((day, symbol.clone()), cents))
        .collect(),
        ..Default::default()
    };
    let dated_path = MCRunner::new(
        MockSampler::new(vec![]),
        months.map(Timestamp::from_date).into(),
    )
    .run_dated_path(&log, 7, &terms, |date, _, past| dated::Decision {
        date,
        orders: vec![dated::Order::Sell {
            account,
            lot,
            units: 3 * units::SHARE_UNITS / 2,
        }],
        fee: 0,
        funding: vec![account],
        flexible: flexible[past.len()],
        spending: Default::default(),
    })
    .unwrap();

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
            |_, month, receipt, _| {
                let expected = &dated_path.months[month];
                assert!(expected.refusal.is_none());
                assert_eq!(expected.unpaid, 0);
                let holdings = &expected.closing.per_account[&account];
                assert_eq!(holdings.cash.amount(), Decimal::ZERO);
                let lot = &holdings.lots[0];
                let wealth = Currency::<domain::currency::USD>::new(
                    lot.market_unit_price.amount() * lot.quantity.amount(),
                );
                close_to(receipt.paid.essential, dollars(expected.essential_paid));
                close_to(receipt.paid.flexible, dollars(expected.flexible_paid));
                close_to(receipt.resources, wealth.to_f64_lossy());
                Ok(ControlFlow::Continue(()))
            },
        ),
        Ok(2),
    );
    close_to(ledger.resources(), 18.);
}
