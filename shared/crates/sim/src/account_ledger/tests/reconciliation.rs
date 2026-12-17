use super::*;
use crate::{
    MCRunner, MockSampler,
    runner::{accounts, dated},
};
use domain::{
    AccountType,
    currency::{Currency, CurrencyFacet},
    id::{AccountId, EventId, LotId, MemberId},
    quantity::Quantity,
    symbol::Symbol,
    tax_attribution::TaxAttribution,
    time::Timestamp,
};
use events::{Actor, EventLog, SystemActor};
use portfolio::{
    AccountEvent, AccountHoldings, TradeEvent, build_account_event, build_trade_event, units,
};
use rust_decimal::{Decimal, prelude::ToPrimitive};
use std::ops::ControlFlow;
use tax::engine::{OneName, one_name_with_baseline};

fn near(got: f64, expected: f64) {
    assert!((got - expected).abs() < 1e-8, "{got} != {expected}");
}

fn compare_holdings(scheduled: &Ledger, native: &AccountHoldings) {
    let active: Vec<_> = native
        .lots
        .iter()
        .filter(|lot| lot.quantity.amount() > Decimal::ZERO)
        .collect();
    let book = &scheduled.books[STOCK];
    assert_eq!(book.lots.len(), active.len());
    for (i, (lot, native)) in book.lots.iter().zip(&active).enumerate() {
        let (units, basis) = book.lot(i);
        assert_eq!(lot.metadata.date, native.acquired_at);
        near(units, native.quantity.amount().to_f64().unwrap());
        near(basis, native.us_basis.to_f64_lossy());
    }
    near(
        book.canadian_cost(0),
        active.iter().map(|lot| lot.ca_cost.to_f64_lossy()).sum(),
    );
    near(scheduled.balances[0][CASH], native.cash.to_f64_lossy());
    near(
        scheduled.total(),
        native.cash.to_f64_lossy()
            + active
                .iter()
                .map(|lot| {
                    (lot.quantity.amount() * lot.market_unit_price.amount())
                        .to_f64()
                        .unwrap()
                })
                .sum::<f64>(),
    );
}

#[test]
fn native_lot_sales_agree_through_two_year_closes_and_the_scheduled_settlement() {
    // At parity and $1 per share the same opening units can be supplied to
    // the continuous sleeve and to the exact event books proved in Lean.
    let date = |year, month, day| Date::from_ymd(year, month, day).unwrap();
    let december = date(2030, 12, 1);
    let january = date(2031, 1, 1);
    let account = AccountId::new();
    let owner = MemberId::new();
    let symbol = Symbol::new("STOCKS");
    let rows = [
        (LotId::new(), date(2020, 1, 1), 600_000, 120_000, 120_000),
        (LotId::new(), date(2029, 12, 1), 250_000, 400_000, 900_000),
    ];
    let (low, high) = (rows[0].0, rows[1].0);
    let actor = Actor::System(SystemActor::InitialPlanIngest);
    let mut log = EventLog::in_memory();
    for (event, at) in [
        (
            AccountEvent::Opened {
                id: account,
                legal_owners: [owner].into(),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: rows[0].1,
                currency: CurrencyFacet::Usd,
            },
            rows[0].1,
        ),
        (
            AccountEvent::OpeningCash {
                id: account,
                amount: Currency::new(100.into()),
            },
            december,
        ),
    ] {
        log.append(build_account_event(
            &event,
            EventId::new(),
            Timestamp::from_date(at),
            actor.clone(),
        ))
        .unwrap();
    }
    let mut positions = vec![held(0, Asset::Cash, 100.)];
    for (id, acquired, quantity, us, canada) in rows {
        log.append(build_trade_event(
            &TradeEvent::OpeningLot {
                account,
                lot_id: id,
                symbol: symbol.clone(),
                quantity: Quantity::new(Decimal::from(quantity)),
                us_basis: Currency::new(Decimal::from(us)),
                ca_cost: Currency::new(Decimal::from(canada)),
                market_unit_price: Currency::new(Decimal::ONE),
            },
            EventId::new(),
            Timestamp::from_date(acquired),
            actor.clone(),
        ))
        .unwrap();
        let mut position = lot(Asset::Stock, quantity.into(), us.into(), canada.into());
        position.acquired = Some(acquired);
        positions.push(position);
    }
    let essentials = [(december, 20_010_000), (january, 30_000_000)];
    let terms = dated::Terms {
        essentials: essentials.into(),
        allowed_sales: [(account, 0), (account, 1)].into(),
        quotes: [
            (december, 100),
            (date(2030, 12, 31), 200),
            (january, 200),
            (date(2031, 1, 31), 200),
        ]
        .into_iter()
        .map(|(day, cents)| ((day, symbol.clone()), cents))
        .collect(),
        ..Default::default()
    };
    let sell = |lot, shares| dated::Order::Sell {
        account,
        lot,
        units: shares * units::SHARE_UNITS,
    };
    let native = MCRunner::new(
        MockSampler::new(vec![]),
        [december, january].map(Timestamp::from_date).into(),
    )
    .run_dated_path(&log, 7, &terms, |date, _, past| dated::Decision {
        date,
        orders: if past.is_empty() {
            vec![sell(high, 200_000)]
        } else {
            vec![sell(high, 50_000), sell(low, 100_000)]
        },
        fee: 0,
        funding: vec![account],
        flexible: 0,
        spending: Default::default(),
    })
    .unwrap();
    for (report, (_, due)) in native.months.iter().zip(essentials) {
        assert_eq!(report.refusal, None);
        assert_eq!(report.unpaid, 0);
        assert_eq!(report.essential_paid, due);
    }
    assert!(native.books.matches().is_empty());
    let sales: Vec<_> = native.books.sales().map(|(_, sale)| sale).collect();
    assert_eq!(sales.len(), 3);
    assert_eq!(sales[0].at, december);
    assert_eq!(sales[0].portions[0][0].holding_start, rows[1].1);
    assert!(sales[1..].iter().all(|sale| sale.at == january));
    let gain = |proceeds: u64, basis: u64| units::from_cents(proceeds) - units::from_cents(basis);
    let year_one = [
        gain(sales[0].us_proceeds, sales[0].us_basis),
        Decimal::ZERO,
        gain(sales[0].us_proceeds, sales[0].ca_basis),
    ];
    let year_two = [
        Decimal::ZERO,
        sales[1..]
            .iter()
            .map(|sale| gain(sale.us_proceeds, sale.us_basis))
            .sum(),
        sales[1..]
            .iter()
            .map(|sale| gain(sale.us_proceeds, sale.ca_basis))
            .sum(),
    ];
    assert_eq!(year_one, [-120_000, 0, -40_000].map(Decimal::from));
    assert_eq!(year_two, [0, 200_000, 120_000].map(Decimal::from));

    let mut opening = opening(positions);
    opening.start = YearMonth::from_date(december);
    opening.us_filing_status = FilingStatus::Single;
    opening.dates_of_birth.truncate(1);
    let mut rules = rules();
    rules.review_months.clear();
    let mut scheduled = Ledger::open(&opening, &rules).unwrap();

    // This is the annual engine on the dated sales, with no sale on the
    // other months. The dated runner itself provides no annual assessment.
    let first = OneName {
        year: december.year(),
        joint: false,
        born: opening.dates_of_birth[0],
        spouse_born: None,
        wages: Decimal::ZERO,
        dividends: Decimal::ZERO,
        interest: Decimal::ZERO,
        us_short: year_one[0],
        us_long: year_one[1],
        canada_gain: year_one[2],
        us_losses: (Decimal::ZERO, Decimal::ZERO),
        canada_losses: Decimal::ZERO,
        usd_per_cad: Decimal::ONE,
    };
    let (carry, baseline) = one_name_with_baseline(&first).unwrap();
    assert_eq!(carry.tax, baseline);
    assert!(carry.us_losses.0 > Decimal::ZERO && carry.canada_losses > Decimal::ZERO);
    let second = OneName {
        year: january.year(),
        us_short: year_two[0],
        us_long: year_two[1],
        canada_gain: year_two[2],
        us_losses: carry.us_losses,
        canada_losses: carry.canada_losses,
        ..first
    };
    let (assessment, baseline) = one_name_with_baseline(&second).unwrap();
    let bill = (assessment.tax - baseline).to_f64().unwrap();
    assert!(bill > 1_000.);
    let check_carry = |l: &Ledger, expected: tax::engine::OneNameYear| {
        let carried = [
            expected.us_losses.0,
            expected.us_losses.1,
            expected.canada_losses,
        ];
        for (got, expected) in l.banks[0].into_iter().zip(carried) {
            near(got, expected.to_f64().unwrap());
        }
    };

    let months = accounts::run(
        &mut scheduled,
        &mut (),
        0..15,
        |_, book, month| {
            match month {
                1 => {
                    compare_holdings(book, &native.months[0].closing.per_account[&account]);
                    check_carry(book, carry);
                    assert_eq!(book.gains, [[0.; 3]; 2]);
                    assert_eq!(book.pending, 0.);
                }
                2 => {
                    compare_holdings(book, &native.months[1].closing.per_account[&account]);
                    for (got, expected) in book.gains[0].into_iter().zip(year_two) {
                        near(got, expected.to_f64().unwrap());
                    }
                    assert_eq!(book.pending, 0.);
                }
                13 => {
                    check_carry(book, assessment);
                    assert_eq!(book.gains, [[0.; 3]; 2]);
                    near(book.pending, bill);
                    near(book.resources(), book.available() - bill);
                }
                _ => {}
            }
            Ok::<_, ()>(accounts::Allocation {
                target: 1.,
                level: 1.,
                decision: (),
            })
        },
        |_, _, month, _| {
            let essential = match month {
                0 => 200_100.,
                1 => 300_000.,
                13 => 100.,
                _ => 0.,
            };
            (
                accounts::Spending {
                    income_tax: None,
                    wages: None,
                    income: 0.,
                    essential,
                    flexible: 0.,
                    extra: 0.,
                    payout_rate: 0.,
                },
                essential,
            )
        },
        |_, month| accounts::Market {
            returns: [if month == 0 { 1. } else { 0. }, 0.],
            closing_level: 1.,
        },
        |_, month, receipt, essential| {
            near(receipt.paid.essential, essential);
            assert_eq!(receipt.paid.unfunded, 0.);
            Ok(if month == 13 {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            })
        },
    )
    .unwrap();
    assert_eq!(months, 14);
    near(scheduled.realized_gain_tax, bill);
    assert_eq!(scheduled.pending, 0.);
    near(scheduled.total(), 1_000_000. - bill - 100.);
    near(
        scheduled.books[STOCK].units(),
        500_000. - (bill + 100.) / 2.,
    );
    // Funding the prior year's tax realizes a gain in the new tax year.
    // Ten percent of the proceeds is basis. A partial sale removes only
    // whole cents of that cost, carrying the fraction with the remaining lot.
    let proceeds = bill + 100.;
    near(
        scheduled.gains[0][1],
        proceeds - (proceeds * 10.).floor() / 100.,
    );
}
