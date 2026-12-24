use domain::{YearMonth, id::MemberId, tax_attribution::TaxAttribution, time::Date};
use portfolio::units;
use sim::{
    account_ledger::{
        Asset, Balance, IncomeTax, Ledger, Lot, Opening, OwnerOpening, Pool, Rules, TaxPosition,
        Treatment, Wages, YearToDate,
    },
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
    // The stock lot is the first filer's.
    let [ada, ben] = [1, 2].map(|n| MemberId::from_path_local(1, n));
    let opening = Opening {
        start: YearMonth::from_date(start),
        accounts: vec![Treatment::Taxable],
        account_names: vec!["taxable".into()],
        account_funds: vec![None],
        account_plans: vec![None],
        balances: vec![Balance {
            cash: 2_000,
            units: [0; 2],
        }],
        pools: [
            ("INDEX", Asset::Stock),
            ("WORLD", Asset::Stock),
            ("BONDS", Asset::Bond),
        ]
        .map(|(name, asset)| {
            let ticks = 10_000;
            (name.into(), Pool { asset, ticks })
        })
        .into(),
        lots: vec![Lot {
            pool: "INDEX".into(),
            owner: ada,
            share_parts: 800_000,
            us_cost: 8_000,
            ca_cost: 8_000,
            acquired: Date::from_ymd(2029, 1, 1).unwrap(),
        }],
        carried_losses: [[0; 3]; 2],
        usd_per_cad: 1.,
        tax_year: tax::engine::figures::YEAR,
        us_filing_status: tax::us::federal::FilingStatus::MarriedJoint,
        dates_of_birth: [1970, 1972].map(|year| Date::from_ymd(year, 3, 1).unwrap()),
        // A year before with no tax, nothing paid toward either year.
        tax_position: TaxPosition {
            tax: [0; 2],
            withheld: [0; 2],
            paid: [0; 2],
            next: [0; 2],
            base: [0; 2],
            paid_this_year: [0; 2],
            canada_owing: [0; 2],
        },
        year_to_date: YearToDate {
            pay: [[0; 2]; 2],
            benefits: [[0; 4]; 2],
            leave: [[0; 2]; 2],
            withheld: [[0; 2]; 2],
            payouts: [[0; 2]; 2],
            gains: [[0; 3]; 2],
            rows: Default::default(),
        },
    };
    let rules = Rules {
        pretax_withdrawal_tax_rate: 0.,
        tax_realized_gains: true,
        stock_payout_yield: 0.,
        bond_payout_yield: 0.,
        cash_interest: 0.,
        inflation: 0.,
        // An invented section with no fees and no reserve, reviewed in
        // September only, after the two months run. The lot, at its cost, is
        // of neither fund it buys, so a loss on it would not be barred.
        rebalancing_rule: serde_json::from_value(serde_json::json!({
            "schema_version": 1, "target": "0.7",
            "band": {"lower_trigger": "0.6", "lower_destination": "0.65",
                     "upper_destination": "0.75", "upper_trigger": "0.85"},
            "review_months": [9], "min_cash_reserve": "0",
            "stock_fund": "WORLD", "bond_fund": "BONDS",
            "fees": {"commission_per_share": "0", "min_commission": "0",
                     "spread_rate": "0", "limit_buffer": "0"},
            "max_gain_per_excess": "0.3", "min_excess_share": "0.2",
            "trading_cost": "0", "min_order_usd": "0", "invest_cash": false,
            "sheltered": {"buy_stock_order": [], "sell_stock_order": []},
            "cash_order": ["taxable"], "replacements": {}
        }))
        .unwrap(),
    };
    let mut ledger = Ledger::open_with_owners(
        &opening,
        &rules,
        &OwnerOpening {
            filers: [ada, ben],
            purchase_owner: TaxAttribution::SoleOwner(ada),
            cash_interest_owner: TaxAttribution::SoleOwner(ada),
            first_death: None,
            last_death: None,
        },
        &[None],
    )
    .unwrap();
    let dollars = |cents| {
        rust_decimal::prelude::ToPrimitive::to_f64(&units::from_cents(cents)).unwrap_or(0.0)
    };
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
                    income_tax: Some([IncomeTax::default(); 2]),
                    wages: Some([Wages::default(); 2]),
                    income: 0.,
                    expected_income: 0.,
                    essential: dollars(essential[month]),
                    flexible: dollars(flexible[month]),
                    extra: 0.,
                },
                ()
            ),
            |_, month| accounts::Market {
                returns: [[0.2, 0.], [-0.25, 0.]][month],
                closing_level: 1.
            },
            |_, _, _, _, _| { Ok(ControlFlow::Continue(())) },
        ),
        Ok(2),
    );
    close_to(ledger.resources(), 18.);
}
