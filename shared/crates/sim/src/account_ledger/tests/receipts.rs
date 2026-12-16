use super::*;
use crate::{
    portfolio_state::{RuntimeLot, Sleeve},
    realization::realize_taxable_withdrawal_at_fx,
};
use cashflow::TaxFacet;
use domain::{asset_class::AssetClass, id::LotId, symbol::Symbol};
use test_support::ymd;

struct Example {
    quantity: f64,
    us_per_unit: f64,
    ca_per_unit: f64,
    acquired_at: Date,
}

/// Compare the scheduled books with the independent floating receipt.
/// Closing the whole pool must exhaust both costs. Differences may come
/// only from quantity, cost, proceeds and FX conversion rounding per lot.
#[test]
fn full_sales_reconcile_to_receipts_within_the_rounding_bound() {
    let mut state = 0x2026_1204_u64;
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 11) as f64 / (1u64 << 53) as f64
    };
    let sale_date = ymd(2031, 3, 1);
    let mut short_term_lots = 0;
    for case in 0..4000 {
        let quote = 0.2 + 5. * next();
        let cad_to_usd = 0.55 + 0.4 * next();
        let count = 1 + (next() * 6.) as usize;
        let lots: Vec<Example> = (0..count)
            .map(|_| Example {
                quantity: if case % 7 == 0 {
                    1e-7 * next()
                } else {
                    20_000. * next()
                },
                us_per_unit: quote * (0.3 + 1.2 * next()),
                ca_per_unit: quote / cad_to_usd * (0.3 + 1.2 * next()),
                acquired_at: ymd(
                    2027 + (next() * 5.) as i32,
                    1 + (next() * 12.) as u32,
                    1 + (next() * 28.) as u32,
                ),
            })
            .filter(|lot| lot.acquired_at <= sale_date)
            .collect();
        let value: f64 = lots.iter().fold(0., |sum, lot| sum + lot.quantity * quote);
        let receipt = Sleeve::new(
            value,
            lots.iter()
                .map(|lot| RuntimeLot {
                    fund_history: None,
                    id: LotId::new(),
                    symbol: Symbol::new("SALE"),
                    quantity: lot.quantity,
                    price_weight: 1.,
                    basis: portfolio::state::LotBasis {
                        us_per_unit: lot.us_per_unit,
                        ca_per_unit: lot.ca_per_unit,
                    },
                    acquired_at: lot.acquired_at,
                    purchased_at: None,
                    asset_class: AssetClass::Equity,
                })
                .collect(),
        );
        let start = [1e4 * (next() - 0.5), 1e6 * (next() - 0.5), 0.];
        let mut expected = start;
        for sale in realize_taxable_withdrawal_at_fx(&receipt, value, sale_date, cad_to_usd).sells {
            let [long, short] = sale.tax.us_income();
            expected[0] += short.amount;
            expected[1] += long.amount;
            expected[2] += sale.tax.ca_gain;
            short_term_lots += usize::from(sale.tax.us_facet == TaxFacet::RealizedSTCGUS);
        }
        let mut book = Holdings::new(1, 0, &DEFAULT_SHARES);
        for lot in &lots {
            if lot.quantity < 0.5e-8 {
                continue;
            }
            book.acquire(
                0,
                0,
                lot.acquired_at,
                lot.quantity,
                [
                    lot.quantity * lot.us_per_unit,
                    lot.quantity * lot.ca_per_unit,
                ],
            )
            .unwrap();
        }
        let mut got = [start, [0.; 3]];
        book.sell(
            value,
            quote,
            cad_to_usd,
            sale_date,
            true,
            (&mut got, &mut Sales::default()),
        );
        assert_eq!(book.units(), 0.);
        assert_eq!(book.canadian_cost(0), 0.);
        // Half a cent each on basis and proceeds. Canada translates
        // the rounded USD receipt, then rounds the CAD proceeds too.
        let half = 0.005 + 0.5e-8 * quote;
        let bounds = [2. * half, 2. * half, 0.01 + half / cad_to_usd];
        for i in 0..3 {
            assert!(
                (got[0][i] - expected[i]).abs() <= bounds[i] * lots.len() as f64 + 1e-8,
                "case {case}: {got:?} against {expected:?}"
            );
        }
    }
    assert!(
        short_term_lots > 500,
        "the cases must include short-term lots"
    );
}
