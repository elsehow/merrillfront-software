use super::*;
use tax::us::cap_gains::{GainCharacter, classify_holding_period};
use test_support::ymd;

/// The calendar date of a date, for the tax crate's own classifier.
fn naive(date: Date) -> chrono::NaiveDate {
    chrono::NaiveDate::from_ymd_opt(date.year(), date.month(), date.day()).expect("a calendar date")
}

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
        // The independent floating receipt: each lot is sold whole at the
        // sleeve's common price, its gains taken against each country's basis.
        let units: f64 = lots.iter().fold(0., |sum, lot| sum + lot.quantity);
        // A tally already held, in whole cents.
        let start = [1e4 * (next() - 0.5), 1e6 * (next() - 0.5), 0.]
            .map(|d: f64| (d * 100.).round() / 100.);
        let mut expected = start;
        if value > 0. && units > 0. {
            let price = value / units;
            for lot in lots.iter().filter(|lot| lot.quantity > 0.) {
                let us_gain = lot.quantity * (price - lot.us_per_unit);
                let ca_gain = lot.quantity * (price / cad_to_usd - lot.ca_per_unit);
                let long_term = classify_holding_period(naive(lot.acquired_at), naive(sale_date))
                    == GainCharacter::LongTerm;
                expected[usize::from(long_term)] += us_gain;
                expected[2] += ca_gain;
                short_term_lots += usize::from(!long_term);
            }
        }
        let mut book = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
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
        let mut got = [start.map(|d| (d * 100.).round() as i64), [0; 3]];
        book.sell_real(
            value,
            quote,
            cad_to_usd,
            sale_date,
            true,
            (&mut got, &mut Default::default()),
        );
        assert_eq!(book.units(), 0.);
        assert_eq!(book.canadian_cost(0), 0.);
        // Half a cent each on basis and proceeds. Canada translates
        // the rounded USD receipt, then rounds the CAD proceeds too.
        let half = 0.005 + 0.5e-8 * quote;
        let bounds = [2. * half, 2. * half, 0.01 + half / cad_to_usd];
        for i in 0..3 {
            assert!(
                (got[0][i] as f64 / 100. - expected[i]).abs()
                    <= bounds[i] * lots.len() as f64 + 1e-8,
                "case {case}: {got:?} against {expected:?}"
            );
        }
    }
    assert!(
        short_term_lots > 500,
        "the cases must include short-term lots"
    );
}
