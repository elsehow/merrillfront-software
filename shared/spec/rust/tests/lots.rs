//! A sale of the taxable lots: its cash is rounded once and divided among the
//! lots it takes, in the order it takes them.

use books::lots::{receive, sell, Index, Terms};
use books::postings::{worth, RATE};
use books::year::{Gains, Rows};
use books::{Books, Part};

struct Long;

impl Terms for Long {
    fn long(&self, _day: u64) -> bool {
        true
    }
}

/// Three lots of half a share at $1.01 a share are each worth 50.5 cents, 50
/// on their own, and 151.5 cents together, 152. They are paid 50, 51 and 51
/// cents: what the shares sold through each are worth (50, 101, 152) less
/// what those sold before it were.
#[test]
fn a_sale_over_three_lots_divides_its_cash_rounded_once() {
    let mut books = Books::new(2);
    for _ in 0..3 {
        let owner = Part {
            person: 0,
            shares: 1,
        };
        books.open_account(vec![false, true], vec![owner]);
    }
    let mut records = vec![books];
    let mut index = Index {
        lots: vec![],
        pools: vec![[(0, 0); 2]],
        totals: [(0, 0); 2],
        purchase_pool: 0,
        received: 0,
    };
    let (half, quote) = (50_000_000, 10_100_000_000);
    // No cost, so a lot's gain is what it was paid. The dearest key sells first.
    for key in [3, 2, 1] {
        receive(&mut index, &mut records, 0, 0, 1, half, [0, 0], key).unwrap();
    }
    let (mut gains, mut rows) = (Gains::default(), Rows::default());
    let cash = sell(
        &mut index,
        &mut records,
        0,
        quote,
        RATE as u64,
        true,
        Long,
        &mut gains,
        &mut rows,
    );
    // Each lot priced on its own would make 150.
    assert_eq!(worth(half, quote), Some(50));
    assert_eq!(worth(3 * half, quote), Some(152));
    assert_eq!(cash, 152);
    assert_eq!(rows[0], [[50, 50], [51, 51], [51, 51]]);
    assert_eq!(rows[0].iter().map(|row| row[0]).sum::<i64>(), cash as i64);
    assert_eq!(gains[0], [0, 152, 152]);
    assert!(rows[1].is_empty() && index.lots.is_empty());
}
