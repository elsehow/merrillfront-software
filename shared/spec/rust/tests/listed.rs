//! What a listed sale of the taxable lots and the order that carries it refuse.
//! All books and amounts are invented.

use books::ledger::{execute, Cash, Order, Who};
use books::lots::{self, shard, Index, Pick, Terms};
use books::postings::{Account, Fault, Lots, BOND, RATE, STOCK};
use books::year::{Gains, Rows};
use books::Books;

/// One share, in share units.
const SHARE: u64 = 100_000_000;
/// $1.01 and $0.97 a share.
const QUOTE: [u64; 2] = [10_100_000_000, 9_700_000_000];
const POOLS: usize = 10;
const PURCHASE_POOL: usize = 9;

#[derive(Clone, Copy)]
struct Long;

impl Terms for Long {
    fn long(&self, _day: u64) -> bool {
        true
    }
}

#[derive(Clone)]
struct Sleeve {
    index: Index,
    records: Vec<Books>,
}

/// A sleeve of ten pools in two shards holding these lots: holding, pool,
/// share units, US cents, and the cost that orders the sale.
fn sleeve(held: &[(usize, usize, u64, u64, u64)]) -> Sleeve {
    let opened: lots::Sleeve<Books> =
        lots::open(POOLS, PURCHASE_POOL, &[[1, 0], [0, 1], [3, 1]]).unwrap();
    let mut s = Sleeve {
        index: opened.index,
        records: opened.shards,
    };
    for &(holding, pool, units, cents, cost) in held {
        let basis = [cents, cents + 7];
        lots::receive(
            &mut s.index,
            &mut s.records,
            holding,
            pool,
            3,
            units,
            basis,
            cost,
        )
        .unwrap();
    }
    s
}

fn five_lots() -> Sleeve {
    sleeve(&[
        (0, 0, 3 * SHARE, 250, 40),
        (1, 3, SHARE / 2, 61, 90),
        (2, 9, 2 * SHARE, 199, 20),
        (0, 8, SHARE, 105, 70),
        (1, 0, 5 * SHARE / 4, 130, 55),
    ])
}

/// A pick of `units` from the lot at `place`, its pool's order bearing no
/// charge.
fn pick(place: usize, units: u64) -> Pick {
    Pick {
        place,
        units,
        charge: 0,
        order: 0,
    }
}

fn listed(s: &mut Sleeve, picks: &[Pick], quote: u64, rows: &mut Rows) -> Option<u64> {
    listed_losses(s, picks, quote, rows, &mut vec![], &mut vec![])
}

fn listed_losses(
    s: &mut Sleeve,
    picks: &[Pick],
    quote: u64,
    rows: &mut Rows,
    losses: &mut Vec<usize>,
    flags: &mut Vec<[bool; 2]>,
) -> Option<u64> {
    let mut gains = Gains::default();
    lots::sell_listed(
        &mut s.index,
        &mut s.records,
        picks,
        quote,
        RATE as u64,
        Long,
        &mut gains,
        rows,
        losses,
        flags,
    )
}

/// The index is the one the books give: the tickets of `before` whose lots
/// still hold units, in their order, and every pool's entry and the totals
/// read afresh.
fn assert_rebuilt(s: &Sleeve, before: &Index) {
    let name = |t: &lots::Ticket<lots::Scheduling>| (t.holding, t.slot, t.pool, t.metadata.entered);
    let remaining: Vec<_> = before
        .lots
        .iter()
        .filter(|t| s.records[shard(t.pool)].shares(t.holding, t.slot) > 0)
        .map(name)
        .collect();
    assert_eq!(s.index.lots.iter().map(name).collect::<Vec<_>>(), remaining);
    let mut fresh = Index {
        lots: Vec::new(),
        pools: vec![[(0, 0); 2]; POOLS],
        totals: [(0, 0); 2],
        purchase_pool: before.purchase_pool,
        received: before.received,
    };
    for pool in 0..POOLS {
        lots::refresh(&mut fresh, &s.records, pool);
    }
    assert_eq!(s.index.pools, fresh.pools);
    assert_eq!(s.index.totals, fresh.totals);
    assert_eq!(s.index.purchase_pool, before.purchase_pool);
    assert_eq!(s.index.received, before.received);
    for book in &s.records {
        for holding in 0..3 {
            assert_eq!(book.cash(holding), 0);
        }
    }
}

#[test]
fn a_list_that_is_not_met_is_refused_and_the_index_still_reads_the_books() {
    let lists: [&[Pick]; 5] = [
        // Places that do not rise.
        &[pick(3, 1), pick(1, 1)],
        // The same place twice.
        &[pick(2, 1), pick(2, 1)],
        // A place past the end.
        &[pick(0, 1), pick(5, 1)],
        // No units.
        &[pick(1, 0)],
        // More than the lot holds.
        &[pick(0, 1), pick(1, 100 * SHARE)],
    ];
    for picks in lists {
        let mut s = five_lots();
        let before = s.index.clone();
        let mut rows = Rows::default();
        assert_eq!(listed(&mut s, picks, QUOTE[STOCK], &mut rows), None);
        assert_rebuilt(&s, &before);
    }
}

/// The taxable account's two sleeves, as the ledger reaches them.
struct Taxable {
    sleeves: [Sleeve; 2],
    gains: Gains,
    rows: Rows,
}

impl Lots for Taxable {
    fn sell_listed(&mut self, sleeve: usize, picks: &[Pick], quote: u64) -> Option<u64> {
        let s = &mut self.sleeves[sleeve];
        lots::sell_listed(
            &mut s.index,
            &mut s.records,
            picks,
            quote,
            RATE as u64,
            Long,
            &mut self.gains,
            &mut self.rows,
            &mut vec![],
            &mut vec![],
        )
    }

    fn buy_units(
        &mut self,
        sleeve: usize,
        units: u64,
        quote: u64,
        charge: u64,
    ) -> Result<(), &'static str> {
        let s = &mut self.sleeves[sleeve];
        lots::buy_units(
            &mut s.index,
            &mut s.records,
            units,
            quote,
            charge,
            RATE as u64,
            9,
        )
    }
}

const TAXABLE: usize = 2;

/// Two sheltered accounts and the taxable one, which holds `cents` of cash.
fn household(cents: u64) -> (Cash, Who, Taxable) {
    let sheltered = Account {
        cash: 0,
        units: [400 * SHARE, 300 * SHARE],
    };
    let cash = Cash {
        accounts: vec![
            sheltered,
            sheltered,
            Account {
                cash: cents,
                units: [0, 0],
            },
        ],
        bill: 0,
        overdue: 0,
    };
    let lots = Taxable {
        sleeves: [five_lots(), five_lots()],
        gains: Gains::default(),
        rows: Rows::default(),
    };
    (cash, Who::default(), lots)
}

fn units_held(lots: &Taxable) -> [u64; 2] {
    [
        lots::total_units(&lots.sleeves[STOCK].index),
        lots::total_units(&lots.sleeves[BOND].index),
    ]
}

#[test]
fn an_order_that_cannot_be_executed_is_refused_as_out_of_range() {
    let nothing = Order::default();
    let orders = [
        // A plan longer than the accounts.
        Order {
            plan: vec![[0, 0]; 4],
            ..nothing.clone()
        },
        // A plan that trades in the taxable account.
        Order {
            plan: vec![[0, 0], [0, 0], [-1, 1]],
            ..nothing.clone()
        },
        // A list of sales the lots do not meet.
        Order {
            sales: [vec![pick(5, 1)], Vec::new()],
            ..nothing.clone()
        },
        Order {
            sales: [Vec::new(), vec![pick(0, 0)]],
            ..nothing.clone()
        },
        // A fee the cash does not cover.
        Order {
            fee: 1_001,
            ..nothing.clone()
        },
        // Purchases the cash does not cover: the bond's, then the stock's
        // after the bond's took its part.
        Order {
            buys: [0, 11 * SHARE],
            charges: [0, 0],
            ..nothing.clone()
        },
        Order {
            buys: [6 * SHARE, 5 * SHARE],
            charges: [0, 0],
            ..nothing.clone()
        },
        // Units whose worth does not fit.
        Order {
            buys: [u64::MAX, 0],
            charges: [0, 0],
            ..nothing.clone()
        },
    ];
    for order in orders {
        let (mut cash, mut who, mut lots) = household(1_000);
        let done = execute(&mut cash, &mut who, &mut lots, TAXABLE, 5, QUOTE, &order);
        assert_eq!(done, Err(Fault::Range));
        assert_eq!(who.tax_month, 5);
    }
    // The two refusals made before any trade leave the money as it was.
    for plan in [vec![[0, 0]; 4], vec![[0, 0], [0, 0], [-1, 1]]] {
        let (mut cash, mut who, mut lots) = household(1_000);
        let order = Order {
            plan,
            sales: [vec![pick(0, 1)], Vec::new()],
            fee: 3,
            buys: [SHARE, SHARE],
            charges: [0, 0],
        };
        let held = units_held(&lots);
        assert_eq!(
            execute(&mut cash, &mut who, &mut lots, TAXABLE, 5, QUOTE, &order),
            Err(Fault::Range)
        );
        assert_eq!(cash.accounts[TAXABLE].cash, 1_000);
        assert_eq!(units_held(&lots), held);
    }
}

#[test]
fn a_purchase_the_lots_refuse_is_reported_as_theirs() {
    // At a quote of 1e-8 of a cent a share nearly the largest count of units
    // costs $18.45, which the cash covers, but the lots cannot hold them.
    let (mut cash, mut who, mut lots) = household(10_000);
    let order = Order {
        buys: [u64::MAX - 1, 0],
        charges: [0, 0],
        ..Order::default()
    };
    let done = execute(&mut cash, &mut who, &mut lots, TAXABLE, 5, [1, 1], &order);
    assert_eq!(
        done,
        Err(Fault::Lots("scheduled holdings exceed the book range"))
    );
    assert_eq!(cash.accounts[TAXABLE].cash, 10_000);
}
