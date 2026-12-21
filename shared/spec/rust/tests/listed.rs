//! A listed sale of the taxable lots, a purchase by units, and the order that
//! carries both. All books and amounts are invented.

use books::ledger::{execute, Cash, Executed, Order, Who};
use books::lots::{self, shard, Index, Pick, Terms};
use books::postings::{worth, Account, Fault, Lots, BOND, RATE, STOCK};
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
    let (book, shards, index) = lots::open(POOLS, PURCHASE_POOL, [[1, 0], [0, 1], [3, 1]]).unwrap();
    let mut s = Sleeve {
        index,
        records: vec![book; shards],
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

fn units_at(s: &Sleeve, place: usize) -> u64 {
    let t = s.index.lots[place];
    s.records[shard(t.pool)].shares(t.holding, t.slot)
}

/// The US cost the books carry for the lots of `tickets`, both owners'.
fn us_cost(s: &Sleeve, tickets: &Index) -> u64 {
    let mut cost = 0;
    for t in &tickets.lots {
        for owner in 0..2 {
            let key = books::Key::Lot(t.holding, t.slot);
            cost += s.records[shard(t.pool)].entry(0, owner, key).1;
        }
    }
    cost
}

/// A pick of `units` from the lot at `place`, its pool's order bearing no
/// commission.
fn pick(place: usize, units: u64) -> Pick {
    Pick {
        place,
        units,
        commission: 0,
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
fn a_listed_sale_leaves_the_index_rebuilt_from_what_remains() {
    let mut s = five_lots();
    let before = s.index.clone();
    let held: Vec<u64> = (0..5).map(|place| units_at(&s, place)).collect();
    // The first lot in part, the third whole, the last in part.
    let picks = [pick(0, SHARE / 3), pick(2, held[2]), pick(4, 1)];
    let cost_before = us_cost(&s, &before);
    let mut rows = Rows::default();
    let paid = listed(&mut s, &picks, QUOTE[STOCK], &mut rows);
    // The quote values every quarter share in whole cents, so each lot is
    // paid the worth of its own units.
    let each: Vec<u64> = picks
        .iter()
        .map(|p| worth(p.units, QUOTE[STOCK]).unwrap())
        .collect();
    assert_eq!(paid, Some(each.iter().sum()));
    assert_eq!(s.index.lots.len(), 4);
    assert_eq!(units_at(&s, 0), held[0] - SHARE / 3);
    assert_eq!(units_at(&s, 1), held[1]);
    assert_eq!(units_at(&s, 2), held[3]);
    assert_eq!(units_at(&s, 3), held[4] - 1);
    assert_eq!(
        lots::total_units(&s.index),
        held.iter().sum::<u64>() - SHARE / 3 - held[2] - 1
    );
    assert_rebuilt(&s, &before);
    // The rows' US gains are the cash less the cost the lots gave up.
    let gained: i64 = rows.iter().flatten().map(|row| row[0]).sum();
    let cost = cost_before - us_cost(&s, &before);
    assert_eq!(gained, paid.unwrap() as i64 - cost as i64);
}

#[test]
fn each_lot_sold_at_a_loss_names_its_pool_in_the_order_sold() {
    // At these quotes some of the five lots are sold at a gain, some at a
    // loss, for one owner or both.
    let mut seen = [false; 2];
    for quote in [QUOTE[STOCK], QUOTE[BOND], QUOTE[STOCK] / 2, 2 * QUOTE[BOND]] {
        let s = five_lots();
        let picks: Vec<Pick> = (0..5)
            .map(|place| pick(place, units_at(&s, place) / 2))
            .collect();
        // Sold alone, a lot names its pool exactly when a row it records has
        // a figure below zero, and flags each country one of its rows does.
        let mut expected = vec![];
        for pick in &picks {
            let mut alone = s.clone();
            let (mut rows, mut losses, mut flags) = (Rows::default(), vec![], vec![]);
            let pool = alone.index.lots[pick.place].pool;
            listed_losses(
                &mut alone,
                &[*pick],
                quote,
                &mut rows,
                &mut losses,
                &mut flags,
            )
            .unwrap();
            let below = |c: usize| rows.iter().flatten().any(|row| row[c] < 0);
            let lost = below(0) || below(1);
            assert_eq!(losses, if lost { vec![pool] } else { vec![] });
            assert_eq!(flags, [[below(0), below(1)]]);
            seen[usize::from(lost)] = true;
            expected.extend(losses);
        }
        // Sold together, the pools follow, after what the list held, and
        // each lot sold flags its losses.
        let mut together = s.clone();
        let (mut rows, mut losses, mut flags) = (Rows::default(), vec![7], vec![[true, true]]);
        listed_losses(
            &mut together,
            &picks,
            quote,
            &mut rows,
            &mut losses,
            &mut flags,
        )
        .unwrap();
        assert_eq!(losses[0], 7);
        assert_eq!(losses[1..], expected[..]);
        assert_eq!(flags.len(), 1 + picks.len());
    }
    assert_eq!(seen, [true; 2]);
}

#[test]
fn selling_every_lot_listed_empties_the_sleeve() {
    let mut s = five_lots();
    let before = s.index.clone();
    let picks: Vec<Pick> = (0..5)
        .map(|place| pick(place, units_at(&s, place)))
        .collect();
    let each: u64 = picks
        .iter()
        .map(|p| worth(p.units, QUOTE[BOND]).unwrap())
        .sum();
    let mut rows = Rows::default();
    assert_eq!(listed(&mut s, &picks, QUOTE[BOND], &mut rows), Some(each));
    assert!(s.index.lots.is_empty());
    assert_eq!(lots::total_units(&s.index), 0);
    assert_rebuilt(&s, &before);
}

#[test]
fn the_lots_of_one_pool_are_one_order_valued_once() {
    // Two lots of pool 0 and one of pool 3, one share each, at $10.004 a
    // share. Each pool is one order: pool 0's two shares are worth $20.008,
    // $20.01 once rounded, paid $10.00 and then $10.01; pool 3's share is
    // paid $10.00. Valued lot by lot, pool 0 would bring $20.00.
    let mut s = sleeve(&[
        (0, 0, SHARE, 900, 40),
        (1, 3, SHARE, 900, 30),
        (2, 0, SHARE, 900, 20),
    ]);
    let quote = 100_040_000_000;
    assert_eq!(worth(SHARE, quote), Some(1000));
    let picks: Vec<Pick> = (0..3).map(|place| pick(place, SHARE)).collect();
    let mut rows = Rows::default();
    assert_eq!(listed(&mut s, &picks, quote, &mut rows), Some(3001));
    assert!(s.index.lots.is_empty());
}

#[test]
fn each_pool_bears_its_commission_by_the_running_total() {
    // The same sale, pool 0's order bearing a commission of 7 cents and pool
    // 3's of 5. Pool 0's order is worth $20.01: its first lot, worth $10.00,
    // bears 7 x 1000 / 2001 = 3 cents rounded down, and the second the other
    // 4. Pool 3's lot bears all 5. The cash is $30.01 less 12 cents.
    let mut s = sleeve(&[
        (0, 0, SHARE, 900, 40),
        (1, 3, SHARE, 900, 30),
        (2, 0, SHARE, 900, 20),
    ]);
    let quote = 100_040_000_000;
    let order = |place: usize, commission: u64, order: u64| Pick {
        place,
        units: SHARE,
        commission,
        order,
    };
    let picks = [
        order(0, 7, 2 * SHARE),
        order(1, 5, SHARE),
        order(2, 7, 2 * SHARE),
    ];
    let mut rows = Rows::default();
    assert_eq!(listed(&mut s, &picks, quote, &mut rows), Some(2989));
    let o = lots::Order {
        quote,
        commission: 7,
        units: 2 * SHARE,
    };
    assert_eq!(
        (
            lots::commission_part(&o, 0, SHARE),
            lots::commission_part(&o, SHARE, SHARE)
        ),
        (3, 4)
    );
    // A commission larger than the order is worth leaves the lot nothing.
    let mut s = sleeve(&[(0, 3, SHARE, 900, 30)]);
    let mut rows = Rows::default();
    assert_eq!(
        listed(&mut s, &[order(0, 2_000, SHARE)], quote, &mut rows),
        Some(0)
    );
}

#[test]
fn an_empty_list_sells_nothing() {
    let mut s = five_lots();
    let before = s.index.clone();
    let mut rows = Rows::default();
    assert_eq!(listed(&mut s, &[], QUOTE[STOCK], &mut rows), Some(0));
    assert_eq!(s.index.lots.len(), 5);
    assert!(rows[0].is_empty() && rows[1].is_empty());
    assert_rebuilt(&s, &before);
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

#[test]
fn a_purchase_by_units_costs_what_they_are_worth() {
    let mut s = five_lots();
    let units = 7 * SHARE / 3;
    lots::buy_units(
        &mut s.index,
        &mut s.records,
        units,
        QUOTE[STOCK],
        0,
        RATE as u64,
        9,
    )
    .unwrap();
    let bought = s
        .index
        .lots
        .iter()
        .find(|t| t.metadata.entered == 5)
        .unwrap();
    assert_eq!(
        (bought.holding, bought.pool),
        (lots::PURCHASE_HOLDING, PURCHASE_POOL)
    );
    assert_eq!(bought.metadata.cost, QUOTE[STOCK]);
    let book = &s.records[shard(PURCHASE_POOL)];
    assert_eq!(book.shares(bought.holding, bought.slot), units);
    let cost = worth(units, QUOTE[STOCK]).unwrap();
    let us: u64 = (0..2)
        .map(|owner| {
            book.entry(0, owner, books::Key::Lot(bought.holding, bought.slot))
                .1
        })
        .sum();
    assert_eq!(us, cost);
    // No units: no lot.
    lots::buy_units(
        &mut s.index,
        &mut s.records,
        0,
        QUOTE[STOCK],
        0,
        RATE as u64,
        9,
    )
    .unwrap();
    assert_eq!(s.index.lots.len(), 6);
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
        commission: u64,
    ) -> Result<(), &'static str> {
        let s = &mut self.sleeves[sleeve];
        lots::buy_units(
            &mut s.index,
            &mut s.records,
            units,
            quote,
            commission,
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
fn an_order_conserves_cash_and_trades_what_it_lists() {
    let (mut cash, mut who, mut lots) = household(1_000);
    let order = Order {
        // The first sheltered account exchanges $50.00 of stock for bonds.
        plan: vec![[-5_000, 5_000], [0, 0]],
        sales: [
            vec![pick(1, SHARE), pick(3, SHARE / 4)],
            vec![pick(0, SHARE / 2)],
        ],
        fee: 7,
        buys: [3 * SHARE / 2, SHARE / 8],
        commissions: [0, 0],
    };
    let sold = [
        worth(SHARE, QUOTE[STOCK]).unwrap() + worth(SHARE / 4, QUOTE[STOCK]).unwrap(),
        worth(SHARE / 2, QUOTE[BOND]).unwrap(),
    ];
    let bought = [
        worth(3 * SHARE / 2, QUOTE[STOCK]).unwrap(),
        worth(SHARE / 8, QUOTE[BOND]).unwrap(),
    ];
    let held = units_held(&lots);
    let before = [
        lots.sleeves[STOCK].index.clone(),
        lots.sleeves[BOND].index.clone(),
    ];
    let done = execute(&mut cash, &mut who, &mut lots, TAXABLE, 5, QUOTE, &order);
    assert_eq!(done, Ok(Executed { sold, bought }));
    assert_eq!(who.tax_month, 5);
    // The taxable cash moved by the sales, the fee and the purchases.
    assert_eq!(
        cash.accounts[TAXABLE].cash,
        1_000 + sold[STOCK] + sold[BOND] - 7 - bought[STOCK] - bought[BOND]
    );
    assert_eq!(cash.accounts[TAXABLE].units, [0, 0]);
    assert_eq!(cash.bill, 0);
    assert_eq!(
        units_held(&lots),
        [
            held[STOCK] - SHARE - SHARE / 4 + 3 * SHARE / 2,
            held[BOND] - SHARE / 2 + SHARE / 8
        ]
    );
    // The sheltered exchange: the stock sold paid at least what was asked,
    // exactly that was spent on bonds, and the rest stays as cash.
    let first = cash.accounts[0];
    let paid = worth(400 * SHARE - first.units[STOCK], QUOTE[STOCK]).unwrap();
    assert!(paid >= 5_000 && first.cash == paid - 5_000);
    assert!(first.units[BOND] > 300 * SHARE);
    assert_eq!(cash.accounts[1].units, [400 * SHARE, 300 * SHARE]);
    assert_eq!(cash.accounts[1].cash, 0);
    // Each sleeve's index reads its books: the lots that remain and the
    // lot bought, the last received.
    for sleeve in [STOCK, BOND] {
        let s = &lots.sleeves[sleeve];
        assert_eq!(s.index.received, before[sleeve].received + 1);
        let mut with_purchase = before[sleeve].clone();
        with_purchase.lots = s.index.lots.clone();
        with_purchase.received += 1;
        assert_eq!(s.index.lots.len(), 6);
        assert_rebuilt(s, &with_purchase);
    }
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
            commissions: [0, 0],
            ..nothing.clone()
        },
        Order {
            buys: [6 * SHARE, 5 * SHARE],
            commissions: [0, 0],
            ..nothing.clone()
        },
        // Units whose worth does not fit.
        Order {
            buys: [u64::MAX, 0],
            commissions: [0, 0],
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
            commissions: [0, 0],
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
        commissions: [0, 0],
        ..Order::default()
    };
    let done = execute(&mut cash, &mut who, &mut lots, TAXABLE, 5, [1, 1], &order);
    assert_eq!(
        done,
        Err(Fault::Lots("scheduled holdings exceed the book range"))
    );
    assert_eq!(cash.accounts[TAXABLE].cash, 10_000);
}

#[test]
fn an_empty_order_changes_only_the_month() {
    let (mut cash, mut who, mut lots) = household(1_000);
    let held = units_held(&lots);
    let done = execute(
        &mut cash,
        &mut who,
        &mut lots,
        TAXABLE,
        8,
        QUOTE,
        &Order::default(),
    );
    assert_eq!(done, Ok(Executed::default()));
    assert_eq!(who.tax_month, 8);
    assert_eq!(cash.accounts[TAXABLE].cash, 1_000);
    assert_eq!(units_held(&lots), held);
    assert!(lots.rows[0].is_empty() && lots.rows[1].is_empty());
}

#[test]
fn a_purchase_costs_its_worth_and_its_commission() {
    let (mut cash, mut who, mut lots) = household(100_000);
    let held = units_held(&lots);
    let order = Order {
        buys: [SHARE, 0],
        commissions: [250, 0],
        ..Order::default()
    };
    let done = execute(&mut cash, &mut who, &mut lots, TAXABLE, 8, QUOTE, &order).unwrap();
    let cost = worth(SHARE, QUOTE[STOCK]).unwrap() + 250;
    assert_eq!(done.bought, [cost, 0]);
    assert_eq!(cash.accounts[TAXABLE].cash, 100_000 - cost);
    assert_eq!(units_held(&lots), [held[STOCK] + SHARE, held[BOND]]);
}
