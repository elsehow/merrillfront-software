//! Integer lot selection and pool indexing for scheduled holdings.

use crate::postings::{self, convert, sells_before, units_for, units_to_raise, LotKey};
use crate::year::{gain_of, record, Gains, Rows};
use crate::{Books, Key};

pub const GROUP: usize = 8;

/// The Canadian books' index.
pub const CANADA: usize = 1;

/// The US books' index.
const US: usize = 0;

pub fn shard(pool: usize) -> usize {
    pool / GROUP
}

pub trait SaleBook {
    type Receipt;

    fn held(&self, account: usize, slot: usize) -> u64;
    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> Self::Receipt;
}

pub trait Proceeds {
    fn cents(&self, take: u64) -> u64;
}

pub trait PoolBook {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64);
}

/// What receiving a lot needs of a shard: the slot the next lot takes, and taking it in.
pub trait Intake {
    fn slots(&self, holding: usize) -> usize;
    /// Stops if the books refuse the lot.
    fn acquire(&mut self, holding: usize, pool: usize, day: u64, q: u64, basis: [u64; 2]);
}

impl SaleBook for Books {
    type Receipt = crate::Sale;

    fn held(&self, account: usize, slot: usize) -> u64 {
        self.shares(account, slot)
    }

    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> crate::Sale {
        match self.sell_and_sweep(account, slot, take, proceeds) {
            Some(sale) => sale,
            None => panic!("held lot"),
        }
    }
}

impl PoolBook for Books {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64) {
        self.entry(CANADA, owner, Key::Pool(pool))
    }
}

impl Intake for Books {
    fn slots(&self, holding: usize) -> usize {
        Books::slots(self, holding)
    }

    fn acquire(&mut self, holding: usize, pool: usize, day: u64, q: u64, basis: [u64; 2]) {
        let mut costs = Vec::new();
        costs.push(basis[0]);
        costs.push(basis[1]);
        assert!(Books::acquire(self, holding, pool, day, q, 0, &costs));
    }
}

pub struct Selection {
    pub pool: usize,
    pub account: usize,
    pub slot: usize,
}

pub trait SaleTicket {
    fn select(&self) -> Selection;
}

/// A stored lot address with the scheduling metadata its observer needs.
#[derive(Clone, Copy, Debug)]
pub struct Ticket<M> {
    pub holding: usize,
    pub slot: usize,
    pub pool: usize,
    pub metadata: M,
}

impl<M> SaleTicket for Ticket<M> {
    fn select(&self) -> Selection {
        Selection {
            pool: self.pool,
            account: self.holding,
            slot: self.slot,
        }
    }
}

/// What taking from one lot gave: what is left to take, whether the lot is
/// used up, and the books' receipt.
pub struct Taken<R> {
    pub left: u64,
    pub exhausted: bool,
    pub receipt: R,
}

/// Sell the selected lot from its pool's shard, or stop when no shares can be taken.
pub fn sell_lot<B: SaleBook>(
    records: &mut [B],
    selected: Selection,
    left: u64,
    full: bool,
    quote: &impl Proceeds,
) -> Option<Taken<B::Receipt>> {
    let book = &mut records[shard(selected.pool)];
    let held = book.held(selected.account, selected.slot);
    let take = if full || left >= held { held } else { left };
    if take == 0 {
        return None;
    }
    let proceeds = quote.cents(take);
    let receipt = book.sell(selected.account, selected.slot, take, proceeds);
    Some(Taken {
        left: if full { left } else { left - take },
        exhausted: take == held,
        receipt,
    })
}

/// What the caller does after each sale of a lot, with the books as the sale left them.
/// `R` is always `B::Receipt`; the translator cannot yet state the projection in this signature.
pub trait Observe<B: SaleBook, T, R> {
    fn observe(&mut self, records: &[B], ticket: &T, receipt: R);
}

/// Consume the highest-priority end of a ticket list. The caller retains the
/// active prefix. A partial sale ends the request without removing its ticket.
pub fn liquidate<B: SaleBook, T: SaleTicket, O: Observe<B, T, B::Receipt>>(
    records: &mut [B],
    tickets: &[T],
    active: &mut usize,
    mut left: u64,
    full: bool,
    quote: &impl Proceeds,
    observe: &mut O,
) -> u64 {
    while *active > 0 {
        let last = *active - 1;
        let ticket = &tickets[last];
        let Some(sale) = sell_lot(records, ticket.select(), left, full, quote) else {
            break;
        };
        observe.observe(records, ticket, sale.receipt);
        left = sale.left;
        if !sale.exhausted {
            break;
        }
        *active = last;
    }
    left
}

/// Replace one pool entry and maintain the total for this owner.
fn refresh_entry(total: &mut (u64, u64), cached: &mut (u64, u64), current: (u64, u64)) {
    total.0 = total.0 - cached.0 + current.0;
    total.1 = total.1 - cached.1 + current.1;
    *cached = current;
}

pub fn refresh_pool_entry<B: PoolBook>(
    records: &[B],
    total: &mut (u64, u64),
    cached: &mut (u64, u64),
    pool: usize,
    owner: usize,
) {
    let current = records[shard(pool)].pool_entry(pool, owner);
    refresh_entry(total, cached, current);
}

/// An integer quote: hundred-millionths of a cent a share.
impl Proceeds for u64 {
    fn cents(&self, take: u64) -> u64 {
        match postings::worth(take, *self) {
            Some(cents) => cents,
            None => u64::MAX,
        }
    }
}

/// The holding a purchase enters, among a sleeve's three.
pub const PURCHASE_HOLDING: usize = 2;

/// What a scheduled lot carries for the sale order and the holding period.
#[derive(Clone, Copy, Debug)]
pub struct Scheduling {
    /// The day the lot was acquired, as `day` counts it (the date a step-up
    /// may move); `date_of` gives the date back.
    pub day: u64,
    /// A sale takes the lot with the highest US cost of a share first: the
    /// price it was bought at, or stepped up to at a death, or for a lot held
    /// at the start its cost divided by its units, rounded to 1e-8 of a cent
    /// (`cost`, in the units of a quote). At an equal cost it takes the lot
    /// acquired later (the `day` the ticket carries, which a step-up may
    /// move), then the one `entered` later. No floating point; no Lean
    /// statement of the rule exists yet. The cost is set on receipt or at a
    /// step-up and a partial sale leaves it. The list is kept ascending by
    /// this order and sold from its end.
    pub cost: u64,
    /// Distinct for every lot of these holdings, never changed, so the order
    /// is total and does not depend on the stability of a sort.
    pub entered: u64,
}

impl Scheduling {
    pub fn key(&self) -> LotKey {
        LotKey {
            cost: self.cost,
            day: self.day,
            entered: self.entered,
        }
    }
}

/// The integer part of a sleeve's holdings: the lots in sale order, a cache
/// of each pool's Canadian entry and its totals.
#[derive(Clone, Debug)]
pub struct Index {
    /// Ascending in the sale order (`Scheduling`): the lot sold first is last.
    pub lots: Vec<Ticket<Scheduling>>,
    /// Read index, refreshed only from the books' pool entries.
    pub pools: Vec<[(u64, u64); 2]>,
    pub totals: [(u64, u64); 2],
    pub purchase_pool: usize,
    /// The number of lots ever received, the next lot's `entered`.
    pub received: u64,
}

/// Whether `extra` more fits beside both owners' `a` and `b`, even after
/// passing everything to one owner.
fn fits(a: u64, b: u64, extra: u64) -> bool {
    match a.checked_add(b) {
        Some(both) => match both.checked_add(extra) {
            Some(_) => true,
            None => false,
        },
        None => false,
    }
}

/// Where a lot of this `key` enters the list. The list is ascending in the
/// sale order, so the lots that sell after it, which come first, are those
/// `other` for which `sells_before(key, other)` holds: a prefix. This is the
/// first index where it fails, the same as `partition_point`.
fn insertion_point(list: &Vec<Ticket<Scheduling>>, key: LotKey) -> usize {
    let mut lo: usize = 0;
    let mut hi = list.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if sells_before(key, list[mid].metadata.key()) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Replace a pool's cached entries from the books and maintain the totals,
/// owner 0 then owner 1.
fn refresh_totals<S: PoolBook>(
    records: &[S],
    entries: &mut [(u64, u64); 2],
    totals: &mut [(u64, u64); 2],
    pool: usize,
) {
    refresh_pool_entry(records, &mut totals[0], &mut entries[0], pool, 0);
    refresh_pool_entry(records, &mut totals[1], &mut entries[1], pool, 1);
}

pub fn refresh<S: PoolBook>(index: &mut Index, records: &[S], pool: usize) {
    refresh_totals(records, &mut index.pools[pool], &mut index.totals, pool);
}

/// Receive a lot of `q` units and `basis` cents (US, Canadian) acquired on
/// `day`, whose sale-order cost is `cost`, or refuse it before changing anything.
pub fn receive<S: Intake + PoolBook>(
    index: &mut Index,
    records: &mut [S],
    holding: usize,
    pool: usize,
    day: u64,
    q: u64,
    basis: [u64; 2],
    cost: u64,
) -> Result<(), &'static str> {
    if q == 0 || q == u64::MAX {
        return Err("unrepresentable scheduled lot quantity");
    }
    if basis[0] == u64::MAX || basis[1] == u64::MAX {
        return Err("unrepresentable scheduled lot cost");
    }
    // Combined totals fit even after passing everything to one owner.
    if !fits(index.totals[0].0, index.totals[1].0, q)
        || !fits(index.totals[0].1, index.totals[1].1, basis[CANADA])
    {
        return Err("scheduled holdings exceed the book range");
    }
    let slot = records[shard(pool)].slots(holding);
    records[shard(pool)].acquire(holding, pool, day, q, basis);
    refresh(index, records, pool);
    let ticket = Ticket {
        holding,
        slot,
        pool,
        metadata: Scheduling {
            day,
            cost,
            entered: index.received,
        },
    };
    index.received += 1;
    // Those sold after the new lot come first; it is the latest entered,
    // so it is sold before any lot it ties with on cost and date.
    let at = insertion_point(&index.lots, ticket.metadata.key());
    index.lots.insert(at, ticket);
    Ok(())
}

/// Buy `cents` of a sleeve at an integer `quote`, its Canadian cost at the
/// integer exchange rate `fx`, as one lot of the purchase holding.
pub fn buy<S: Intake + PoolBook>(
    index: &mut Index,
    records: &mut [S],
    cents: u64,
    quote: u64,
    fx: u64,
    day: u64,
) -> Result<(), &'static str> {
    if cents == 0 {
        return Ok(());
    }
    let Some(q) = units_for(cents, quote) else {
        return Err("unrepresentable scheduled lot quantity");
    };
    let Some(canadian) = convert(cents, fx) else {
        return Err("unrepresentable scheduled lot cost");
    };
    let pool = index.purchase_pool;
    receive(
        index,
        records,
        PURCHASE_HOLDING,
        pool,
        day,
        q,
        [cents, canadian],
        quote,
    )
}

/// Whole share units held by both owners.
pub fn total_units(index: &Index) -> u64 {
    index.totals[0].0 + index.totals[1].0
}

/// The share units each owner holds.
pub fn owned(index: &Index) -> [u64; 2] {
    [index.totals[0].0, index.totals[1].0]
}

/// The cents a sale of every lot at an integer `quote` pays: `worth` of all
/// the units held, from the totals, rounded once.
pub fn worth(index: &Index, quote: u64) -> u64 {
    match postings::worth(total_units(index), quote) {
        Some(cents) => cents,
        None => u64::MAX,
    }
}

/// Whether a lot acquired on `day` is long term at this sale.
pub trait Terms {
    fn long(&self, day: u64) -> bool;
}

/// What a sale does after each lot sold: refresh the cached pool entry and
/// totals, and record the lot's gains in the year's rows. It owns the state it
/// changes; `sell` moves it in from the caller and back.
struct Effects<T: Terms> {
    pools: Vec<[(u64, u64); 2]>,
    totals: [(u64, u64); 2],
    fx: u64,
    terms: T,
    gains: Gains,
    rows: Rows,
}

impl<S: SaleBook + PoolBook, T: Terms> Observe<S, Ticket<Scheduling>, crate::Sale> for Effects<T> {
    fn observe(&mut self, records: &[S], t: &Ticket<Scheduling>, sold: crate::Sale) {
        let pool = t.pool;
        refresh_totals(records, &mut self.pools[pool], &mut self.totals, pool);
        let term = if self.terms.long(t.metadata.day) {
            1
        } else {
            0
        };
        let mut k: usize = 0;
        while k < sold.proceeds.len() {
            let part = sold.proceeds[k];
            let i = part.person;
            let us = gain_of(part.shares, crate::amount_of(i, &sold.costs[US]));
            let converted = match convert(part.shares, self.fx) {
                Some(cents) => cents,
                None => u64::MAX,
            };
            let ca = gain_of(converted, crate::amount_of(i, &sold.costs[CANADA]));
            record(&mut self.gains, &mut self.rows, i, term, us, ca);
            k += 1;
        }
    }
}

/// Sell about `cents` at an integer `quote`, or everything when `full`,
/// highest US cost first, with the Canadian proceeds at the integer exchange
/// rate `fx`, recording each lot's gains. Gives the cash of the trade: `worth`
/// of the units actually sold, rounded once for the whole sale.
pub fn sell<S: SaleBook<Receipt = crate::Sale> + PoolBook, T: Terms>(
    index: &mut Index,
    records: &mut [S],
    cents: u64,
    quote: u64,
    fx: u64,
    full: bool,
    terms: T,
    gains: &mut Gains,
    rows: &mut Rows,
) -> u64 {
    let asked = match units_to_raise(cents, quote) {
        Some(units) => units,
        None => u64::MAX,
    };
    let held = total_units(index);
    let mut active = index.lots.len();
    let mut effects = Effects {
        pools: core::mem::replace(&mut index.pools, Vec::new()),
        totals: index.totals,
        fx,
        terms,
        gains: *gains,
        rows: core::mem::replace(rows, [Vec::new(), Vec::new()]),
    };
    let left = liquidate(
        records,
        &index.lots,
        &mut active,
        asked,
        full,
        &quote,
        &mut effects,
    );
    index.pools = effects.pools;
    index.totals = effects.totals;
    *gains = effects.gains;
    *rows = effects.rows;
    if active < index.lots.len() {
        // The list keeps the tickets not consumed: its prefix.
        let mut kept = Vec::with_capacity(active);
        let mut i: usize = 0;
        while i < active {
            kept.push(index.lots[i]);
            i += 1;
        }
        index.lots = kept;
    }
    let sold = if full { held } else { asked - left };
    match postings::worth(sold, quote) {
        Some(cents) => cents,
        None => u64::MAX,
    }
}
