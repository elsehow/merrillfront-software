//! Integer lot selection and pool indexing for scheduled holdings.

use crate::postings::{self, convert, sells_before, units_for, units_to_raise, LotKey, RATE};
use crate::year::{clamp, deemed, deemed_gain, gain_of, record, step_up, Gains, Rows};
use crate::{Books, Key, Part};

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
    /// The cents `take` units are paid after `before` units of the same sale.
    fn cents(&self, before: u64, take: u64) -> u64;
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

/// What a death does to a shard: the decedent's pool deemed sold, a lot passed
/// to the heir, a lot's US cost stepped up, the purchase holding retitled.
pub trait Inherit {
    /// Move the decedent's `q` units of a pool to `value` Canadian cents, giving
    /// the cost it carried. Stops if the pool is not held.
    fn deem(&mut self, died: usize, pool: usize, q: u64, value: u64) -> u64;
    /// Pass the decedent's part of a lot to the heir, carrying its costs.
    fn pass_lot(&mut self, holding: usize, slot: usize, died: usize, heir: usize);
    /// The units and US cost the heir holds of a lot.
    fn lot_entry(&self, heir: usize, holding: usize, slot: usize) -> (u64, u64);
    /// Restate the heir's `q` units of a lot at `basis` US cents. Stops if none are held.
    fn step_lot(&mut self, heir: usize, holding: usize, slot: usize, q: u64, basis: u64);
    /// Give a holding wholly to the heir.
    fn retitle_to(&mut self, holding: usize, heir: usize);
}

impl Inherit for Books {
    fn deem(&mut self, died: usize, pool: usize, q: u64, value: u64) -> u64 {
        match self.rebase(CANADA, died, Key::Pool(pool), q, value) {
            Some(cost) => cost,
            None => panic!("held pool"),
        }
    }

    fn pass_lot(&mut self, holding: usize, slot: usize, died: usize, heir: usize) {
        let mut successors = Vec::new();
        successors.push(Part {
            person: heir,
            shares: 1,
        });
        let mut carry: Vec<u64> = Vec::new();
        carry.push(0);
        carry.push(0);
        Books::pass(self, holding, slot, died, &successors, &carry, &carry);
    }

    fn lot_entry(&self, heir: usize, holding: usize, slot: usize) -> (u64, u64) {
        self.entry(US, heir, Key::Lot(holding, slot))
    }

    fn step_lot(&mut self, heir: usize, holding: usize, slot: usize, q: u64, basis: u64) {
        match self.rebase(US, heir, Key::Lot(holding, slot), q, basis) {
            Some(_) => {}
            None => panic!("inherited lot"),
        }
    }

    fn retitle_to(&mut self, holding: usize, heir: usize) {
        let mut successors = Vec::new();
        successors.push(Part {
            person: heir,
            shares: 1,
        });
        self.retitle(holding, successors);
    }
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

/// What taking from one lot gave: the units taken, what is left to take,
/// whether the lot is used up, and the books' receipt.
pub struct Taken<R> {
    pub take: u64,
    pub left: u64,
    pub exhausted: bool,
    pub receipt: R,
}

/// Sell the selected lot from its pool's shard, as the next part of a sale that
/// has sold `before` units, or stop when no shares can be taken.
pub fn sell_lot<B: SaleBook>(
    records: &mut [B],
    selected: Selection,
    before: u64,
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
    let proceeds = quote.cents(before, take);
    let receipt = book.sell(selected.account, selected.slot, take, proceeds);
    Some(Taken {
        take,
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

/// The units a sale has sold once `take` follow `before`: at most the largest count.
fn through(before: u64, take: u64) -> u64 {
    match before.checked_add(take) {
        Some(units) => units,
        None => u64::MAX,
    }
}

/// Consume the highest-priority end of a ticket list. The caller retains the
/// active prefix. A partial sale ends the request without removing its ticket.
/// One call is one sale: each lot is paid as the next part of it.
pub fn liquidate<B: SaleBook, T: SaleTicket, O: Observe<B, T, B::Receipt>>(
    records: &mut [B],
    tickets: &[T],
    active: &mut usize,
    mut left: u64,
    full: bool,
    quote: &impl Proceeds,
    observe: &mut O,
) -> u64 {
    let mut sold: u64 = 0;
    while *active > 0 {
        let last = *active - 1;
        let ticket = &tickets[last];
        let Some(sale) = sell_lot(records, ticket.select(), sold, left, full, quote) else {
            break;
        };
        observe.observe(records, ticket, sale.receipt);
        left = sale.left;
        if !sale.exhausted {
            break;
        }
        *active = last;
        sold = through(sold, sale.take);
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

/// The cents `units` are worth at `quote`: the largest amount when they do not fit.
fn worth_of(units: u64, quote: u64) -> u64 {
    match postings::worth(units, quote) {
        Some(cents) => cents,
        None => u64::MAX,
    }
}

/// An integer quote: hundred-millionths of a cent a share. A part of a sale is
/// paid what the units sold through it are worth less what those sold before
/// it were, so the parts add up to the worth of all the units sold, rounded
/// once.
impl Proceeds for u64 {
    fn cents(&self, before: u64, take: u64) -> u64 {
        worth_of(through(before, take), *self) - worth_of(before, *self)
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

/// The weights of a holding the two owners hold in these share units: each
/// owner who has units, in order. `None` if neither has any or the units do
/// not add up to a `u64`.
fn title(units: [u64; 2]) -> Option<Vec<Part>> {
    match units[0].checked_add(units[1]) {
        None => None,
        Some(total) => {
            if total == 0 {
                return None;
            }
            let mut owners = Vec::new();
            if units[0] != 0 {
                owners.push(Part {
                    person: 0,
                    shares: units[0],
                });
            }
            if units[1] != 0 {
                owners.push(Part {
                    person: 1,
                    shares: units[1],
                });
            }
            Some(owners)
        }
    }
}

/// A holding keys its US costs by lot and pools its Canadian costs.
fn pooled() -> Vec<bool> {
    let mut flags = Vec::new();
    flags.push(false);
    flags.push(true);
    flags
}

/// A sleeve's opening state, for `pools` pools of which purchases go to
/// `purchase_pool`, its three holdings held in `units`: the books every shard
/// starts as (no cash, no lot, no record; distinct titles for each sole owner
/// and the purchase instruction), the number of shards (one per `GROUP` pools)
/// and the index (no lot, nothing cached). `None` if the purchase pool is not
/// one of the pools or a holding's units are not weights.
pub fn open(
    pools: usize,
    purchase_pool: usize,
    units: [[u64; 2]; 3],
) -> Option<(Books, usize, Index)> {
    if purchase_pool >= pools {
        return None;
    }
    let Some(first) = title(units[0]) else {
        return None;
    };
    let Some(second) = title(units[1]) else {
        return None;
    };
    let Some(purchase) = title(units[2]) else {
        return None;
    };
    let mut shard = Books::new(2);
    shard.open_account(pooled(), first);
    shard.open_account(pooled(), second);
    shard.open_account(pooled(), purchase);
    let mut cache = Vec::with_capacity(pools);
    let mut pool: usize = 0;
    while pool < pools {
        cache.push([(0, 0); 2]);
        pool += 1;
    }
    let partial: usize = if pools % GROUP == 0 { 0 } else { 1 };
    let index = Index {
        lots: Vec::new(),
        pools: cache,
        totals: [(0, 0); 2],
        purchase_pool,
        received: 0,
    };
    Some((shard, pools / GROUP + partial, index))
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
    // The lots received can no longer be counted, or no longer have room.
    if index.received >= usize::MAX as u64 {
        return Err("scheduled lots exceed the book range");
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
    // The translated `insert` returns only below the length, so a lot sold
    // after every listed lot is pushed.
    if at == index.lots.len() {
        index.lots.push(ticket);
    } else {
        index.lots.insert(at, ticket);
    }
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

/// Buy `units` of a sleeve at an integer `quote`, for the cents they are
/// `worth`, its Canadian cost at the integer exchange rate `fx`, as one lot of
/// the purchase holding.
pub fn buy_units<S: Intake + PoolBook>(
    index: &mut Index,
    records: &mut [S],
    units: u64,
    quote: u64,
    fx: u64,
    day: u64,
) -> Result<(), &'static str> {
    if units == 0 {
        return Ok(());
    }
    let Some(cents) = postings::worth(units, quote) else {
        return Err("unrepresentable scheduled lot cost");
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
        units,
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
/// totals, record the lot's gains in the year's rows, and say whether the lot
/// was sold at a loss. It owns the state it changes; `sell` moves it in from
/// the caller and back.
struct Effects<T: Terms> {
    pools: Vec<[(u64, u64); 2]>,
    totals: [(u64, u64); 2],
    fx: u64,
    terms: T,
    gains: Gains,
    rows: Rows,
    /// Whether the gains recorded of the lot last observed include a US or a
    /// Canadian loss of some owner.
    lost: bool,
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
        self.lost = false;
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
            if us < 0 || ca < 0 {
                self.lost = true;
            }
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
        lost: false,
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

/// After a lot of `pool` was observed: the pool joins `losses` when its
/// recorded gains include a loss, while they number fewer than `usize::MAX`.
fn note_loss<T: Terms>(effects: &Effects<T>, pool: usize, losses: &mut Vec<usize>) {
    if effects.lost && losses.len() < usize::MAX {
        losses.push(pool);
    }
}

/// One lot of a listed sale: its place in the sleeve's list (`Index::lots`,
/// ascending in the sale order) and the share units to sell from it.
#[derive(Clone, Copy, Debug)]
pub struct Pick {
    pub place: usize,
    pub units: u64,
}

/// Sell the listed lots at an integer `quote`, with the Canadian proceeds at
/// the integer exchange rate `fx`, recording each lot's gains. One pass over
/// the sleeve's list: a pick sells its units from the lot at its place, and the
/// picks are read in order, so their places must rise. Each lot is a sale of
/// its own, paid `worth` of the units it gives; the cash is those amounts
/// added up. A lot sold out leaves the list and the others keep their order.
/// `None` if the list was not met as given: a place out of order or past the
/// end, a pick of no units or of more than its lot holds, or cash that does
/// not fit. The sales made stay. The pool of each lot sold whose recorded
/// gains include a US or a Canadian loss of some owner joins `losses`, in the
/// order sold (while they number fewer than `usize::MAX`, which no machine
/// can hold).
pub fn sell_listed<S: SaleBook<Receipt = crate::Sale> + PoolBook, T: Terms>(
    index: &mut Index,
    records: &mut [S],
    picks: &[Pick],
    quote: u64,
    fx: u64,
    terms: T,
    gains: &mut Gains,
    rows: &mut Rows,
    losses: &mut Vec<usize>,
) -> Option<u64> {
    let mut effects = Effects {
        pools: core::mem::replace(&mut index.pools, Vec::new()),
        totals: index.totals,
        fx,
        terms,
        gains: *gains,
        rows: core::mem::replace(rows, [Vec::new(), Vec::new()]),
        lost: false,
    };
    let mut kept = Vec::with_capacity(index.lots.len());
    let mut paid: u64 = 0;
    let mut met = true;
    let mut next: usize = 0;
    let mut i: usize = 0;
    while i < index.lots.len() {
        let ticket = index.lots[i];
        let mut gone = false;
        if next < picks.len() && picks[next].place == i {
            let units = picks[next].units;
            next += 1;
            match sell_lot(records, ticket.select(), 0, units, false, &quote) {
                Some(sale) => {
                    effects.observe(records, &ticket, sale.receipt);
                    note_loss(&effects, ticket.pool, losses);
                    match paid.checked_add(quote.cents(0, sale.take)) {
                        Some(sum) => paid = sum,
                        None => met = false,
                    }
                    if sale.left != 0 {
                        met = false;
                    }
                    gone = sale.exhausted;
                }
                None => met = false,
            }
        }
        if !gone {
            kept.push(ticket);
        }
        i += 1;
    }
    index.lots = kept;
    index.pools = effects.pools;
    index.totals = effects.totals;
    *gains = effects.gains;
    *rows = effects.rows;
    if met && next == picks.len() {
        Some(paid)
    } else {
        None
    }
}

/// The step-up of a holding's lots at a death: the share stepped up, a whole
/// number over `RATE`, and the day a whole step-up restarts the holding period at.
#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub share: u64,
    pub start_day: u64,
}

/// Put the list back in the sale order (ascending: the lot sold first is
/// last) by insertion. The order is total because `entered` is distinct, so
/// the sorted list is unique and this gives the same one as any correct sort.
fn sort_lots(list: &mut Vec<Ticket<Scheduling>>) {
    let mut i: usize = 1;
    while i < list.len() {
        let mut j = i;
        while j > 0 && sells_before(list[j - 1].metadata.key(), list[j].metadata.key()) {
            list.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
}

/// Pass the decedent's lots to the heir, stepping up the US basis of the
/// holdings `steps` name, and, when `deemed_sale`, sell the decedent's
/// Canadian pools to the heir at the sleeve's integer `quote`, the exchange
/// rate `fx`. Gives the Canadian gain of the deemed sale, in nominal
/// Canadian cents. Every lot is passed: one the decedent holds none of keeps
/// its shares and costs and lists the decedent no more. The pool cache is
/// read as it stood before the death and refreshed only at the end.
pub fn pass<S: Inherit + PoolBook>(
    index: &mut Index,
    records: &mut [S],
    died: usize,
    steps: [Option<Step>; 3],
    deemed_sale: bool,
    quote: u64,
    fx: u64,
) -> i64 {
    let heir = 1 - died;
    let mut gain: i64 = 0;
    if deemed_sale {
        // One valuation per pool, before the spouse takes the shares.
        let mut pool: usize = 0;
        while pool < index.pools.len() {
            let q = index.pools[pool][died].0;
            if q > 0 {
                let value = match deemed(q, quote, fx) {
                    Some(value) => value,
                    None => u64::MAX,
                };
                let cost = records[shard(pool)].deem(died, pool, q, value);
                gain = clamp(gain as i128 + deemed_gain(value, cost) as i128);
            }
            pool += 1;
        }
    }
    let mut i: usize = 0;
    while i < index.lots.len() {
        let t = index.lots[i];
        let step = steps[t.holding];
        records[shard(t.pool)].pass_lot(t.holding, t.slot, died, heir);
        // The US fraction counted for spouses can differ from either
        // owner's contributions. Apply it to the combined lot basis.
        match step {
            Some(step) => {
                let (q, cost) = records[shard(t.pool)].lot_entry(heir, t.holding, t.slot);
                let value = match postings::worth(q, quote) {
                    Some(value) => value,
                    None => u64::MAX,
                };
                let basis = match step_up(cost, value, step.share) {
                    Some(basis) => basis,
                    None => u64::MAX,
                };
                // The new key: the cost of a share moves toward the quote by
                // the share, as the basis moves toward the value.
                index.lots[i].metadata.cost = match step_up(t.metadata.cost, quote, step.share) {
                    Some(cost) => cost,
                    None => u64::MAX,
                };
                // A whole step-up restarts the holding period at the inherited
                // start; the earlier of two days is the earlier of two dates.
                if step.share as u128 >= RATE && step.start_day < t.metadata.day {
                    index.lots[i].metadata.day = step.start_day;
                }
                records[shard(t.pool)].step_lot(heir, t.holding, t.slot, q, basis);
            }
            None => {}
        }
        i += 1;
    }
    let purchase = shard(index.purchase_pool);
    records[purchase].retitle_to(PURCHASE_HOLDING, heir);
    sort_lots(&mut index.lots);
    let mut pool: usize = 0;
    while pool < index.pools.len() {
        refresh(index, records, pool);
        pool += 1;
    }
    gain
}
