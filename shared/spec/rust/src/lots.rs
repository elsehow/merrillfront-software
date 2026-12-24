//! Integer lot selection and pool indexing for scheduled holdings.

use crate::ledger::{Bequest, Title};
use crate::postings::{self, convert, sells_before, LotKey, Lots, RATE};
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

/// A stored lot address with the scheduling metadata its observer needs.
#[derive(Clone, Copy, Debug)]
pub struct Ticket<M> {
    pub holding: usize,
    pub slot: usize,
    pub pool: usize,
    pub metadata: M,
}

impl<M> Ticket<M> {
    /// Where the lot is: its pool, holding and slot.
    pub fn select(&self) -> Selection {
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

/// The units a sale has sold once `take` follow `before`: at most the largest count.
fn through(before: u64, take: u64) -> u64 {
    match before.checked_add(take) {
        Some(units) => units,
        None => u64::MAX,
    }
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

/// An integer quote: hundred-millionths of a cent a share. A part of a sale is
/// paid what the units sold through it are worth less what those sold before
/// it were, so the parts add up to the worth of all the units sold, rounded
/// once (`postings::part_worth`); the largest amount when a figure does not
/// fit.
impl Proceeds for u64 {
    fn cents(&self, before: u64, take: u64) -> u64 {
        match postings::part_worth(*self, before, take) {
            Some(cents) => cents,
            None => u64::MAX,
        }
    }
}

/// One pool's order of a listed sale: its integer `quote`, its `charge` in
/// cents (what the order's fill costs against the quote: the broker's
/// commission and the spread), and the order's `units`.
#[derive(Clone, Copy, Debug)]
pub struct Order {
    pub quote: u64,
    pub charge: u64,
    pub units: u64,
}

/// The cents of an order's charge a part of it bears once `before` units
/// of it are sold: the charge is spread over the order by the running
/// total of what it is worth, rounded down once (the charge times the
/// worth sold through the part over the order's worth, less the same before
/// it), so the parts bear the whole charge and none bears more than it is
/// worth while the charge is at most the order's worth. None when the
/// order is worth nothing; the largest amount when a figure does not fit.
pub fn charge_part(order: &Order, before: u64, take: u64) -> u64 {
    let (Some(all), Some(through), Some(earlier)) = (
        postings::worth(order.units, order.quote),
        postings::worth(through(before, take), order.quote),
        postings::worth(before, order.quote),
    ) else {
        return u64::MAX;
    };
    if all == 0 {
        return 0;
    }
    let c = order.charge as u128;
    let after = c * through as u128 / all as u128;
    let prior = c * earlier as u128 / all as u128;
    if after < prior {
        return u64::MAX;
    }
    match postings::to_u64(after - prior) {
        Some(part) => part,
        None => u64::MAX,
    }
}

/// A part of an order is paid what its units are worth (`u64` as `Proceeds`)
/// less the part of the charge it bears, and nothing when the charge
/// is larger: what the broker pays, at the fill, after its commission.
impl Proceeds for Order {
    fn cents(&self, before: u64, take: u64) -> u64 {
        self.quote
            .cents(before, take)
            .saturating_sub(charge_part(self, before, take))
    }
}

/// The units of `pool` the sale has sold so far: none for a pool past the
/// running totals.
fn sold_of(sold: &[u64], pool: usize) -> u64 {
    if pool < sold.len() {
        sold[pool]
    } else {
        0
    }
}

/// `take` more units of `pool` sold, at most the largest count.
fn add_sold(sold: &mut [u64], pool: usize, take: u64) {
    if pool < sold.len() {
        sold[pool] = through(sold[pool], take);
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

/// The books every shard of a sleeve opens as, its three holdings held in
/// `units`: no cash, no lot, no record; distinct titles for each sole owner
/// and the purchase instruction. `None` if a holding's units are not weights.
fn blank(units: &[[u64; 2]; 3]) -> Option<Books> {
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
    Some(shard)
}

/// `shards` and `more` further [`blank`] ones.
fn blanks<S: From<Books>>(
    units: &[[u64; 2]; 3],
    more: usize,
    mut shards: Vec<S>,
) -> Option<Vec<S>> {
    if more == 0 {
        return Some(shards);
    }
    let Some(shard) = blank(units) else {
        return None;
    };
    shards.push(S::from(shard));
    blanks(units, more - 1, shards)
}

/// A sleeve with no lot, of `pools` pools of which purchases go to
/// `purchase_pool`, its three holdings held in `units`: one shard for each
/// `GROUP` pools, nothing cached and no loss. `None` if the purchase pool is
/// not one of the pools or a holding's units are not weights.
pub fn open<S: From<Books>>(
    pools: usize,
    purchase_pool: usize,
    units: &[[u64; 2]; 3],
) -> Option<Sleeve<S>> {
    if purchase_pool >= pools {
        return None;
    }
    let mut cache = Vec::with_capacity(pools);
    let mut losses = Vec::with_capacity(pools);
    let mut pool: usize = 0;
    while pool < pools {
        cache.push([(0, 0); 2]);
        losses.push(None);
        pool += 1;
    }
    let partial: usize = if pools % GROUP == 0 { 0 } else { 1 };
    let Some(shards) = blanks(units, pools / GROUP + partial, Vec::new()) else {
        return None;
    };
    Some(Sleeve {
        index: Index {
            lots: Vec::new(),
            pools: cache,
            totals: [(0, 0); 2],
            purchase_pool,
            received: 0,
        },
        shards,
        losses,
    })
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

/// Buy `units` of a sleeve at an integer `quote`, for the cents they are
/// `worth` and the broker's `charge`, its Canadian cost that cost at the
/// integer exchange rate `fx`, as one lot of the purchase holding.
pub fn buy_units<S: Intake + PoolBook>(
    index: &mut Index,
    records: &mut [S],
    units: u64,
    quote: u64,
    charge: u64,
    fx: u64,
    day: u64,
) -> Result<(), &'static str> {
    if units == 0 {
        return Ok(());
    }
    let Some(worth) = postings::worth(units, quote) else {
        return Err("unrepresentable scheduled lot cost");
    };
    let Some(cents) = worth.checked_add(charge) else {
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

/// Whether a lot acquired on `day` is long term at this sale.
pub trait Terms {
    fn long(&self, day: u64) -> bool;
}

/// The terms of a sale on a day counted from 1 January of year 0: a lot
/// acquired on a day is long term by the law's holding period
/// (`taxes::holding::long_term_days`).
#[derive(Clone, Copy)]
pub struct SaleDay(pub u64);

impl Terms for SaleDay {
    fn long(&self, day: u64) -> bool {
        taxes::holding::long_term_days(day, self.0)
    }
}

/// What a sale does after each lot sold: refresh the cached pool entry and
/// totals, and record the lot's gains in the year's rows. It owns the state it
/// changes; `sell_listed` moves it in from the caller and back.
struct Effects<T: Terms> {
    pools: Vec<[(u64, u64); 2]>,
    totals: [(u64, u64); 2],
    fx: u64,
    terms: T,
    gains: Gains,
    rows: Rows,
}

/// Whether a sale's receipt records a loss for some owner: in US dollars,
/// their part of the proceeds below the US cost they gave up; in Canadian
/// dollars, that part at the exchange rate `fx` (the largest amount when it
/// does not fit) below the Canadian cost they gave up. The gains are those
/// the sale's observer records.
pub fn losses_of(sold: &crate::Sale, fx: u64) -> [bool; 2] {
    let mut lost = [false, false];
    let mut k: usize = 0;
    while k < sold.proceeds.len() {
        let part = sold.proceeds[k];
        let i = part.person;
        if gain_of(part.shares, crate::amount_of(i, &sold.costs[US])) < 0 {
            lost[US] = true;
        }
        let converted = match convert(part.shares, fx) {
            Some(cents) => cents,
            None => u64::MAX,
        };
        if gain_of(converted, crate::amount_of(i, &sold.costs[CANADA])) < 0 {
            lost[CANADA] = true;
        }
        k += 1;
    }
    lost
}

impl<T: Terms> Effects<T> {
    /// After a lot was sold, with the books as the sale left them.
    fn observe<S: SaleBook + PoolBook>(
        &mut self,
        records: &[S],
        t: &Ticket<Scheduling>,
        sold: crate::Sale,
    ) {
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

/// After a lot of `pool` was sold with the losses `lost`: the pool joins
/// `losses` when the lot's recorded gains include a loss in either country,
/// while they number fewer than `usize::MAX`.
fn note_loss(lost: [bool; 2], pool: usize, losses: &mut Vec<usize>) {
    if (lost[US] || lost[CANADA]) && losses.len() < usize::MAX {
        losses.push(pool);
    }
}

/// One lot of a listed sale: its place in the sleeve's list (`Index::lots`,
/// ascending in the sale order) and the share units to sell from it.
#[derive(Clone, Copy, Debug)]
pub struct Pick {
    pub place: usize,
    pub units: u64,
    /// The charge on the order of the lot's pool in cents (the broker's
    /// commission and the spread), and that order's units.
    pub charge: u64,
    pub order: u64,
}

/// Sell the listed lots at an integer `quote`, with the Canadian proceeds at
/// the integer exchange rate `fx`, recording each lot's gains. One pass over
/// the sleeve's list: a pick sells its units from the lot at its place, and the
/// picks are read in order, so their places must rise. The lots of one pool
/// are one order, valued once: each lot is paid what the pool's units sold
/// through it are worth less what those sold before it were, less the part of
/// the order's charge it bears (`Order` as `Proceeds`), so a pool's lots are
/// paid the worth of all its units sold, rounded once, less the charge
/// while it is at most that; the cash is those amounts added up. A lot sold out leaves the list and the others keep their order.
/// `None` if the list was not met as given: a place out of order or past the
/// end, a pick of no units or of more than its lot holds, or cash that does
/// not fit. The sales made stay. Each lot sold adds to `flags` whether its
/// recorded gains include a US and a Canadian loss of some owner
/// ([`losses_of`]), in the order sold, and the pool of each such lot joins
/// `losses` (each while it numbers fewer than `usize::MAX`, which no machine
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
    flags: &mut Vec<[bool; 2]>,
) -> Option<u64> {
    let mut effects = Effects {
        pools: core::mem::replace(&mut index.pools, Vec::new()),
        totals: index.totals,
        fx,
        terms,
        gains: *gains,
        rows: core::mem::replace(rows, [[Vec::new(), Vec::new()], [Vec::new(), Vec::new()]]),
    };
    let mut kept = Vec::with_capacity(index.lots.len());
    // The units of each pool sold so far: one order a pool, valued once.
    let mut sold = vec![0u64; effects.pools.len()];
    let mut paid: u64 = 0;
    let mut met = true;
    let mut next: usize = 0;
    let mut i: usize = 0;
    while i < index.lots.len() {
        let ticket = index.lots[i];
        let mut gone = false;
        if next < picks.len() && picks[next].place == i {
            let units = picks[next].units;
            let order = Order {
                quote,
                charge: picks[next].charge,
                units: picks[next].order,
            };
            next += 1;
            let before = sold_of(&sold, ticket.pool);
            match sell_lot(records, ticket.select(), before, units, false, &order) {
                Some(sale) => {
                    let lost = losses_of(&sale.receipt, fx);
                    effects.observe(records, &ticket, sale.receipt);
                    note_loss(lost, ticket.pool, losses);
                    if flags.len() < usize::MAX {
                        flags.push(lost);
                    }
                    match paid.checked_add(order.cents(before, sale.take)) {
                        Some(sum) => paid = sum,
                        None => met = false,
                    }
                    add_sold(&mut sold, ticket.pool, sale.take);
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

/// One sleeve of the taxable account's lots: its lots in the sale order, the
/// shards of the books that hold them, and by pool the last day, as `day`
/// counts it, on which a listed sale realized a loss in either country.
#[derive(Clone, Debug)]
pub struct Sleeve<S> {
    pub index: Index,
    pub shards: Vec<S>,
    pub losses: Vec<Option<u64>>,
}

/// What the household holds beside its cash and sheltered units: the taxable
/// lots and the days its wash-sale screen reads. An order and a death work on
/// it at an exchange rate, on a day: they set `fx`, `day` and `steps`, and an
/// order lends it the year's `gains` and `rows` (`ledger::carry_out`).
#[derive(Clone, Debug)]
pub struct Held<S> {
    /// The stock's sleeve, then the bond's.
    pub pair: [Sleeve<S>; 2],
    /// By account, the last day an order raised its stock and bond units.
    pub bought: Vec<[Option<u64>; 2]>,
    /// Who owns the lots of each of a sleeve's holdings.
    pub titles: [Title; 3],
    /// What the last death stepped up in each holding.
    pub steps: [Option<Step>; 3],
    /// The exchange rate the lots were last valued at.
    pub fx: u64,
    /// The day of the last order.
    pub day: u64,
    /// The year's gains and sales, while an order realizes into them.
    pub gains: Gains,
    pub rows: Rows,
}

/// Each of the `pools` a sale realized a loss on has `day` as its last.
fn date_losses(losses: &mut Vec<Option<u64>>, pools: &Vec<usize>, day: u64) {
    let mut i: usize = 0;
    while i < pools.len() {
        let pool = pools[i];
        if pool < losses.len() {
            losses[pool] = Some(day);
        }
        i += 1;
    }
}

impl<S: SaleBook<Receipt = crate::Sale> + PoolBook + Intake> Lots for Held<S> {
    fn sell_listed(&mut self, sleeve: usize, picks: &[Pick], quote: u64) -> Option<u64> {
        let mut lost = Vec::new();
        let mut flags = Vec::new();
        let held = &mut self.pair[sleeve];
        let paid = sell_listed(
            &mut held.index,
            &mut held.shards,
            picks,
            quote,
            self.fx,
            SaleDay(self.day),
            &mut self.gains,
            &mut self.rows,
            &mut lost,
            &mut flags,
        );
        date_losses(&mut held.losses, &lost, self.day);
        paid
    }

    fn buy_units(
        &mut self,
        sleeve: usize,
        units: u64,
        quote: u64,
        charge: u64,
    ) -> Result<(), &'static str> {
        let held = &mut self.pair[sleeve];
        buy_units(
            &mut held.index,
            &mut held.shards,
            units,
            quote,
            charge,
            self.fx,
            self.day,
        )
    }
}

impl<S: Inherit + PoolBook> Bequest for Held<S> {
    fn pass(&mut self, sleeve: usize, died: usize, deemed: bool, quote: u64) -> i64 {
        let held = &mut self.pair[sleeve];
        pass(
            &mut held.index,
            &mut held.shards,
            died,
            self.steps,
            deemed,
            quote,
            self.fx,
        )
    }
}
