//! Integer lot selection and pool indexing for scheduled holdings.

use crate::postings::worth;

pub const GROUP: usize = 8;

/// The Canadian books' index.
pub const CANADA: usize = 1;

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

pub struct Sale<R> {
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
) -> Option<Sale<B::Receipt>> {
    let book = &mut records[shard(selected.pool)];
    let held = book.held(selected.account, selected.slot);
    let take = if full || left >= held { held } else { left };
    if take == 0 {
        return None;
    }
    let proceeds = quote.cents(take);
    let receipt = book.sell(selected.account, selected.slot, take, proceeds);
    Some(Sale {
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
        worth(take, *self).unwrap_or(u64::MAX)
    }
}
