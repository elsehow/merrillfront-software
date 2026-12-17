//! Integer lot selection and pool indexing for scheduled holdings.

pub(crate) const GROUP: usize = 8;

pub(crate) fn shard(pool: usize) -> usize {
    pool / GROUP
}

pub(crate) trait SaleBook {
    type Receipt;

    fn held(&self, account: usize, slot: usize) -> u64;
    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> Self::Receipt;
}

pub(crate) trait Proceeds {
    fn cents(&self, take: u64) -> u64;
}

pub(crate) trait PoolBook {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64);
}

pub(crate) struct Selection {
    pub(crate) pool: usize,
    pub(crate) account: usize,
    pub(crate) slot: usize,
}

pub(crate) trait SaleTicket {
    fn select(&self) -> Selection;
}

/// A stored lot address with the scheduling metadata its observer needs.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Ticket<M> {
    pub(crate) holding: usize,
    pub(crate) slot: usize,
    pub(crate) pool: usize,
    pub(crate) metadata: M,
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

pub(crate) struct Sale<R> {
    pub(crate) left: u64,
    pub(crate) exhausted: bool,
    pub(crate) receipt: R,
}

/// Sell the selected lot from its pool's shard, or stop when no shares can be taken.
pub(crate) fn sell_lot<B: SaleBook>(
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

/// Consume the highest-priority end of a ticket list. The caller retains the
/// active prefix. A partial sale ends the request without removing its ticket.
pub(crate) fn liquidate<B: SaleBook, T: SaleTicket>(
    records: &mut [B],
    tickets: &[T],
    active: &mut usize,
    mut left: u64,
    full: bool,
    quote: &impl Proceeds,
    observe: &mut impl FnMut(&[B], &T, B::Receipt),
) -> u64 {
    while *active > 0 {
        let last = *active - 1;
        let ticket = &tickets[last];
        let Some(sale) = sell_lot(records, ticket.select(), left, full, quote) else {
            break;
        };
        observe(records, ticket, sale.receipt);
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

pub(crate) fn refresh_pool_entry<B: PoolBook>(
    records: &[B],
    total: &mut (u64, u64),
    cached: &mut (u64, u64),
    pool: usize,
    owner: usize,
) {
    let current = records[shard(pool)].pool_entry(pool, owner);
    refresh_entry(total, cached, current);
}
