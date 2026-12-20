//! TEMPORARY, test only: today's `holdings.rs` frozen as the oracle of the
//! differential test in `holdings.rs`. Deleted once the Lean contract is proved.
//! Scheduling policy over the shared books. Each sleeve has one synthetic
//! share per real opening dollar. Market quotes can be much smaller than a
//! cent, so round the trade's total proceeds, never its price per synthetic
//! share. The cash budget lives in Ledger. Purchases enter as receipts and
//! sale proceeds are swept out immediately.
use super::{Date, PURCHASE_HOLDING, Shares};
use crate::{
    portfolio_state::proved::{CANADA, SHARE_UNITS, US, day, to_cents, to_units},
    realization::{Inheritance, date_of, is_long_term},
};
use books::lots::{
    GROUP, Observe, PoolBook, SaleBook, Ticket, liquidate, refresh_pool_entry, shard,
};
use books::postings::{
    LotKey, convert, cost_of_a_share, sells_before, units_for, units_to_raise, worth,
};
use books::year::{Gains, Rows, clamp, deemed, deemed_gain, gain_of, record};
use books::{Books, Key, Part};
use std::sync::{Arc, OnceLock};

/// What `Holdings::sell` does after each lot sold: refresh the cached pool
/// entry and totals, and record the lot's gains in the year's rows.
struct SaleEffects<'a> {
    marks: &'a mut OnceLock<Arc<[Vec<Mark>; 2]>>,
    pools: &'a mut Vec<[(u64, u64); 2]>,
    totals: &'a mut [(u64, u64); 2],
    date: Date,
    fx: u64,
    gains: &'a mut Gains,
    rows: &'a mut Rows,
}

impl Observe<Shard, Ticket<Scheduling>, books::Sale> for SaleEffects<'_> {
    fn observe(&mut self, records: &[Shard], t: &Ticket<Scheduling>, sold: books::Sale) {
        let pool = t.pool;
        self.marks.take();
        Holdings::refresh_totals(records, &mut self.pools[pool], self.totals, pool);
        let term = usize::from(is_long_term(date_of(t.metadata.day), self.date));
        for part in sold.proceeds {
            let i = part.person;
            let us = gain_of(part.shares, books::amount_of(i, &sold.costs[US]));
            let ca = gain_of(
                convert(part.shares, self.fx).unwrap_or(u64::MAX),
                books::amount_of(i, &sold.costs[CANADA]),
            );
            record(self.gains, self.rows, i, term, us, ca);
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Scheduling {
    /// The day the lot was acquired, as `day` counts it (the date a step-up
    /// may move); `date_of` gives the date back.
    pub(super) day: u64,
    /// A sale takes the lot with the highest US cost of a share first: the
    /// price it was bought at, or stepped up to at a death, or for a lot held
    /// at the start its cost divided by its units, rounded to 1e-8 of a cent
    /// (`cost`, in the units of a quote). At an equal cost it takes the lot
    /// acquired later (the `day` the ticket carries, which a step-up may
    /// move), then the one `entered` later. No floating point; no Lean
    /// statement of the rule exists yet. The cost is set on receipt or at a
    /// step-up and a partial sale leaves it. The list is kept ascending by
    /// this order and sold from its end.
    pub(super) cost: u64,
    /// Distinct for every lot of these holdings, never changed, so the order
    /// is total and does not depend on the stability of a sort.
    pub(super) entered: u64,
}

impl Scheduling {
    fn key(&self) -> LotKey {
        LotKey {
            cost: self.cost,
            day: self.day,
            entered: self.entered,
        }
    }
}

/// The list order: the lot sold first is the greater.
fn list_order(a: &Ticket<Scheduling>, b: &Ticket<Scheduling>) -> std::cmp::Ordering {
    let (a, b) = (a.metadata.key(), b.metadata.key());
    if sells_before(a, b) {
        std::cmp::Ordering::Greater
    } else if sells_before(b, a) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Equal
    }
}

/// Keep the valid prefix of tickets even if receipt processing unwinds.
struct ActiveLots<'a> {
    tickets: &'a mut Vec<Ticket<Scheduling>>,
    active: usize,
}

impl Drop for ActiveLots<'_> {
    fn drop(&mut self) {
        self.tickets.truncate(self.active);
    }
}

/// A view of gains in dollars: a planning mark, never a posting.
pub(super) type Marks = [[f64; 3]; 2];

/// Price-independent inputs for a deferred-tax quote. A mark is discarded
/// on any change to the books, never adjusted or used to execute a sale.
#[derive(Debug)]
struct Mark {
    units: f64,
    us: f64,
    ca: f64,
}

/// One property's books, shared copy-on-write between forks. A local type, so
/// the shell can implement the lot index's traits for it.
#[derive(Clone, Debug)]
pub(super) struct Shard(pub(super) Arc<Books>);

impl SaleBook for Shard {
    type Receipt = books::Sale;

    fn held(&self, account: usize, slot: usize) -> u64 {
        self.0.shares(account, slot)
    }

    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> Self::Receipt {
        Arc::make_mut(&mut self.0)
            .sell_and_sweep(account, slot, take, proceeds)
            .expect("held lot")
    }
}

impl PoolBook for Shard {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64) {
        self.0.entry(CANADA, owner, Key::Pool(pool))
    }
}

#[derive(Clone, Debug)]
pub(super) struct Holdings {
    /// All owners and lots of an identical property stay together. No
    /// cost operation crosses properties. A simulation fork shares each
    /// untouched property until its first trade.
    pub(super) records: Vec<Shard>,
    /// Ascending in the sale order (`Scheduling`): the lot sold first is last.
    pub(super) lots: Vec<Ticket<Scheduling>>,
    /// Read index, refreshed only from Books::entry. The proved book
    /// keeps pools as a sparse list. Look up a changed pool once instead
    /// of scanning the list for every lot at every monthly valuation.
    pub(super) pools: Vec<[(u64, u64); 2]>,
    pub(super) totals: [(u64, u64); 2],
    pub(super) purchase_pool: usize,
    marks: OnceLock<Arc<[Vec<Mark>; 2]>>,
    /// The number of lots ever received, the next lot's `entered`.
    pub(super) received: u64,
}

fn units(q: u64) -> f64 {
    q as f64 / SHARE_UNITS
}

fn dollars(cents: u64) -> f64 {
    cents as f64 / 100.
}

/// A holding's shares as the share units of each owner.
pub(super) fn share_units([first, _]: Shares) -> [u64; 2] {
    let n = to_units(first);
    [n, SHARE_UNITS as u64 - n]
}

fn weights(shares: Shares) -> Vec<Part> {
    share_units(shares)
        .into_iter()
        .enumerate()
        .filter(|&(_, shares)| shares != 0)
        .map(|(person, shares)| Part { person, shares })
        .collect()
}

impl Holdings {
    pub(super) fn new(pools: usize, purchase_pool: usize, shares: &[Shares; 3]) -> Self {
        let mut records = Books::new(2);
        // Distinct titles for each sole owner and the purchase instruction.
        // Canada pools across these accounts by owner and identical property.
        for &title in shares {
            records.open_account(vec![false, true], weights(title));
        }
        let empty = Arc::new(records);
        Self {
            records: vec![Shard(empty); pools.div_ceil(GROUP)],
            lots: vec![],
            pools: vec![[(0, 0); 2]; pools],
            totals: [(0, 0); 2],
            purchase_pool,
            marks: OnceLock::new(),
            received: 0,
        }
    }

    pub(super) fn acquire(
        &mut self,
        holding: usize,
        pool: usize,
        date: Date,
        quantity: f64,
        costs: [f64; 2],
    ) -> Result<(), &'static str> {
        let q = to_units(quantity);
        if q == 0 || !quantity.is_finite() || q == u64::MAX {
            return Err("unrepresentable scheduled lot quantity");
        }
        if costs.iter().any(|c| !c.is_finite() || *c < 0.) {
            return Err("unrepresentable scheduled lot cost");
        }
        let basis = costs.map(to_cents);
        let Some(cost) = cost_of_a_share(basis[US], q) else {
            return Err("unrepresentable scheduled lot cost");
        };
        self.receive(holding, pool, date, q, basis, cost)
    }

    fn receive(
        &mut self,
        holding: usize,
        pool: usize,
        date: Date,
        q: u64,
        basis: [u64; 2],
        cost: u64,
    ) -> Result<(), &'static str> {
        if q == 0 || q == u64::MAX {
            return Err("unrepresentable scheduled lot quantity");
        }
        if basis.contains(&u64::MAX) {
            return Err("unrepresentable scheduled lot cost");
        }
        // Combined totals fit even after passing everything to one owner.
        for (k, extra) in [q, basis[CANADA]].into_iter().enumerate() {
            let existing = self.totals.map(|(units, cost)| [units, cost][k]);
            if existing[0]
                .checked_add(existing[1])
                .and_then(|v| v.checked_add(extra))
                .is_none()
            {
                return Err("scheduled holdings exceed the book range");
            }
        }
        let r = Arc::make_mut(&mut self.records[shard(pool)].0);
        let slot = r.slots(holding);
        let day = day(date);
        assert!(r.acquire(holding, pool, day, q, 0, &basis.to_vec()));
        self.refresh(pool);
        let ticket = Ticket {
            holding,
            slot,
            pool,
            metadata: Scheduling {
                day,
                cost,
                entered: self.received,
            },
        };
        self.received += 1;
        // Those sold after the new lot come first; it is the latest entered,
        // so it is sold before any lot it ties with on cost and date.
        let key = ticket.metadata.key();
        let at = self
            .lots
            .partition_point(|other| sells_before(key, other.metadata.key()));
        self.lots.insert(at, ticket);
        Ok(())
    }

    /// Buy `cents` of a sleeve at an integer `quote`, its Canadian cost at the
    /// integer exchange rate `fx`, as one lot of the purchase holding.
    pub(super) fn buy(
        &mut self,
        cents: u64,
        quote: u64,
        fx: u64,
        date: Date,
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
        self.receive(
            PURCHASE_HOLDING,
            self.purchase_pool,
            date,
            q,
            [cents, canadian],
            quote,
        )
    }

    fn refresh(&mut self, pool: usize) {
        self.marks.take();
        Self::refresh_totals(&self.records, &mut self.pools[pool], &mut self.totals, pool);
    }

    fn refresh_totals(
        records: &[Shard],
        entries: &mut [(u64, u64); 2],
        totals: &mut [(u64, u64); 2],
        pool: usize,
    ) {
        for (owner, (total, entry)) in totals.iter_mut().zip(entries).enumerate() {
            refresh_pool_entry(records, total, entry, pool, owner);
        }
    }

    /// The share units each owner holds.
    pub(super) fn owned(&self) -> [u64; 2] {
        [self.totals[0].0, self.totals[1].0]
    }

    /// The cents a sale of every lot at an integer `quote` pays. A sale is one
    /// trade: its cash is `worth` of the units it sells, rounded once whatever
    /// lots it takes, so this is `worth` of all the units held, from the totals.
    /// (The proceeds each lot reports for tax are priced lot by lot, see `sell`.)
    pub(super) fn worth(&self, quote: u64) -> u64 {
        worth(self.total_units(), quote).unwrap_or(u64::MAX)
    }

    /// Whole share units held by both owners.
    pub(super) fn total_units(&self) -> u64 {
        self.totals[0].0 + self.totals[1].0
    }

    /// Sell about `cents` at an integer `quote`, or everything when `full`,
    /// highest US cost first, with the Canadian proceeds at the integer
    /// exchange rate `fx`. Gives the cash of the trade: `worth` of the units
    /// actually sold, rounded once for the whole sale. The gains and sale rows
    /// price each lot taken on its own, so a sale's rows can sum to a few cents
    /// more or less than its cash, as a broker's per-lot rows do against the
    /// trade's proceeds.
    pub(super) fn sell(
        &mut self,
        cents: u64,
        quote: u64,
        fx: u64,
        date: Date,
        full: bool,
        realized: (&mut Gains, &mut Rows),
    ) -> u64 {
        let (gains, rows) = realized;
        let asked = units_to_raise(cents, quote).unwrap_or(u64::MAX);
        let held = self.total_units();
        let active = self.lots.len();
        let mut lots = ActiveLots {
            tickets: &mut self.lots,
            active,
        };
        let left = liquidate(
            &mut self.records,
            lots.tickets,
            &mut lots.active,
            asked,
            full,
            &quote,
            &mut SaleEffects {
                marks: &mut self.marks,
                pools: &mut self.pools,
                totals: &mut self.totals,
                date,
                fx,
                gains,
                rows,
            },
        );
        let sold = if full { held } else { asked - left };
        worth(sold, quote).unwrap_or(u64::MAX)
    }

    /// Pass the decedent's lots to the heir, stepping up the US basis of those
    /// `inheritances` name, and, when `deemed`, sell the decedent's Canadian
    /// pools to the heir at the sleeve's integer `quote`, the exchange rate
    /// `fx`. Gives the
    /// Canadian gain of the deemed sale, in nominal Canadian cents.
    pub(super) fn pass(
        &mut self,
        died: usize,
        inheritances: &[Option<Inheritance>; 3],
        deemed_sale: bool,
        quote: u64,
        fx: u64,
    ) -> i64 {
        let heir = 1 - died;
        let successors = vec![Part {
            person: heir,
            shares: 1,
        }];
        let mut gain = 0i64;
        if deemed_sale {
            // One valuation per pool, before the spouse takes the shares.
            for pool in 0..self.pools.len() {
                let (q, _) = self.pools[pool][died];
                if q > 0 {
                    let value = deemed(q, quote, fx).unwrap_or(u64::MAX);
                    let cost = Arc::make_mut(&mut self.records[shard(pool)].0)
                        .rebase(CANADA, died, Key::Pool(pool), q, value)
                        .expect("held pool");
                    gain = clamp(gain as i128 + deemed_gain(value, cost) as i128);
                }
            }
        }
        let carry = vec![0, 0];
        for t in &mut self.lots {
            if self.pools[t.pool][died].0 == 0 && inheritances[t.holding].is_none() {
                continue;
            }
            let r = Arc::make_mut(&mut self.records[shard(t.pool)].0);
            r.pass(t.holding, t.slot, died, &successors, &carry, &carry);
            // The US fraction counted for spouses can differ from either
            // owner's contributions. Apply it to the combined lot basis.
            if let Some(step) = &inheritances[t.holding] {
                let key = Key::Lot(t.holding, t.slot);
                let (q, cost) = r.entry(US, heir, key);
                let value = worth(q, quote).unwrap_or(u64::MAX);
                let basis = step.basis(cost, value).unwrap_or(u64::MAX);
                // The new key: the cost of a share moves toward the quote by
                // the share, as the basis moves toward the value.
                t.metadata.cost = step.basis(t.metadata.cost, quote).unwrap_or(u64::MAX);
                step.start(&mut t.metadata.day);
                r.rebase(US, heir, key, q, basis).expect("inherited lot");
            }
        }
        Arc::make_mut(&mut self.records[shard(self.purchase_pool)].0)
            .retitle(PURCHASE_HOLDING, successors);
        // `entered` is distinct, so the order is total and the result is the
        // same however the sort treats equal elements.
        self.lots.sort_by(list_order);
        for pool in 0..self.pools.len() {
            self.refresh(pool);
        }
        gain
    }

    /// A mark for planning, with each owner's pooled cost spread over
    /// that owner's shares. This quote neither sells nor changes a lot.
    pub(super) fn mark(
        &self,
        price: f64,
        fx: f64,
        gains: &mut Marks,
        mut sale: impl FnMut(usize, f64, f64),
    ) {
        let marks = self.marks.get_or_init(|| {
            let mut rows: [Vec<Mark>; 2] = Default::default();
            for t in &self.lots {
                for (i, row) in rows.iter_mut().enumerate() {
                    let (held, cost) = self.pools[t.pool][i];
                    if held == 0 {
                        continue;
                    }
                    let (q, basis) =
                        self.records[shard(t.pool)]
                            .0
                            .entry(US, i, Key::Lot(t.holding, t.slot));
                    if q > 0 {
                        row.push(Mark {
                            units: units(q),
                            us: dollars(basis),
                            ca: dollars(cost) * (q as f64 / held as f64),
                        });
                    }
                }
            }
            Arc::new(rows)
        });
        for (i, rows) in marks.iter().enumerate() {
            for m in rows {
                let value = m.units * price;
                let us = value - m.us;
                gains[i][1] += us;
                sale(i, us, value / fx - m.ca);
            }
        }
        self.mark_canada(price, fx, gains);
    }

    pub(super) fn mark_canada(&self, price: f64, fx: f64, gains: &mut Marks) {
        for (i, owner) in gains.iter_mut().enumerate() {
            let (held, cost) = self.totals[i];
            owner[2] += units(held) * price / fx - dollars(cost);
        }
    }
}
