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
    cost: u64,
    /// Distinct for every lot of these holdings, never changed, so the order
    /// is total and does not depend on the stability of a sort.
    entered: u64,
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
struct Shard(Arc<Books>);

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
    records: Vec<Shard>,
    /// Ascending in the sale order (`Scheduling`): the lot sold first is last.
    pub(super) lots: Vec<Ticket<Scheduling>>,
    /// Read index, refreshed only from Books::entry. The proved book
    /// keeps pools as a sparse list. Look up a changed pool once instead
    /// of scanning the list for every lot at every monthly valuation.
    pools: Vec<[(u64, u64); 2]>,
    totals: [(u64, u64); 2],
    purchase_pool: usize,
    marks: OnceLock<Arc<[Vec<Mark>; 2]>>,
    /// The number of lots ever received, the next lot's `entered`.
    received: u64,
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

#[cfg(test)]
fn us_basis(records: &Books, t: Ticket<Scheduling>) -> u64 {
    let k = Key::Lot(t.holding, t.slot);
    records.entry(US, 0, k).1 + records.entry(US, 1, k).1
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

    /// Buy `amount` real dollars at a dollar `price` and a real `fx`.
    #[cfg(test)]
    pub(super) fn buy_real(
        &mut self,
        amount: f64,
        price: f64,
        fx: f64,
        date: Date,
    ) -> Result<(), &'static str> {
        use super::{quote_of, rate_of};
        self.buy(to_cents(amount), quote_of(price), rate_of(fx), date)
    }

    /// Sell about `amount` real dollars at a dollar `price` and a real `fx`.
    #[cfg(test)]
    pub(super) fn sell_real(
        &mut self,
        amount: f64,
        price: f64,
        fx: f64,
        date: Date,
        full: bool,
        realized: (&mut Gains, &mut Rows),
    ) -> u64 {
        use super::{quote_of, rate_of};
        self.sell(
            to_cents(amount),
            quote_of(price),
            rate_of(fx),
            date,
            full,
            realized,
        )
    }

    /// The share units each owner holds.
    pub(super) fn owned(&self) -> [u64; 2] {
        [self.totals[0].0, self.totals[1].0]
    }

    #[cfg(test)]
    pub(super) fn owned_units(&self, owner: usize) -> f64 {
        units(self.totals[owner].0)
    }

    #[cfg(test)]
    pub(super) fn units(&self) -> f64 {
        self.owned_units(0) + self.owned_units(1)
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

    #[cfg(test)]
    pub(super) fn canadian_cost(&self, owner: usize) -> f64 {
        dollars(self.totals[owner].1)
    }

    #[cfg(test)]
    pub(super) fn lot(&self, i: usize) -> (f64, f64) {
        let t = self.lots[i];
        (
            units(self.records[shard(t.pool)].0.shares(t.holding, t.slot)),
            dollars(us_basis(&self.records[shard(t.pool)].0, t)),
        )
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::account_ledger::{DEFAULT_SHARES, RATE, quote_of, rate_of};
    use test_support::ymd;

    fn check_marks(h: &Holdings) {
        let mut totals = [(0u64, 0u64); 2];
        for (pool, cached) in h.pools.iter().enumerate() {
            for i in 0..2 {
                let read = h.records[shard(pool)].0.entry(CANADA, i, Key::Pool(pool));
                assert_eq!(cached[i], read);
                totals[i].0 += read.0;
                totals[i].1 += read.1;
            }
        }
        assert_eq!(h.totals, totals);
        let mut gains = Marks::default();
        let mut marks = <[Vec<[f64; 2]>; 2]>::default();
        h.mark(1.75, 0.8, &mut gains, |i, us, ca| marks[i].push([us, ca]));
        let mut expected = <[Vec<[f64; 2]>; 2]>::default();
        for t in &h.lots {
            let r = &h.records[shard(t.pool)].0;
            for (i, rows) in expected.iter_mut().enumerate() {
                let (q, basis) = r.entry(US, i, Key::Lot(t.holding, t.slot));
                if q == 0 {
                    continue;
                }
                let (held, cost) = r.entry(CANADA, i, Key::Pool(t.pool));
                let value = units(q) * 1.75;
                rows.push([
                    value - dollars(basis),
                    value / 0.8 - dollars(cost) * (q as f64 / held as f64),
                ]);
            }
        }
        assert_eq!(marks, expected);
    }

    #[test]
    fn marks_always_read_the_current_book_on_both_branches() {
        let d = ymd(2026, 1, 1);
        let mut opening = Holdings::new(21, 8, &[[1., 0.], [0., 1.], [0.2, 0.8]]);
        for i in 0..84 {
            opening
                .acquire(i % 3, i % 21, d, 13. + i as f64, [i as f64, 10.])
                .unwrap();
        }
        check_marks(&opening);
        let mut fork = opening.clone();
        let mut gains = Gains::default();
        let mut sales = Rows::default();
        for amount in [0.01, 209., 399.] {
            fork.sell_real(amount, 1., 0.71, d, false, (&mut gains, &mut sales));
            check_marks(&fork);
            fork.buy_real(amount, 1.02, 0.73, d).unwrap();
            check_marks(&fork);
        }
        fork.pass(
            0,
            &[
                Some(Inheritance::new(RATE as u64, d)),
                None,
                Some(Inheritance::new(RATE as u64 / 2, d)),
            ],
            true,
            quote_of(1.75),
            rate_of(0.82),
        );
        check_marks(&fork);
        fork.buy_real(77., 1., 0.7, d).unwrap();
        assert_eq!(fork.owned_units(0), 0.);
        check_marks(&fork);
        fork.sell_real(fork.units(), 1., 0.7, d, true, (&mut gains, &mut sales));
        check_marks(&fork);
        assert_eq!(fork.totals, [(0, 0); 2]);
        check_marks(&opening);
        assert_eq!(opening.lots.len(), 84);
    }

    fn us_basis_of_lots(h: &Holdings) -> i64 {
        h.lots
            .iter()
            .map(|t| us_basis(&h.records[shard(t.pool)].0, *t) as i64)
            .sum()
    }

    /// A sale is one trade: its cash is `worth` of the units it sold, whatever
    /// lots it took, and the rows priced lot by lot differ from it by at most
    /// half a cent for each lot piece.
    #[test]
    fn a_sale_across_lots_pays_the_worth_of_the_units_sold() {
        let d = ymd(2026, 1, 1);
        let (mut spread, mut several) = (0, 0);
        for k in 0..60u64 {
            let q = quote_of(0.3 + 0.0173 * k as f64);
            let mut h = Holdings::new(3, 0, &DEFAULT_SHARES);
            for i in 0..9 {
                // Odd quantities, so that each lot rounds on its own.
                h.acquire(
                    0,
                    i % 3,
                    d,
                    3.337 + 1.913 * i as f64,
                    [20. + 7. * i as f64, 5.],
                )
                .unwrap();
            }
            let (units, basis) = (h.total_units(), us_basis_of_lots(&h));
            let mut rows = Rows::default();
            let mut gains = Gains::default();
            let asked = 40 + 53 * k;
            let paid = h.sell(asked, q, rate_of(0.8), d, false, (&mut gains, &mut rows));
            let sold = units - h.total_units();
            assert!(sold > 0);
            assert_eq!(paid, worth(sold, q).unwrap());
            assert!(paid >= asked);
            // The rows are gains; add back the basis they consumed.
            let pieces = rows[0].len() as i64;
            several += usize::from(pieces > 1);
            let tax_rows: i64 =
                rows[0].iter().map(|r| r[0]).sum::<i64>() + (basis - us_basis_of_lots(&h));
            assert!(
                2 * (tax_rows - paid as i64).abs() <= pieces,
                "{tax_rows} {paid} {pieces}"
            );
            spread += i64::from(tax_rows != paid as i64);
        }
        // The two are different numbers in some sales: the rule is the cash's.
        assert!(spread > 0 && several > 30, "{spread} {several}");
    }

    /// The valuation of the lots is `worth` of all the units held, rounded
    /// once; it does not price the lots one by one, which gives other cents.
    #[test]
    fn the_worth_of_the_lots_is_that_of_their_total_units() {
        let d = ymd(2026, 1, 1);
        let quantities = [3.337, 5.25, 7.113, 0.419, 11.007];
        let mut h = Holdings::new(3, 0, &DEFAULT_SHARES);
        for (i, quantity) in quantities.iter().enumerate() {
            h.acquire(0, i % 3, d, *quantity, [10., 5.]).unwrap();
        }
        let units: Vec<u64> = quantities.iter().map(|q| to_units(*q)).collect();
        assert_eq!(h.total_units(), units.iter().sum::<u64>());
        let mut apart = 0;
        for k in 0..50u64 {
            let q = quote_of(0.31 + 0.0137 * k as f64);
            assert_eq!(h.worth(q), worth(units.iter().sum(), q).unwrap());
            let by_lot: u64 = units.iter().map(|u| worth(*u, q).unwrap()).sum();
            apart += usize::from(by_lot != h.worth(q));
        }
        // Pricing lot by lot is a different sum, so the equality above bites.
        assert!(apart > 0, "{apart}");
    }

    #[test]
    fn selling_everything_pays_exactly_the_worth_reported_just_before() {
        let d = ymd(2026, 1, 1);
        for k in 0..40u64 {
            let q = quote_of(0.21 + 0.031 * k as f64);
            let mut h = Holdings::new(3, 0, &DEFAULT_SHARES);
            for i in 0..11 {
                h.acquire(0, i % 3, d, 2.719 + 1.618 * i as f64, [9. + i as f64, 5.])
                    .unwrap();
            }
            let before = h.worth(q);
            assert_eq!(before, worth(h.total_units(), q).unwrap());
            let (mut gains, mut rows) = (Gains::default(), Rows::default());
            let paid = h.sell(0, q, rate_of(0.8), d, true, (&mut gains, &mut rows));
            assert_eq!(paid, before);
            assert!(h.lots.is_empty());
            assert_eq!(h.worth(q), 0);
        }
    }

    #[test]
    fn partial_sale_sweeps_only_the_proceeds_credited_to_its_book() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(9, 8, &DEFAULT_SHARES);
        h.acquire(0, 0, d, 4., [4., 4.]).unwrap();
        h.acquire(0, 8, d, 4., [8., 8.]).unwrap();
        Arc::make_mut(&mut h.records[1].0).deposit(0, 3);
        let mut realized = (Gains::default(), Rows::default());
        h.sell_real(4.5, 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert_eq!(h.records[0].0.cash(0), 0);
        assert_eq!(h.records[1].0.cash(0), 3);
        assert_eq!(realized.1[0], [[-150, -150]]);
        assert_eq!(h.lot(0), (4., 4.));
        assert_eq!(h.lot(1), (1., 2.));
        check_marks(&h);
    }

    #[test]
    fn sale_carries_the_remaining_request_to_the_next_shard() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(9, 8, &DEFAULT_SHARES);
        h.acquire(0, 0, d, 4., [4., 4.]).unwrap();
        h.acquire(0, 8, d, 4., [8., 8.]).unwrap();
        let opening = h.clone();
        let mut realized = (Gains::default(), Rows::default());
        h.sell_real(0., 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert!(
            h.records
                .iter()
                .zip(&opening.records)
                .all(|(a, b)| Arc::ptr_eq(&a.0, &b.0))
        );
        assert!(realized.1[0].is_empty());

        h.sell_real(9., 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert_eq!(h.lots.len(), 1);
        assert_eq!(h.lot(0), (2., 2.));
        assert_eq!(realized.1[0], [[-200, -200], [100, 100]]);
        assert!(h.records.iter().all(|book| book.0.cash(0) == 0));
        check_marks(&h);

        h.sell_real(0., 1.5, 1., d, true, (&mut realized.0, &mut realized.1));
        assert!(h.lots.is_empty());
        assert_eq!(h.units(), 0.);
        check_marks(&h);
        assert_eq!(opening.units(), 8.);
        check_marks(&opening);
    }

    #[test]
    fn refuse_unrepresentable_amounts_before_mutation() {
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        let d = ymd(2026, 1, 1);
        for (q, cost) in [(1e-12, 1.), (f64::INFINITY, 1.), (1., f64::NAN), (1., 1e19)] {
            assert!(h.acquire(0, 0, d, q, [cost, cost]).is_err());
        }
        assert!(h.lots.is_empty());
        h.acquire(0, 0, d, 1e11, [1., 1.]).unwrap();
        assert!(h.acquire(1, 0, d, 1e11, [1., 1.]).is_err());
        assert_eq!(h.lot(0), (1e11, 1.));
        check_marks(&h);
    }

    #[test]
    fn buying_twice_at_one_quote_preserves_the_tie() {
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        h.buy_real(1003., 0.9, 1., ymd(2026, 1, 1)).unwrap();
        h.buy_real(1005., 0.9, 1., ymd(2028, 1, 1)).unwrap();
        assert_eq!(h.lots.last().unwrap().metadata.day, day(ymd(2028, 1, 1)));
        assert_eq!(h.lots[0].metadata.cost, h.lots[1].metadata.cost);
    }

    /// The lots in the order a sale takes them: (cost, day, entered).
    fn sale_order(h: &Holdings) -> Vec<(u64, u64, u64)> {
        h.lots
            .iter()
            .rev()
            .map(|t| (t.metadata.cost, t.metadata.day, t.metadata.entered))
            .collect()
    }

    fn entries(h: &Holdings) -> Vec<u64> {
        sale_order(h).iter().map(|l| l.2).collect()
    }

    /// Receive an opening lot of `cents` US cost and `units`, as `acquire` does.
    fn receive(h: &mut Holdings, holding: usize, date: Date, units: u64, cents: u64) {
        let cost = cost_of_a_share(cents, units).unwrap();
        h.receive(holding, 0, date, units, [cents, cents], cost)
            .unwrap();
    }

    #[test]
    fn lots_bought_at_one_quote_tie_whatever_their_cents_and_units() {
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        let dates = [
            ymd(2026, 3, 1),
            ymd(2026, 1, 1),
            ymd(2026, 3, 1),
            ymd(2026, 2, 1),
        ];
        // Amounts whose units round differently at 0.9, down to one cent.
        for (amount, date) in [10.03, 10.05, 0.01, 7.77].into_iter().zip(dates) {
            h.buy_real(amount, 0.9, 1., date).unwrap();
        }
        let order = sale_order(&h);
        assert!(order.iter().all(|l| l.0 == quote_of(0.9)));
        // The later acquired first; the same day, the later entered.
        assert_eq!(entries(&h), [2, 0, 3, 1]);
    }

    #[test]
    fn opening_lots_order_by_the_rounded_cost_of_a_share() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        receive(&mut h, 0, d, 7, 3); // entered 0
        receive(&mut h, 0, d, 14, 6); // 1: the same cost written differently
        receive(&mut h, 0, d, 5, 0); // 2: no cost, the cheapest
        receive(&mut h, 0, d, 7, 4); // 3: dearer
        receive(&mut h, 0, ymd(2025, 1, 1), 7, 3); // 4: the same, acquired earlier
        assert_eq!(sale_order(&h)[1].0, sale_order(&h)[2].0);
        assert_eq!(entries(&h), [3, 1, 0, 4, 2]);
        assert_eq!(h.lots[0].metadata.cost, 0);
        // A lot of no units cannot be received, nor one whose cost is out of range.
        assert!(h.acquire(0, 0, d, 0., [1., 1.]).is_err());
        assert_eq!(
            h.acquire(0, 0, d, 1e-8, [1e9, 1.]),
            Err("unrepresentable scheduled lot cost")
        );
        assert_eq!(h.lots.len(), 5);
    }

    #[test]
    fn a_partial_sale_leaves_the_rest_in_its_place() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        for (cents, units) in [(5, 1_000_000), (9, 1_000_000), (7, 1_000_000)] {
            receive(&mut h, 0, d, units, cents);
        }
        let before = sale_order(&h);
        assert_eq!(entries(&h), [1, 2, 0]);
        let (mut gains, mut rows) = (Gains::default(), Rows::default());
        // A tiny quote sells part of the dearest lot for less than a cent.
        let paid = h.sell(
            1,
            5_000_000_000_000,
            rate_of(1.),
            d,
            false,
            (&mut gains, &mut rows),
        );
        assert!(paid <= 1);
        assert_eq!(h.lots.len(), 3);
        assert_eq!(sale_order(&h), before);
        assert!(h.lot(2).0 < 0.01);
    }

    #[test]
    fn after_a_whole_step_up_every_stepped_lot_ties_at_the_quote() {
        let (early, mid, far) = (ymd(2026, 1, 1), ymd(2026, 6, 1), ymd(2040, 1, 1));
        let quote = 10_000_000_000; // a dollar a share
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        receive(&mut h, 0, mid, 10_000_000, 50); // 0: stepped, a dearer lot
        receive(&mut h, 1, mid, 1_000_000, 2); // 1: not stepped
        receive(&mut h, 0, early, 5_000_000, 1); // 2: stepped, half a cent a unit
        receive(&mut h, 0, mid, 3, 1); // 3: stepped, a few units for a cent
        receive(&mut h, 1, early, 4_000_000, 4); // 4: not stepped
        receive(&mut h, 0, mid, 1_000_000, 90); // 5: stepped
        let kept: Vec<u64> = [1, 4]
            .iter()
            .map(|n| {
                h.lots
                    .iter()
                    .find(|t| t.metadata.entered == *n)
                    .unwrap()
                    .metadata
                    .cost
            })
            .collect();
        let step = [Some(Inheritance::new(RATE as u64, far)), None, None];
        h.pass(0, &step, false, quote, RATE as u64);
        for t in &h.lots {
            let m = t.metadata;
            match m.entered {
                1 | 4 => assert_eq!(m.cost, kept[usize::from(m.entered == 4)]),
                _ => assert_eq!(m.cost, quote),
            }
        }
        // Lot 1 costs 2e10 a share, dearer than the quote, so it goes first.
        // Then the ties at the quote, the later acquired first (the lots
        // not stepped up included: lot 4 costs 1e10 too) and, on the same
        // day, the later entered.
        assert_eq!(entries(&h), [1, 5, 3, 0, 4, 2]);
    }

    #[test]
    fn a_partial_step_up_moves_the_key_by_the_share() {
        let d = ymd(2026, 1, 1);
        let quote = 10_000_000_000;
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES);
        h.receive(0, 0, d, 1_000_000, [1, 1], 2_000_000_000)
            .unwrap(); // below
        h.receive(1, 0, d, 1_000_000, [1, 1], 30_000_000_000)
            .unwrap(); // above
        let step = [
            Some(Inheritance::new(RATE as u64 / 2, d)),
            Some(Inheritance::new(RATE as u64 / 4, d)),
            None,
        ];
        h.pass(0, &step, false, quote, RATE as u64);
        let cost = |n: u64| {
            h.lots
                .iter()
                .find(|t| t.metadata.entered == n)
                .unwrap()
                .metadata
                .cost
        };
        assert_eq!(cost(0), 6_000_000_000); // halfway up from 2e9 to 1e10
        assert_eq!(cost(1), 25_000_000_000); // a quarter of the way down from 3e10
        assert_eq!(entries(&h), [1, 0]);
    }
}
