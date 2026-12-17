//! Scheduling policy over the shared books. Each sleeve has one synthetic
//! share per real opening dollar. Market quotes can be much smaller than a
//! cent, so round the trade's total proceeds, never its price per synthetic
//! share. The cash budget lives in Ledger. Purchases enter as receipts and
//! sale proceeds are swept out immediately.
use super::{
    Date, PURCHASE_HOLDING, Sales, Shares, TaxAmounts,
    lot_index::{
        GROUP, PoolBook, Proceeds, SaleBook, SaleTicket, Selection, liquidate, refresh_pool_entry,
        shard,
    },
};
use crate::{
    portfolio_state::proved::{CANADA, SHARE_UNITS, US, day, to_cents, to_units},
    realization::{Inheritance, is_long_term},
};
use books::{Books, Key, Part};
use std::sync::{Arc, OnceLock};

/// A lot selector. Quantities, ownership and both costs live only in Books.
#[derive(Clone, Copy, Debug)]
pub(super) struct Ticket {
    holding: usize,
    slot: usize,
    pool: usize,
    pub(super) date: Date,
    /// Selection only. Keep the unrounded price that set the priority.
    /// Two lots stepped up at the same quote must remain tied even if
    /// rounding their *total* costs to cents gave different unit ratios.
    priority: f64,
}

impl SaleTicket for Ticket {
    fn select(&self) -> Selection {
        Selection {
            pool: self.pool,
            account: self.holding,
            slot: self.slot,
        }
    }
}

/// Keep the valid prefix of tickets even if receipt processing unwinds.
struct ActiveLots<'a> {
    tickets: &'a mut Vec<Ticket>,
    active: usize,
}

impl Drop for ActiveLots<'_> {
    fn drop(&mut self) {
        self.tickets.truncate(self.active);
    }
}

/// Price-independent inputs for a deferred-tax quote. A mark is discarded
/// on any change to the books, never adjusted or used to execute a sale.
#[derive(Debug)]
struct Mark {
    units: f64,
    us: f64,
    ca: f64,
}

#[derive(Clone, Debug)]
pub(super) struct Holdings {
    /// All owners and lots of an identical property stay together. No
    /// cost operation crosses properties. A simulation fork shares each
    /// untouched property until its first trade.
    records: Vec<Arc<Books>>,
    /// Highest US basis per unit last, most recent first on a tie.
    pub(super) lots: Vec<Ticket>,
    /// Read index, refreshed only from Books::entry. The proved book
    /// keeps pools as a sparse list. Look up a changed pool once instead
    /// of scanning the list for every lot at every monthly valuation.
    pools: Vec<[(u64, u64); 2]>,
    totals: [(u64, u64); 2],
    purchase_pool: usize,
    marks: OnceLock<Arc<[Vec<Mark>; 2]>>,
}

fn units(q: u64) -> f64 {
    q as f64 / SHARE_UNITS
}

fn dollars(cents: u64) -> f64 {
    cents as f64 / 100.
}

impl Proceeds for f64 {
    fn cents(&self, take: u64) -> u64 {
        to_cents(units(take) * self)
    }
}

impl SaleBook for Arc<Books> {
    type Receipt = books::Sale;

    fn held(&self, account: usize, slot: usize) -> u64 {
        self.shares(account, slot)
    }

    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> Self::Receipt {
        Arc::make_mut(self)
            .sell_and_sweep(account, slot, take, proceeds)
            .expect("held lot")
    }
}

impl PoolBook for Arc<Books> {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64) {
        self.entry(CANADA, owner, Key::Pool(pool))
    }
}

fn weights([first, _]: Shares) -> Vec<Part> {
    let n = to_units(first);
    [n, SHARE_UNITS as u64 - n]
        .into_iter()
        .enumerate()
        .filter(|&(_, shares)| shares != 0)
        .map(|(person, shares)| Part { person, shares })
        .collect()
}

#[cfg(test)]
fn us_basis(records: &Books, t: Ticket) -> u64 {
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
            records: vec![empty; pools.div_ceil(GROUP)],
            lots: vec![],
            pools: vec![[(0, 0); 2]; pools],
            totals: [(0, 0); 2],
            purchase_pool,
            marks: OnceLock::new(),
        }
    }

    pub(super) fn acquire(
        &mut self,
        holding: usize,
        pool: usize,
        date: Date,
        quantity: f64,
        costs: [f64; 2],
    ) -> Result<(), String> {
        self.receive(holding, pool, date, quantity, costs, costs[US] / quantity)
    }

    fn receive(
        &mut self,
        holding: usize,
        pool: usize,
        date: Date,
        quantity: f64,
        costs: [f64; 2],
        priority: f64,
    ) -> Result<(), String> {
        let q = to_units(quantity);
        if q == 0 || !quantity.is_finite() || q == u64::MAX {
            return Err("unrepresentable scheduled lot quantity".into());
        }
        let basis = costs.map(to_cents);
        if costs.iter().any(|c| !c.is_finite() || *c < 0.) || basis.contains(&u64::MAX) {
            return Err("unrepresentable scheduled lot cost".into());
        }
        // Combined totals fit even after passing everything to one owner.
        for (k, extra) in [q, basis[CANADA]].into_iter().enumerate() {
            let existing = self.totals.map(|(units, cost)| [units, cost][k]);
            if existing[0]
                .checked_add(existing[1])
                .and_then(|v| v.checked_add(extra))
                .is_none()
            {
                return Err("scheduled holdings exceed the book range".into());
            }
        }
        let r = Arc::make_mut(&mut self.records[shard(pool)]);
        let slot = r.slots(holding);
        assert!(r.acquire(holding, pool, day(date), q, 0, &basis.to_vec()));
        self.refresh(pool);
        let ticket = Ticket {
            holding,
            slot,
            pool,
            date,
            priority,
        };
        let at = self
            .lots
            .partition_point(|other| other.priority <= ticket.priority);
        self.lots.insert(at, ticket);
        Ok(())
    }

    pub(super) fn buy(
        &mut self,
        amount: f64,
        quote: f64,
        fx: f64,
        date: Date,
    ) -> Result<(), String> {
        let q = amount / quote;
        if to_units(q) == 0 && to_cents(amount) == 0 {
            return Ok(());
        }
        self.receive(
            PURCHASE_HOLDING,
            self.purchase_pool,
            date,
            q,
            [amount, amount / fx],
            quote,
        )
    }

    fn refresh(&mut self, pool: usize) {
        self.marks.take();
        Self::refresh_totals(&self.records, &mut self.pools[pool], &mut self.totals, pool);
    }

    fn refresh_totals(
        records: &[Arc<Books>],
        entries: &mut [(u64, u64); 2],
        totals: &mut [(u64, u64); 2],
        pool: usize,
    ) {
        for (owner, (total, entry)) in totals.iter_mut().zip(entries).enumerate() {
            refresh_pool_entry(records, total, entry, pool, owner);
        }
    }

    pub(super) fn owned_units(&self, owner: usize) -> f64 {
        units(self.totals[owner].0)
    }

    pub(super) fn units(&self) -> f64 {
        self.owned_units(0) + self.owned_units(1)
    }

    #[cfg(test)]
    pub(super) fn canadian_cost(&self, owner: usize) -> f64 {
        dollars(self.totals[owner].1)
    }

    #[cfg(test)]
    pub(super) fn lot(&self, i: usize) -> (f64, f64) {
        let t = self.lots[i];
        (
            units(self.records[shard(t.pool)].shares(t.holding, t.slot)),
            dollars(us_basis(&self.records[shard(t.pool)], t)),
        )
    }

    pub(super) fn payout_shares(&self, amount: f64) -> [f64; 2] {
        let a = self.owned_units(0);
        let b = self.owned_units(1);
        if a + b == 0. {
            return [0.; 2];
        }
        let first = amount * (a / (a + b));
        [first, amount - first]
    }

    pub(super) fn sell(
        &mut self,
        amount: f64,
        quote: f64,
        fx: f64,
        date: Date,
        full: bool,
        realized: (&mut TaxAmounts, &mut Sales),
    ) {
        let (gains, sales) = realized;
        let left = to_units(amount / quote);
        let active = self.lots.len();
        let mut lots = ActiveLots {
            tickets: &mut self.lots,
            active,
        };
        liquidate(
            &mut self.records,
            lots.tickets,
            &mut lots.active,
            left,
            full,
            &quote,
            &mut |records, t, sold| {
                let pool = t.pool;
                self.marks.take();
                Self::refresh_totals(records, &mut self.pools[pool], &mut self.totals, pool);
                let term = usize::from(is_long_term(t.date, date));
                for part in sold.proceeds {
                    let i = part.person;
                    let us = (part.shares as i128 - books::amount_of(i, &sold.costs[US]) as i128)
                        as f64
                        / 100.;
                    let ca = (to_cents(dollars(part.shares) / fx) as i128
                        - books::amount_of(i, &sold.costs[CANADA]) as i128)
                        as f64
                        / 100.;
                    if us != 0. || ca != 0. {
                        gains[i][term] += us;
                        gains[i][2] += ca;
                        sales[i].push([us, ca]);
                    }
                }
            },
        );
    }

    pub(super) fn pass(
        &mut self,
        died: usize,
        inheritances: &[Option<Inheritance>; 3],
        deemed: bool,
        price: f64,
        fx: f64,
    ) -> f64 {
        let heir = 1 - died;
        let successors = vec![Part {
            person: heir,
            shares: 1,
        }];
        let mut gain = 0.;
        if deemed {
            // One valuation per pool, before the spouse takes the shares.
            for pool in 0..self.pools.len() {
                let (q, _) = self.pools[pool][died];
                if q > 0 {
                    let value = to_cents(units(q) * price / fx);
                    let cost = Arc::make_mut(&mut self.records[shard(pool)])
                        .rebase(CANADA, died, Key::Pool(pool), q, value)
                        .expect("held pool");
                    gain += dollars(value) - dollars(cost);
                }
            }
        }
        let carry = vec![0, 0];
        for t in &mut self.lots {
            if self.pools[t.pool][died].0 == 0 && inheritances[t.holding].is_none() {
                continue;
            }
            let r = Arc::make_mut(&mut self.records[shard(t.pool)]);
            r.pass(t.holding, t.slot, died, &successors, &carry, &carry);
            // The US fraction counted for spouses can differ from either
            // owner's contributions. Apply it to the combined lot basis.
            if let Some(step) = &inheritances[t.holding] {
                let key = Key::Lot(t.holding, t.slot);
                let (q, cost) = r.entry(US, heir, key);
                let mut basis = dollars(cost);
                t.priority = step.adjusted(t.priority, price);
                step.apply(&mut basis, &mut t.date, units(q) * price);
                r.rebase(US, heir, key, q, to_cents(basis))
                    .expect("inherited lot");
            }
        }
        Arc::make_mut(&mut self.records[shard(self.purchase_pool)])
            .retitle(PURCHASE_HOLDING, successors);
        self.lots.sort_by(|a, b| a.priority.total_cmp(&b.priority));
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
        gains: &mut TaxAmounts,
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
                        self.records[shard(t.pool)].entry(US, i, Key::Lot(t.holding, t.slot));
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

    pub(super) fn mark_canada(&self, price: f64, fx: f64, gains: &mut TaxAmounts) {
        for (i, owner) in gains.iter_mut().enumerate() {
            let (held, cost) = self.totals[i];
            owner[2] += units(held) * price / fx - dollars(cost);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::account_ledger::DEFAULT_SHARES;
    use test_support::ymd;

    fn check_marks(h: &Holdings) {
        let mut totals = [(0u64, 0u64); 2];
        for (pool, cached) in h.pools.iter().enumerate() {
            for i in 0..2 {
                let read = h.records[shard(pool)].entry(CANADA, i, Key::Pool(pool));
                assert_eq!(cached[i], read);
                totals[i].0 += read.0;
                totals[i].1 += read.1;
            }
        }
        assert_eq!(h.totals, totals);
        let mut gains = TaxAmounts::default();
        let mut marks = Sales::default();
        h.mark(1.75, 0.8, &mut gains, |i, us, ca| marks[i].push([us, ca]));
        let mut expected = Sales::default();
        for t in &h.lots {
            let r = &h.records[shard(t.pool)];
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
        let mut gains = TaxAmounts::default();
        let mut sales = Sales::default();
        for amount in [0.01, 209., 399.] {
            fork.sell(amount, 1., 0.71, d, false, (&mut gains, &mut sales));
            check_marks(&fork);
            fork.buy(amount, 1.02, 0.73, d).unwrap();
            check_marks(&fork);
        }
        fork.pass(
            0,
            &[
                Some(Inheritance::new(1., d)),
                None,
                Some(Inheritance::new(0.5, d)),
            ],
            true,
            1.75,
            0.82,
        );
        check_marks(&fork);
        fork.buy(77., 1., 0.7, d).unwrap();
        assert_eq!(fork.owned_units(0), 0.);
        check_marks(&fork);
        fork.sell(fork.units(), 1., 0.7, d, true, (&mut gains, &mut sales));
        check_marks(&fork);
        assert_eq!(fork.totals, [(0, 0); 2]);
        check_marks(&opening);
        assert_eq!(opening.lots.len(), 84);
    }

    #[test]
    fn partial_sale_sweeps_only_the_proceeds_credited_to_its_book() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(9, 8, &DEFAULT_SHARES);
        h.acquire(0, 0, d, 4., [4., 4.]).unwrap();
        h.acquire(0, 8, d, 4., [8., 8.]).unwrap();
        Arc::make_mut(&mut h.records[1]).deposit(0, 3);
        let mut realized = (TaxAmounts::default(), Sales::default());
        h.sell(4.5, 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert_eq!(h.records[0].cash(0), 0);
        assert_eq!(h.records[1].cash(0), 3);
        assert_eq!(realized.1[0], [[-1.5, -1.5]]);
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
        let mut realized = (TaxAmounts::default(), Sales::default());
        h.sell(0., 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert!(
            h.records
                .iter()
                .zip(&opening.records)
                .all(|(a, b)| Arc::ptr_eq(a, b))
        );
        assert!(realized.1[0].is_empty());

        h.sell(9., 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert_eq!(h.lots.len(), 1);
        assert_eq!(h.lot(0), (2., 2.));
        assert_eq!(realized.1[0], [[-2., -2.], [1., 1.]]);
        assert!(h.records.iter().all(|book| book.cash(0) == 0));
        check_marks(&h);

        h.sell(0., 1.5, 1., d, true, (&mut realized.0, &mut realized.1));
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
        h.buy(1003., 0.9, 1., ymd(2026, 1, 1)).unwrap();
        h.buy(1005., 0.9, 1., ymd(2028, 1, 1)).unwrap();
        assert_eq!(h.lots.last().unwrap().date, ymd(2028, 1, 1));
        assert_eq!(h.lots[0].priority, h.lots[1].priority);
    }
}
