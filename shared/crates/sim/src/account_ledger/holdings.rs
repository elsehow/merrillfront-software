//! The taxable lots as the simulator holds them: the proved sleeves
//! (`books::lots::Held`) over books that forks share copy-on-write, and what
//! the rule and the planning marks read of them.
//!
//! Each sleeve has one synthetic share per real opening dollar. Market quotes
//! can be much smaller than a cent, so a trade's total proceeds are rounded,
//! never its price per synthetic share.
use super::Date;
use crate::portfolio_state::proved::{SHARE_UNITS, US, day, to_cents};
use books::ledger::Title;
use books::lots::{self, Inherit, Intake, Pick, PoolBook, SaleBook, SaleDay, Sleeve, shard};
use books::postings::cost_of_a_share;
use books::year::{Gains, Rows};
use books::{Books, Key};
use std::sync::Arc;

/// A view of gains in dollars: a planning mark, never a posting.
pub(super) type Marks = [[f64; 3]; 2];

/// One property's books, shared copy-on-write between forks. A local type, so
/// the shell can implement the lot index's traits for it.
#[derive(Clone, Debug)]
pub(super) struct Shard(Arc<Books>);

impl SaleBook for Shard {
    type Receipt = books::Sale;

    fn held(&self, account: usize, slot: usize) -> u64 {
        SaleBook::held(&*self.0, account, slot)
    }

    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> Self::Receipt {
        SaleBook::sell(Arc::make_mut(&mut self.0), account, slot, take, proceeds)
    }
}

impl PoolBook for Shard {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64) {
        PoolBook::pool_entry(&*self.0, pool, owner)
    }
}

impl Intake for Shard {
    fn slots(&self, holding: usize) -> usize {
        Intake::slots(&*self.0, holding)
    }

    fn acquire(&mut self, holding: usize, pool: usize, day: u64, q: u64, basis: [u64; 2]) {
        Intake::acquire(Arc::make_mut(&mut self.0), holding, pool, day, q, basis)
    }
}

impl Inherit for Shard {
    fn deem(&mut self, died: usize, pool: usize, q: u64, value: u64) -> u64 {
        Inherit::deem(Arc::make_mut(&mut self.0), died, pool, q, value)
    }

    fn pass_lot(&mut self, holding: usize, slot: usize, died: usize, heir: usize) {
        Inherit::pass_lot(Arc::make_mut(&mut self.0), holding, slot, died, heir)
    }

    fn lot_entry(&self, heir: usize, holding: usize, slot: usize) -> (u64, u64) {
        Inherit::lot_entry(&*self.0, heir, holding, slot)
    }

    fn step_lot(&mut self, heir: usize, holding: usize, slot: usize, q: u64, basis: u64) {
        Inherit::step_lot(Arc::make_mut(&mut self.0), heir, holding, slot, q, basis)
    }

    fn retitle_to(&mut self, holding: usize, heir: usize) {
        Inherit::retitle_to(Arc::make_mut(&mut self.0), holding, heir)
    }
}

/// One lot of a sleeve as it stands: its place in the sale order, its
/// Canadian pool, the day it was acquired as `day` counts it (the date a
/// step-up may move), and each owner's share units and US cost in cents.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct LotView {
    pub(super) place: usize,
    pub(super) pool: usize,
    pub(super) day: u64,
    pub(super) units: [u64; 2],
    pub(super) basis: [u64; 2],
}

/// One sleeve of the simulator's taxable lots.
pub(super) type Holdings = Sleeve<Shard>;

fn units(q: u64) -> f64 {
    q as f64 / SHARE_UNITS
}

fn dollars(cents: u64) -> f64 {
    cents as f64 / 100.
}

/// A sleeve with no lot, its three holdings owned as `titles` say. `None` if
/// the purchase pool is not one of the pools or a holding has no owner.
pub(super) fn open(pools: usize, purchase_pool: usize, titles: &[Title; 3]) -> Option<Holdings> {
    let (shard, shards, index) = lots::open(pools, purchase_pool, titles.map(|t| t.units))?;
    Some(Sleeve {
        index,
        shards: vec![Shard(Arc::new(shard)); shards],
        losses: vec![None; pools],
    })
}

/// Receive a lot of `q` share units, at the costs given in dollars.
pub(super) fn receive(
    sleeve: &mut Holdings,
    holding: usize,
    pool: usize,
    date: Date,
    q: u64,
    costs: [f64; 2],
) -> Result<(), &'static str> {
    if q == 0 || q == u64::MAX {
        return Err("unrepresentable scheduled lot quantity");
    }
    if costs.iter().any(|c| !c.is_finite() || *c < 0.) {
        return Err("unrepresentable scheduled lot cost");
    }
    let basis = costs.map(to_cents);
    let cost = cost_of_a_share(basis[US], q).ok_or("unrepresentable scheduled lot cost")?;
    let (index, shards) = (&mut sleeve.index, &mut sleeve.shards);
    lots::receive(index, shards, holding, pool, day(date), q, basis, cost)
}

/// What the rule and the planning marks read of a sleeve.
pub(super) trait Reads {
    /// Each lot in the sale order, as it stands.
    fn lot_views(&self) -> impl Iterator<Item = LotView> + '_;
    /// Whole share units held by both owners.
    fn total_units(&self) -> u64;
    /// The pool later purchases join.
    fn purchase_pool(&self) -> usize;
    /// Each pool a listed sale has realized a loss on, with the last day it did.
    fn last_losses(&self) -> impl Iterator<Item = (usize, u64)> + '_;
    /// What a sale of the listed lots would record, on a copy of the books,
    /// which share each property until a sale changes it: for each lot sold,
    /// in the order sold, whether some owner's gain is below zero in US
    /// dollars and whether in Canadian dollars (`lots::losses_of`). `None` if
    /// the list would not be met.
    fn losses(&self, picks: &[Pick], quote: u64, fx: u64, date: Date) -> Option<Vec<[bool; 2]>>;
    /// A mark for planning, with each owner's pooled cost spread over
    /// that owner's shares. This quote neither sells nor changes a lot.
    fn mark(&self, price: f64, fx: f64, gains: &mut Marks, sale: impl FnMut(usize, f64, f64));
    /// The Canadian part of the mark alone.
    fn mark_canada(&self, price: f64, fx: f64, gains: &mut Marks);
}

impl Reads for Holdings {
    fn lot_views(&self) -> impl Iterator<Item = LotView> + '_ {
        self.index.lots.iter().enumerate().map(|(place, t)| {
            let records = &self.shards[shard(t.pool)].0;
            let entry = |owner: usize| records.entry(US, owner, Key::Lot(t.holding, t.slot));
            let (first, second) = (entry(0), entry(1));
            LotView {
                place,
                pool: t.pool,
                day: t.metadata.day,
                units: [first.0, second.0],
                basis: [first.1, second.1],
            }
        })
    }

    fn total_units(&self) -> u64 {
        lots::total_units(&self.index)
    }

    fn purchase_pool(&self) -> usize {
        self.index.purchase_pool
    }

    fn last_losses(&self) -> impl Iterator<Item = (usize, u64)> + '_ {
        (self.losses.iter().enumerate()).filter_map(|(pool, day)| day.map(|day| (pool, day)))
    }

    fn losses(&self, picks: &[Pick], quote: u64, fx: u64, date: Date) -> Option<Vec<[bool; 2]>> {
        let (mut index, mut shards) = (self.index.clone(), self.shards.clone());
        let (mut gains, mut rows, mut flags) = (Gains::default(), Rows::default(), vec![]);
        lots::sell_listed(
            &mut index,
            &mut shards,
            picks,
            quote,
            fx,
            SaleDay(day(date)),
            &mut gains,
            &mut rows,
            &mut vec![],
            &mut flags,
        )?;
        Some(flags)
    }

    fn mark(&self, price: f64, fx: f64, gains: &mut Marks, mut sale: impl FnMut(usize, f64, f64)) {
        for (i, owner) in gains.iter_mut().enumerate() {
            for t in &self.index.lots {
                let (held, cost) = self.index.pools[t.pool][i];
                if held == 0 {
                    continue;
                }
                let key = Key::Lot(t.holding, t.slot);
                let (q, basis) = self.shards[shard(t.pool)].0.entry(US, i, key);
                if q > 0 {
                    let value = units(q) * price;
                    let us = value - dollars(basis);
                    owner[1] += us;
                    let ca = dollars(cost) * (q as f64 / held as f64);
                    sale(i, us, value / fx - ca);
                }
            }
        }
        self.mark_canada(price, fx, gains);
    }

    fn mark_canada(&self, price: f64, fx: f64, gains: &mut Marks) {
        for (i, owner) in gains.iter_mut().enumerate() {
            let (held, cost) = self.index.totals[i];
            owner[2] += units(held) * price / fx - dollars(cost);
        }
    }
}

/// A sleeve traded by itself, in dollars, for the tests.
#[cfg(test)]
pub(super) trait Trades: Sized {
    fn new(pools: usize, purchase_pool: usize, titles: &[Title; 3]) -> Option<Self>;
    fn acquire(
        &mut self,
        holding: usize,
        pool: usize,
        date: Date,
        quantity: f64,
        costs: [f64; 2],
    ) -> Result<(), &'static str>;
    /// Buy `amount` real dollars at a dollar `price` and a real `fx`.
    fn buy_real(
        &mut self,
        amount: f64,
        price: f64,
        fx: f64,
        date: Date,
    ) -> Result<(), &'static str>;
    /// Sell about `amount` real dollars at a dollar `price` and a real `fx`,
    /// or everything when `full`, from the end of the sale order.
    fn sell_real(
        &mut self,
        amount: f64,
        price: f64,
        fx: f64,
        date: Date,
        full: bool,
        realized: (&mut Gains, &mut Rows),
    ) -> u64;
    fn sell_listed(
        &mut self,
        picks: &[Pick],
        quote: u64,
        fx: u64,
        date: Date,
        realized: (&mut Gains, &mut Rows),
    ) -> Option<u64>;
    fn pass(&mut self, died: usize, steps: [Option<lots::Step>; 3], quote: u64, fx: u64);
    fn owned_units(&self, owner: usize) -> f64;
    fn units(&self) -> f64;
    fn canadian_cost(&self, owner: usize) -> f64;
    /// A lot's shares and US cost.
    fn lot(&self, i: usize) -> (f64, f64);
}

#[cfg(test)]
impl Trades for Holdings {
    fn new(pools: usize, purchase_pool: usize, titles: &[Title; 3]) -> Option<Self> {
        open(pools, purchase_pool, titles)
    }

    fn acquire(
        &mut self,
        holding: usize,
        pool: usize,
        date: Date,
        quantity: f64,
        costs: [f64; 2],
    ) -> Result<(), &'static str> {
        let q = crate::portfolio_state::proved::to_units(quantity);
        receive(self, holding, pool, date, q, costs)
    }

    fn buy_real(
        &mut self,
        amount: f64,
        price: f64,
        fx: f64,
        date: Date,
    ) -> Result<(), &'static str> {
        let quote = super::quote_of(price);
        let units = books::postings::units_for(to_cents(amount), quote).ok_or("no units")?;
        let (index, shards) = (&mut self.index, &mut self.shards);
        lots::buy_units(
            index,
            shards,
            units,
            quote,
            0,
            super::rate_of(fx),
            day(date),
        )
    }

    fn sell_real(
        &mut self,
        amount: f64,
        price: f64,
        fx: f64,
        date: Date,
        full: bool,
        realized: (&mut Gains, &mut Rows),
    ) -> u64 {
        let quote = super::quote_of(price);
        let mut left = match books::postings::units_to_raise(to_cents(amount), quote) {
            Some(units) if !full => units,
            _ => u64::MAX,
        };
        let mut picks = vec![];
        for (place, t) in self.index.lots.iter().enumerate().rev() {
            if left == 0 {
                break;
            }
            let held = self.shards[shard(t.pool)].0.shares(t.holding, t.slot);
            let units = held.min(left);
            picks.push(Pick {
                place,
                units,
                charge: 0,
                order: 0,
            });
            left -= units;
        }
        picks.reverse();
        self.sell_listed(&picks, quote, super::rate_of(fx), date, realized)
            .expect("the picks are in order and within the lots")
    }

    fn sell_listed(
        &mut self,
        picks: &[Pick],
        quote: u64,
        fx: u64,
        date: Date,
        (gains, rows): (&mut Gains, &mut Rows),
    ) -> Option<u64> {
        let mut lost = vec![];
        let paid = lots::sell_listed(
            &mut self.index,
            &mut self.shards,
            picks,
            quote,
            fx,
            SaleDay(day(date)),
            gains,
            rows,
            &mut lost,
            &mut vec![],
        );
        for pool in lost {
            self.losses[pool] = Some(day(date));
        }
        paid
    }

    fn pass(&mut self, died: usize, steps: [Option<lots::Step>; 3], quote: u64, fx: u64) {
        let (index, shards) = (&mut self.index, &mut self.shards);
        lots::pass(index, shards, died, steps, false, quote, fx);
    }

    fn owned_units(&self, owner: usize) -> f64 {
        units(self.index.totals[owner].0)
    }

    fn units(&self) -> f64 {
        self.owned_units(0) + self.owned_units(1)
    }

    fn canadian_cost(&self, owner: usize) -> f64 {
        dollars(self.index.totals[owner].1)
    }

    fn lot(&self, i: usize) -> (f64, f64) {
        let v = self.lot_views().nth(i).expect("a lot");
        (
            units(v.units[0] + v.units[1]),
            dollars(v.basis[0] + v.basis[1]),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::account_ledger::{DEFAULT_TITLES, RATE, quote_of, step_up};
    use test_support::ymd;

    #[test]
    fn partial_sale_sweeps_only_the_proceeds_credited_to_its_book() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(9, 8, &DEFAULT_TITLES).unwrap();
        h.acquire(0, 0, d, 4., [4., 4.]).unwrap();
        h.acquire(0, 8, d, 4., [8., 8.]).unwrap();
        Arc::make_mut(&mut h.shards[1].0).deposit(0, 3);
        let mut realized = (Gains::default(), Rows::default());
        h.sell_real(4.5, 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert_eq!(h.shards[0].0.cash(0), 0);
        assert_eq!(h.shards[1].0.cash(0), 3);
        assert_eq!(realized.1[0], [vec![[-150, -150]], vec![]]);
        assert_eq!(h.lot(0), (4., 4.));
        assert_eq!(h.lot(1), (1., 2.));
    }

    #[test]
    fn a_sale_in_the_sale_order_takes_lots_from_both_shards() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(9, 8, &DEFAULT_TITLES).unwrap();
        h.acquire(0, 0, d, 4., [4., 4.]).unwrap();
        h.acquire(0, 8, d, 4., [8., 8.]).unwrap();
        let opening = h.clone();
        let mut realized = (Gains::default(), Rows::default());
        h.sell_real(0., 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert!(
            h.shards
                .iter()
                .zip(&opening.shards)
                .all(|(a, b)| Arc::ptr_eq(&a.0, &b.0))
        );
        assert!(realized.1[0].iter().all(Vec::is_empty));

        h.sell_real(9., 1.5, 1., d, false, (&mut realized.0, &mut realized.1));
        assert_eq!(h.index.lots.len(), 1);
        assert_eq!(h.lot(0), (2., 2.));
        // The dearer lot, in the second shard, is sold whole and the rest from
        // the first; a listed sale records them in the list's order.
        assert_eq!(realized.1[0], [vec![[100, 100], [-200, -200]], vec![]]);
        assert!(h.shards.iter().all(|book| book.0.cash(0) == 0));

        h.sell_real(0., 1.5, 1., d, true, (&mut realized.0, &mut realized.1));
        assert!(h.index.lots.is_empty());
        assert_eq!(h.units(), 0.);
        assert_eq!(opening.units(), 8.);
    }

    #[test]
    fn refuse_unrepresentable_amounts_before_mutation() {
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
        let d = ymd(2026, 1, 1);
        for (q, cost) in [(1e-12, 1.), (f64::INFINITY, 1.), (1., f64::NAN), (1., 1e19)] {
            assert!(h.acquire(0, 0, d, q, [cost, cost]).is_err());
        }
        assert!(h.index.lots.is_empty());
        h.acquire(0, 0, d, 1e11, [1., 1.]).unwrap();
        assert!(h.acquire(1, 0, d, 1e11, [1., 1.]).is_err());
        assert_eq!(h.lot(0), (1e11, 1.));
    }

    #[test]
    fn buying_twice_at_one_quote_preserves_the_tie() {
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
        h.buy_real(1003., 0.9, 1., ymd(2026, 1, 1)).unwrap();
        h.buy_real(1005., 0.9, 1., ymd(2028, 1, 1)).unwrap();
        assert_eq!(
            h.index.lots.last().unwrap().metadata.day,
            day(ymd(2028, 1, 1))
        );
        assert_eq!(h.index.lots[0].metadata.cost, h.index.lots[1].metadata.cost);
    }

    /// The lots in the order a sale takes them: (cost, day, entered).
    fn sale_order(h: &Holdings) -> Vec<(u64, u64, u64)> {
        h.index
            .lots
            .iter()
            .rev()
            .map(|t| (t.metadata.cost, t.metadata.day, t.metadata.entered))
            .collect()
    }

    fn entries(h: &Holdings) -> Vec<u64> {
        sale_order(h).iter().map(|l| l.2).collect()
    }

    fn received(h: &mut Holdings, holding: usize, date: Date, q: u64, basis: [u64; 2], cost: u64) {
        let (index, shards) = (&mut h.index, &mut h.shards);
        lots::receive(index, shards, holding, 0, day(date), q, basis, cost).unwrap();
    }

    /// Receive an opening lot of `cents` US cost and `units`, as `acquire` does.
    fn receive(h: &mut Holdings, holding: usize, date: Date, units: u64, cents: u64) {
        let cost = cost_of_a_share(cents, units).unwrap();
        received(h, holding, date, units, [cents, cents], cost);
    }

    #[test]
    fn lots_bought_at_one_quote_tie_whatever_their_cents_and_units() {
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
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
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
        receive(&mut h, 0, d, 7, 3); // entered 0
        receive(&mut h, 0, d, 14, 6); // 1: the same cost written differently
        receive(&mut h, 0, d, 5, 0); // 2: no cost, the cheapest
        receive(&mut h, 0, d, 7, 4); // 3: dearer
        receive(&mut h, 0, ymd(2025, 1, 1), 7, 3); // 4: the same, acquired earlier
        assert_eq!(sale_order(&h)[1].0, sale_order(&h)[2].0);
        assert_eq!(entries(&h), [3, 1, 0, 4, 2]);
        assert_eq!(h.index.lots[0].metadata.cost, 0);
        // A lot of no units cannot be received, nor one whose cost is out of range.
        assert!(h.acquire(0, 0, d, 0., [1., 1.]).is_err());
        assert_eq!(
            h.acquire(0, 0, d, 1e-8, [1e9, 1.]),
            Err("unrepresentable scheduled lot cost")
        );
        assert_eq!(h.index.lots.len(), 5);
    }

    #[test]
    fn a_partial_sale_leaves_the_rest_in_its_place() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
        for (cents, units) in [(5, 1_000_000), (9, 1_000_000), (7, 1_000_000)] {
            receive(&mut h, 0, d, units, cents);
        }
        let before = sale_order(&h);
        assert_eq!(entries(&h), [1, 2, 0]);
        let (mut gains, mut rows) = (Gains::default(), Rows::default());
        // A tiny quote sells part of the dearest lot for less than a cent.
        let paid = h.sell_real(0.01, 500., 1., d, false, (&mut gains, &mut rows));
        assert!(paid <= 1);
        assert_eq!(h.index.lots.len(), 3);
        assert_eq!(sale_order(&h), before);
        assert!(h.lot(2).0 < 0.01);
    }

    #[test]
    fn after_a_whole_step_up_every_stepped_lot_ties_at_the_quote() {
        let (early, mid, far) = (ymd(2026, 1, 1), ymd(2026, 6, 1), ymd(2040, 1, 1));
        let quote = 10_000_000_000; // a dollar a share
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
        receive(&mut h, 0, mid, 10_000_000, 50); // 0: stepped, a dearer lot
        receive(&mut h, 1, mid, 1_000_000, 2); // 1: not stepped
        receive(&mut h, 0, early, 5_000_000, 1); // 2: stepped, half a cent a unit
        receive(&mut h, 0, mid, 3, 1); // 3: stepped, a few units for a cent
        receive(&mut h, 1, early, 4_000_000, 4); // 4: not stepped
        receive(&mut h, 0, mid, 1_000_000, 90); // 5: stepped
        let kept: Vec<u64> = [1, 4]
            .iter()
            .map(|n| {
                h.index
                    .lots
                    .iter()
                    .find(|t| t.metadata.entered == *n)
                    .unwrap()
                    .metadata
                    .cost
            })
            .collect();
        let step = [Some(step_up(RATE as u64, far)), None, None];
        h.pass(0, step, quote, RATE as u64);
        for t in &h.index.lots {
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
        let mut h = Holdings::new(1, 0, &DEFAULT_TITLES).unwrap();
        received(&mut h, 0, d, 1_000_000, [1, 1], 2_000_000_000); // below
        received(&mut h, 1, d, 1_000_000, [1, 1], 30_000_000_000); // above
        let step = [
            Some(step_up(RATE as u64 / 2, d)),
            Some(step_up(RATE as u64 / 4, d)),
            None,
        ];
        h.pass(0, step, quote, RATE as u64);
        let cost = |n: u64| {
            h.index
                .lots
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
