//! Scheduling policy over the shared books. Each sleeve has one synthetic
//! share per real opening dollar. Market quotes can be much smaller than a
//! cent, so round the trade's total proceeds, never its price per synthetic
//! share. The cash budget lives in Ledger. Purchases enter as receipts and
//! sale proceeds are swept out immediately.
use super::{Date, Shares};
use crate::{
    portfolio_state::proved::{SHARE_UNITS, US, day, to_cents, to_units},
    realization::{Inheritance, date_of, is_long_term},
};
use books::lots::{self, CANADA, Index, Inherit, Intake, Pick, PoolBook, SaleBook, Terms, shard};
#[cfg(test)]
use books::lots::{Scheduling, Ticket};
use books::postings::{convert, cost_of_a_share};
use books::year::{Gains, Rows, gain_of};
use books::{Books, Key};
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

/// The sale's date, which says whether a lot acquired on a day is long term.
#[derive(Clone, Copy)]
struct SaleDate(Date);

impl Terms for SaleDate {
    fn long(&self, day: u64) -> bool {
        is_long_term(date_of(day), self.0)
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

/// A shard as a listed sale reaches it, noting each lot it sells at a loss
/// in either country, as the sale's own receipt states it.
struct Noting<'a> {
    shard: &'a mut Shard,
    /// The exchange rate the sale's Canadian proceeds are converted at.
    fx: u64,
    /// The holding and slot of each lot sold at a loss.
    noted: Vec<(usize, usize)>,
}

impl SaleBook for Noting<'_> {
    type Receipt = books::Sale;

    fn held(&self, account: usize, slot: usize) -> u64 {
        SaleBook::held(&*self.shard, account, slot)
    }

    fn sell(&mut self, account: usize, slot: usize, take: u64, proceeds: u64) -> Self::Receipt {
        let sale = SaleBook::sell(&mut *self.shard, account, slot, take, proceeds);
        if at_a_loss(&sale, self.fx) {
            self.noted.push((account, slot));
        }
        sale
    }
}

impl PoolBook for Noting<'_> {
    fn pool_entry(&self, pool: usize, owner: usize) -> (u64, u64) {
        PoolBook::pool_entry(&*self.shard, pool, owner)
    }
}

/// Whether a sale's receipt gives some owner a US or a Canadian loss: the
/// gains the books record of it (`books::lots`' `observe`), read the same way.
fn at_a_loss(sale: &books::Sale, fx: u64) -> bool {
    sale.proceeds.iter().any(|part| {
        let cost = |country: usize| books::amount_of(part.person, &sale.costs[country]);
        let canadian = convert(part.shares, fx).unwrap_or(u64::MAX);
        gain_of(part.shares, cost(US)) < 0 || gain_of(canadian, cost(CANADA)) < 0
    })
}

/// One lot of a sleeve as it stands: its place in the sale order, its
/// Canadian pool, the day it was acquired as `day` counts it (the date a
/// step-up may move), and each owner's share units and US cost in cents.
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(not(test), allow(dead_code))]
pub(super) struct LotView {
    pub(super) place: usize,
    pub(super) pool: usize,
    pub(super) day: u64,
    pub(super) units: [u64; 2],
    pub(super) basis: [u64; 2],
}

#[derive(Clone, Debug)]
pub(super) struct Holdings {
    /// All owners and lots of an identical property stay together. No
    /// cost operation crosses properties. A simulation fork shares each
    /// untouched property until its first trade.
    records: Vec<Shard>,
    /// The lots in sale order and the cached pool entries and totals.
    pub(super) index: Index,
    marks: OnceLock<Arc<[Vec<Mark>; 2]>>,
    /// The last day, as `day` counts it, on which a listed sale realized a
    /// loss in either country on each pool, by pool.
    losses: BTreeMap<usize, u64>,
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

#[cfg(test)]
fn us_basis(records: &Books, t: Ticket<Scheduling>) -> u64 {
    let k = Key::Lot(t.holding, t.slot);
    records.entry(US, 0, k).1 + records.entry(US, 1, k).1
}

impl Holdings {
    /// `None` if the purchase pool is not one of the pools or a holding's
    /// shares are not weights.
    pub(super) fn new(pools: usize, purchase_pool: usize, shares: &[Shares; 3]) -> Option<Self> {
        let (shard, shards, index) = lots::open(pools, purchase_pool, shares.map(share_units))?;
        Some(Self {
            records: vec![Shard(Arc::new(shard)); shards],
            index,
            marks: OnceLock::new(),
            losses: BTreeMap::new(),
        })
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
        let received = lots::receive(
            &mut self.index,
            &mut self.records,
            holding,
            pool,
            day(date),
            q,
            basis,
            cost,
        );
        if received.is_ok() {
            self.marks.take();
        }
        received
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
        let bought = lots::buy(
            &mut self.index,
            &mut self.records,
            cents,
            quote,
            fx,
            day(date),
        );
        if bought.is_ok() {
            self.marks.take();
        }
        bought
    }

    /// Buy `units` of a sleeve at an integer `quote`, for the cents they are
    /// worth, its Canadian cost at the integer exchange rate `fx`, as one lot
    /// of the purchase holding.
    pub(super) fn buy_units(
        &mut self,
        units: u64,
        quote: u64,
        fx: u64,
        date: Date,
    ) -> Result<(), &'static str> {
        let bought = lots::buy_units(
            &mut self.index,
            &mut self.records,
            units,
            quote,
            fx,
            day(date),
        );
        if bought.is_ok() {
            self.marks.take();
        }
        bought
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
        lots::owned(&self.index)
    }

    #[cfg(test)]
    pub(super) fn owned_units(&self, owner: usize) -> f64 {
        units(self.index.totals[owner].0)
    }

    #[cfg(test)]
    pub(super) fn units(&self) -> f64 {
        self.owned_units(0) + self.owned_units(1)
    }

    /// The cents a sale of every lot at an integer `quote` pays. A sale is one
    /// trade: its cash is `worth` of the units it sells, rounded once whatever
    /// lots it takes, so this is `worth` of all the units held, from the totals.
    /// (Each lot it takes is paid its part of that cash, see `sell`.)
    pub(super) fn worth(&self, quote: u64) -> u64 {
        lots::worth(&self.index, quote)
    }

    /// Whole share units held by both owners.
    pub(super) fn total_units(&self) -> u64 {
        lots::total_units(&self.index)
    }

    #[cfg(test)]
    pub(super) fn canadian_cost(&self, owner: usize) -> f64 {
        dollars(self.index.totals[owner].1)
    }

    #[cfg(test)]
    pub(super) fn lot(&self, i: usize) -> (f64, f64) {
        let t = self.index.lots[i];
        (
            units(self.records[shard(t.pool)].0.shares(t.holding, t.slot)),
            dollars(us_basis(&self.records[shard(t.pool)].0, t)),
        )
    }

    /// Sell about `cents` at an integer `quote`, or everything when `full`,
    /// highest US cost first, with the Canadian proceeds at the integer
    /// exchange rate `fx`. Gives the cash of the trade: `worth` of the units
    /// actually sold, rounded once for the whole sale. Each lot taken is paid
    /// what the units sold through it are worth less what those sold before it
    /// were, so the proceeds in the gains and sale rows add up to the cash.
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
        let held = self.total_units();
        let paid = lots::sell(
            &mut self.index,
            &mut self.records,
            cents,
            quote,
            fx,
            full,
            SaleDate(date),
            gains,
            rows,
        );
        // A sale that took any shares changed the totals.
        if self.total_units() != held {
            self.marks.take();
        }
        paid
    }

    /// Sell the listed lots at an integer `quote`, each a sale of its own paid
    /// the worth of the units it gives, with the Canadian proceeds at the
    /// integer exchange rate `fx`. Gives the cash of the trades, or `None` if
    /// the list was not met as given; the sales made stay. Each pool a sale
    /// realized a loss on, in either country, has `date` as its last loss.
    pub(super) fn sell_listed(
        &mut self,
        picks: &[Pick],
        quote: u64,
        fx: u64,
        date: Date,
        realized: (&mut Gains, &mut Rows),
    ) -> Option<u64> {
        let (gains, rows) = realized;
        let held = self.total_units();
        // The lots the picks name, by shard, holding and slot, read before the
        // sale takes any of them off the list.
        let named: Vec<(usize, usize, usize, usize)> = picks
            .iter()
            .filter_map(|pick| self.index.lots.get(pick.place))
            .map(|t| (shard(t.pool), t.holding, t.slot, t.pool))
            .collect();
        let mut noting: Vec<Noting> = self
            .records
            .iter_mut()
            .map(|shard| Noting {
                shard,
                fx,
                noted: vec![],
            })
            .collect();
        let paid = lots::sell_listed(
            &mut self.index,
            &mut noting,
            picks,
            quote,
            fx,
            SaleDate(date),
            gains,
            rows,
        );
        for (at, shard) in noting.iter().enumerate() {
            for &(holding, slot) in &shard.noted {
                if let Some(&(.., pool)) = named
                    .iter()
                    .find(|n| (n.0, n.1, n.2) == (at, holding, slot))
                {
                    self.losses.insert(pool, day(date));
                }
            }
        }
        // A sale that took any shares changed the totals.
        if self.total_units() != held {
            self.marks.take();
        }
        paid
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
        let steps = inheritances
            .each_ref()
            .map(|inheritance| inheritance.as_ref().map(Inheritance::step));
        let gain = lots::pass(
            &mut self.index,
            &mut self.records,
            died,
            steps,
            deemed_sale,
            quote,
            fx,
        );
        self.marks.take();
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
            for t in &self.index.lots {
                for (i, row) in rows.iter_mut().enumerate() {
                    let (held, cost) = self.index.pools[t.pool][i];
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
            let (held, cost) = self.index.totals[i];
            owner[2] += units(held) * price / fx - dollars(cost);
        }
    }
}

/// What the rule is told of the lots: read by the month's order at the
/// switch, until then only by its tests.
#[cfg_attr(not(test), allow(dead_code))]
impl Holdings {
    /// Each lot in the sale order, as it stands.
    pub(super) fn lot_views(&self) -> impl Iterator<Item = LotView> + '_ {
        self.index.lots.iter().enumerate().map(|(place, t)| {
            let records = &self.records[shard(t.pool)].0;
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

    /// Each owner's share units and Canadian cost, in cents, of a pool.
    pub(super) fn pool_entries(&self, pool: usize) -> [(u64, u64); 2] {
        self.index.pools[pool]
    }

    /// The pool later purchases join.
    pub(super) fn purchase_pool(&self) -> usize {
        self.index.purchase_pool
    }

    /// Each pool a listed sale has realized a loss on, with the last day it did.
    pub(super) fn last_losses(&self) -> impl Iterator<Item = (usize, u64)> + '_ {
        self.losses.iter().map(|(pool, day)| (*pool, *day))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::account_ledger::{DEFAULT_SHARES, RATE, quote_of, rate_of};
    use crate::portfolio_state::proved::CANADA;
    use books::postings::worth;
    use test_support::ymd;

    fn check_marks(h: &Holdings) {
        let mut totals = [(0u64, 0u64); 2];
        for (pool, cached) in h.index.pools.iter().enumerate() {
            for i in 0..2 {
                let read = h.records[shard(pool)].0.entry(CANADA, i, Key::Pool(pool));
                assert_eq!(cached[i], read);
                totals[i].0 += read.0;
                totals[i].1 += read.1;
            }
        }
        assert_eq!(h.index.totals, totals);
        let mut gains = Marks::default();
        let mut marks = <[Vec<[f64; 2]>; 2]>::default();
        h.mark(1.75, 0.8, &mut gains, |i, us, ca| marks[i].push([us, ca]));
        let mut expected = <[Vec<[f64; 2]>; 2]>::default();
        for t in &h.index.lots {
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
        let mut opening = Holdings::new(21, 8, &[[1., 0.], [0., 1.], [0.2, 0.8]]).unwrap();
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
        assert_eq!(fork.index.totals, [(0, 0); 2]);
        check_marks(&opening);
        assert_eq!(opening.index.lots.len(), 84);
    }

    #[test]
    fn a_listed_sale_and_a_purchase_by_units_keep_the_marks_current() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(21, 8, &[[1., 0.], [0., 1.], [0.2, 0.8]]).unwrap();
        for i in 0..12 {
            h.acquire(i % 3, i % 21, d, 13. + i as f64, [i as f64, 10.])
                .unwrap();
        }
        check_marks(&h);
        let held = h.total_units();
        let fifth = h.index.lots[5];
        let whole = h.records[shard(fifth.pool)]
            .0
            .shares(fifth.holding, fifth.slot);
        let picks = [
            Pick { place: 0, units: 1 },
            Pick {
                place: 5,
                units: whole,
            },
        ];
        let quote = quote_of(1.25);
        let (mut gains, mut sales) = (Gains::default(), Rows::default());
        let paid = h.sell_listed(&picks, quote, rate_of(0.71), d, (&mut gains, &mut sales));
        assert_eq!(
            paid,
            Some(worth(1, quote).unwrap() + worth(whole, quote).unwrap())
        );
        assert_eq!(h.index.lots.len(), 11);
        assert_eq!(h.total_units(), held - 1 - whole);
        check_marks(&h);
        h.buy_units(whole / 3, quote, rate_of(0.73), d).unwrap();
        assert_eq!(h.index.lots.len(), 12);
        assert_eq!(h.total_units(), held - 1 - whole + whole / 3);
        check_marks(&h);
    }

    fn us_basis_of_lots(h: &Holdings) -> i64 {
        h.index
            .lots
            .iter()
            .map(|t| us_basis(&h.records[shard(t.pool)].0, *t) as i64)
            .sum()
    }

    /// The units of each listed lot, with the order it entered.
    fn lot_units(h: &Holdings) -> Vec<(u64, u64)> {
        h.index
            .lots
            .iter()
            .map(|t| {
                let units = h.records[shard(t.pool)].0.shares(t.holding, t.slot);
                (t.metadata.entered, units)
            })
            .collect()
    }

    /// A sale is one trade: its cash is `worth` of the units it sold, whatever
    /// lots it took, and the proceeds of the lots in the rows add up to it.
    #[test]
    fn a_sale_across_lots_pays_the_worth_of_the_units_sold() {
        let d = ymd(2026, 1, 1);
        let (mut spread, mut several) = (0, 0);
        for k in 0..60u64 {
            let q = quote_of(0.3 + 0.0173 * k as f64);
            let mut h = Holdings::new(3, 0, &DEFAULT_SHARES).unwrap();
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
            let held = lot_units(&h);
            let mut rows = Rows::default();
            let mut gains = Gains::default();
            let asked = 40 + 53 * k;
            let paid = h.sell(asked, q, rate_of(0.8), d, false, (&mut gains, &mut rows));
            let sold = units - h.total_units();
            assert!(sold > 0);
            assert_eq!(paid, worth(sold, q).unwrap());
            assert!(paid >= asked);
            // The rows are gains; add back the basis they consumed.
            several += usize::from(rows[0].len() > 1);
            let tax_rows: i64 =
                rows[0].iter().map(|r| r[0]).sum::<i64>() + (basis - us_basis_of_lots(&h));
            assert_eq!(tax_rows, paid as i64);
            // What the lots would be paid each priced on its own.
            let left = lot_units(&h);
            let by_lot: u64 = held
                .iter()
                .map(|(entered, units)| {
                    let kept = left.iter().find(|l| l.0 == *entered).map_or(0, |l| l.1);
                    worth(units - kept, q).unwrap()
                })
                .sum();
            spread += usize::from(by_lot != paid);
        }
        // That is a different number in some sales: the rule is the cash's.
        assert!(spread > 0 && several > 30, "{spread} {several}");
    }

    /// The valuation of the lots is `worth` of all the units held, rounded
    /// once; it does not price the lots one by one, which gives other cents.
    #[test]
    fn the_worth_of_the_lots_is_that_of_their_total_units() {
        let d = ymd(2026, 1, 1);
        let quantities = [3.337, 5.25, 7.113, 0.419, 11.007];
        let mut h = Holdings::new(3, 0, &DEFAULT_SHARES).unwrap();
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
            let mut h = Holdings::new(3, 0, &DEFAULT_SHARES).unwrap();
            for i in 0..11 {
                h.acquire(0, i % 3, d, 2.719 + 1.618 * i as f64, [9. + i as f64, 5.])
                    .unwrap();
            }
            let before = h.worth(q);
            assert_eq!(before, worth(h.total_units(), q).unwrap());
            let (mut gains, mut rows) = (Gains::default(), Rows::default());
            let paid = h.sell(0, q, rate_of(0.8), d, true, (&mut gains, &mut rows));
            assert_eq!(paid, before);
            assert!(h.index.lots.is_empty());
            assert_eq!(h.worth(q), 0);
        }
    }

    #[test]
    fn partial_sale_sweeps_only_the_proceeds_credited_to_its_book() {
        let d = ymd(2026, 1, 1);
        let mut h = Holdings::new(9, 8, &DEFAULT_SHARES).unwrap();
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
        let mut h = Holdings::new(9, 8, &DEFAULT_SHARES).unwrap();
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
        assert_eq!(h.index.lots.len(), 1);
        assert_eq!(h.lot(0), (2., 2.));
        assert_eq!(realized.1[0], [[-200, -200], [100, 100]]);
        assert!(h.records.iter().all(|book| book.0.cash(0) == 0));
        check_marks(&h);

        h.sell_real(0., 1.5, 1., d, true, (&mut realized.0, &mut realized.1));
        assert!(h.index.lots.is_empty());
        assert_eq!(h.units(), 0.);
        check_marks(&h);
        assert_eq!(opening.units(), 8.);
        check_marks(&opening);
    }

    #[test]
    fn refuse_unrepresentable_amounts_before_mutation() {
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
        let d = ymd(2026, 1, 1);
        for (q, cost) in [(1e-12, 1.), (f64::INFINITY, 1.), (1., f64::NAN), (1., 1e19)] {
            assert!(h.acquire(0, 0, d, q, [cost, cost]).is_err());
        }
        assert!(h.index.lots.is_empty());
        h.acquire(0, 0, d, 1e11, [1., 1.]).unwrap();
        assert!(h.acquire(1, 0, d, 1e11, [1., 1.]).is_err());
        assert_eq!(h.lot(0), (1e11, 1.));
        check_marks(&h);
    }

    #[test]
    fn buying_twice_at_one_quote_preserves_the_tie() {
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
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

    /// Receive an opening lot of `cents` US cost and `units`, as `acquire` does.
    fn receive(h: &mut Holdings, holding: usize, date: Date, units: u64, cents: u64) {
        let cost = cost_of_a_share(cents, units).unwrap();
        h.receive(holding, 0, date, units, [cents, cents], cost)
            .unwrap();
    }

    #[test]
    fn lots_bought_at_one_quote_tie_whatever_their_cents_and_units() {
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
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
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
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
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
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
        assert_eq!(h.index.lots.len(), 3);
        assert_eq!(sale_order(&h), before);
        assert!(h.lot(2).0 < 0.01);
    }

    #[test]
    fn after_a_whole_step_up_every_stepped_lot_ties_at_the_quote() {
        let (early, mid, far) = (ymd(2026, 1, 1), ymd(2026, 6, 1), ymd(2040, 1, 1));
        let quote = 10_000_000_000; // a dollar a share
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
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
        let step = [Some(Inheritance::new(RATE as u64, far)), None, None];
        h.pass(0, &step, false, quote, RATE as u64);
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
        let mut h = Holdings::new(1, 0, &DEFAULT_SHARES).unwrap();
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

    // ---- TEMPORARY differential test against the frozen oracle (`oracle.rs`) ----

    use crate::account_ledger::oracle;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn pick<T: Copy>(&mut self, items: &[T]) -> T {
            items[self.below(items.len() as u64) as usize]
        }
        fn unit(&mut self) -> f64 {
            (self.next() >> 11) as f64 / (1u64 << 53) as f64
        }
        fn date(&mut self, from: i32) -> Date {
            ymd(
                from + self.below(14) as i32,
                1 + self.below(12) as u32,
                1 + self.below(28) as u32,
            )
        }
    }

    #[derive(Clone, Copy)]
    enum Op {
        Acquire {
            holding: usize,
            pool: usize,
            date: Date,
            quantity: f64,
            costs: [f64; 2],
        },
        Buy {
            cents: u64,
            quote: u64,
            fx: u64,
            date: Date,
        },
        Sell {
            cents: u64,
            quote: u64,
            fx: u64,
            date: Date,
            full: bool,
        },
        Pass {
            died: usize,
            steps: [Option<(u64, Date)>; 3],
            deemed: bool,
            quote: u64,
            fx: u64,
        },
    }

    const POOLS: usize = 21;

    fn quote(r: &mut Rng) -> u64 {
        match r.below(8) {
            0 => 5_000_000_000_000,
            1 => 1,
            2 => u64::MAX,
            3 => 0,
            _ => quote_of(0.05 + 5. * r.unit()),
        }
    }

    fn fx(r: &mut Rng) -> u64 {
        match r.below(10) {
            0 => 0,
            1 => u64::MAX,
            _ => rate_of(0.5 + r.unit()),
        }
    }

    fn cents(r: &mut Rng) -> u64 {
        match r.below(10) {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => 1_000_000_000_000_000,
            4 => r.below(100),
            _ => r.below(200_000),
        }
    }

    fn op(r: &mut Rng, pass: bool) -> Op {
        match if pass { 38 + r.below(2) } else { r.below(38) } {
            0..=15 => Op::Acquire {
                holding: r.below(3) as usize,
                pool: r.below(POOLS as u64) as usize,
                date: r.date(2016),
                quantity: match r.below(12) {
                    0 => 0.,
                    1 => f64::INFINITY,
                    2 => f64::NAN,
                    3 => 1e-12,
                    4 => 1e12,
                    5 => 1e11,
                    6 => -3.,
                    _ => 0.01 + 40. * r.unit(),
                },
                costs: [0, 1].map(|_| match r.below(12) {
                    0 => 0.,
                    1 => f64::NAN,
                    2 => -1.,
                    3 => 1e19,
                    4 => 1e9,
                    _ => 1000. * r.unit(),
                }),
            },
            16..=25 => Op::Buy {
                cents: cents(r),
                quote: quote(r),
                fx: fx(r),
                date: r.date(2016),
            },
            26..=37 => Op::Sell {
                cents: cents(r),
                quote: quote(r),
                fx: fx(r),
                date: r.date(2018),
                full: r.below(8) == 0,
            },
            _ => Op::Pass {
                died: r.below(2) as usize,
                steps: [0, 1, 2].map(|_| match r.below(3) {
                    0 => None,
                    _ => Some((
                        r.pick(&[RATE as u64, RATE as u64 / 2, RATE as u64 / 4, 0]),
                        r.date(2026),
                    )),
                }),
                deemed: r.below(2) == 0,
                quote: quote(r),
                fx: fx(r),
            },
        }
    }

    fn steps(steps: &[Option<(u64, Date)>; 3]) -> [Option<Inheritance>; 3] {
        steps.map(|s| s.map(|(share, date)| Inheritance::new(share, date)))
    }

    fn run_new(h: &mut Holdings, op: Op, g: &mut Gains, rows: &mut Rows) -> String {
        match op {
            Op::Acquire {
                holding,
                pool,
                date,
                quantity,
                costs,
            } => format!("{:?}", h.acquire(holding, pool, date, quantity, costs)),
            Op::Buy {
                cents,
                quote,
                fx,
                date,
            } => format!("{:?}", h.buy(cents, quote, fx, date)),
            Op::Sell {
                cents,
                quote,
                fx,
                date,
                full,
            } => format!("{:?}", h.sell(cents, quote, fx, date, full, (g, rows))),
            Op::Pass {
                died,
                steps: s,
                deemed,
                quote,
                fx,
            } => format!("{:?}", h.pass(died, &steps(&s), deemed, quote, fx)),
        }
    }

    fn run_old(h: &mut oracle::Holdings, op: Op, g: &mut Gains, rows: &mut Rows) -> String {
        match op {
            Op::Acquire {
                holding,
                pool,
                date,
                quantity,
                costs,
            } => format!("{:?}", h.acquire(holding, pool, date, quantity, costs)),
            Op::Buy {
                cents,
                quote,
                fx,
                date,
            } => format!("{:?}", h.buy(cents, quote, fx, date)),
            Op::Sell {
                cents,
                quote,
                fx,
                date,
                full,
            } => format!("{:?}", h.sell(cents, quote, fx, date, full, (g, rows))),
            Op::Pass {
                died,
                steps: s,
                deemed,
                quote,
                fx,
            } => format!("{:?}", h.pass(died, &steps(&s), deemed, quote, fx)),
        }
    }

    /// Every integer the holdings keep: each shard's books field by field (their
    /// `Debug`), the ticket list, the pool entries, the totals, `received`.
    fn state_new(h: &Holdings) -> String {
        format!(
            "{:?}|{:?}|{:?}|{:?}|{}|{}",
            h.records,
            h.index.lots,
            h.index.pools,
            h.index.totals,
            h.index.purchase_pool,
            h.index.received
        )
    }

    fn state_old(h: &oracle::Holdings) -> String {
        format!(
            "{:?}|{:?}|{:?}|{:?}|{}|{}",
            h.records, h.lots, h.pools, h.totals, h.purchase_pool, h.received
        )
    }

    /// The marks and the cached totals' readers, which a stale cache would change.
    fn views_new(h: &Holdings) -> String {
        let mut gains = Marks::default();
        let mut seen = vec![];
        h.mark(1.75, 0.8, &mut gains, |i, us, ca| seen.push((i, us, ca)));
        format!(
            "{gains:?}{seen:?}{:?}{}{}",
            h.owned(),
            h.total_units(),
            h.worth(quote_of(1.3))
        )
    }

    fn views_old(h: &oracle::Holdings) -> String {
        let mut gains = oracle::Marks::default();
        let mut seen = vec![];
        h.mark(1.75, 0.8, &mut gains, |i, us, ca| seen.push((i, us, ca)));
        format!(
            "{gains:?}{seen:?}{:?}{}{}",
            h.owned(),
            h.total_units(),
            h.worth(quote_of(1.3))
        )
    }

    /// Everything the new holdings keep equals the oracle's, after every operation
    /// of a random sequence, including refusals, forks and a mark between operations.
    #[test]
    fn differential_against_the_frozen_oracle() {
        let (mut done, mut refused, mut sold, mut passed, mut panics) = (0, 0, 0, 0, 0);
        // Deaths that put the list in another order, and deaths that left lots tied on cost.
        let (mut reordered, mut tied) = (0, 0);
        for seed in 1..=60u64 {
            let mut r = Rng(0x9E37_79B9_7F4A_7C15 ^ seed.wrapping_mul(0x1234_5678_9ABC_DEF1));
            let mut new = Holdings::new(POOLS, 8, &[[1., 0.], [0., 1.], [0.2, 0.8]]).unwrap();
            let mut old = oracle::Holdings::new(POOLS, 8, &[[1., 0.], [0., 1.], [0.2, 0.8]]);
            let (mut gn, mut rn) = (Gains::default(), Rows::default());
            let (mut go, mut ro) = (Gains::default(), Rows::default());
            for step in 0..500 {
                let o = op(&mut r, step % 13 == 12);
                if r.below(9) == 0 {
                    // A fork takes the operation; the original must not move.
                    let (before_n, before_o) = (state_new(&new), state_old(&old));
                    let (mut fn_, mut fo) = (new.clone(), old.clone());
                    let (mut a, mut b) = (gn, go);
                    let (mut ra, mut rb) = (rn.clone(), ro.clone());
                    let x =
                        catch_unwind(AssertUnwindSafe(|| run_new(&mut fn_, o, &mut a, &mut ra)));
                    let y = catch_unwind(AssertUnwindSafe(|| run_old(&mut fo, o, &mut b, &mut rb)));
                    assert_eq!(x.is_ok(), y.is_ok(), "seed {seed} step {step}: fork panic");
                    if let (Ok(x), Ok(y)) = (x, y) {
                        assert_eq!(x, y);
                        assert_eq!(state_new(&fn_), state_old(&fo), "fork {seed} {step}");
                        assert_eq!((a, ra), (b, rb));
                    }
                    assert_eq!(before_n, state_new(&new), "fork moved the original");
                    assert_eq!(before_o, state_old(&old));
                }
                let entered = |h: &Holdings| -> Vec<u64> {
                    h.index.lots.iter().map(|t| t.metadata.entered).collect()
                };
                let before = entered(&new);
                let x = catch_unwind(AssertUnwindSafe(|| run_new(&mut new, o, &mut gn, &mut rn)));
                let y = catch_unwind(AssertUnwindSafe(|| run_old(&mut old, o, &mut go, &mut ro)));
                assert_eq!(
                    x.is_ok(),
                    y.is_ok(),
                    "seed {seed} step {step}: panic differs"
                );
                let (Ok(x), Ok(y)) = (x, y) else {
                    panics += 1;
                    break;
                };
                assert_eq!(x, y, "seed {seed} step {step}: result");
                assert_eq!(state_new(&new), state_old(&old), "seed {seed} step {step}");
                assert_eq!(
                    (gn, &rn),
                    (go, &ro),
                    "seed {seed} step {step}: gains and rows"
                );
                assert_eq!(
                    views_new(&new),
                    views_old(&old),
                    "seed {seed} step {step}: marks"
                );
                done += 1;
                refused += usize::from(x.starts_with("Err"));
                sold += usize::from(matches!(o, Op::Sell { .. }) && !rn[0].is_empty());
                passed += usize::from(matches!(o, Op::Pass { .. }));
                if matches!(o, Op::Pass { .. }) {
                    reordered += usize::from(before != entered(&new));
                    tied += usize::from(
                        new.index
                            .lots
                            .windows(2)
                            .any(|w| w[0].metadata.cost == w[1].metadata.cost),
                    );
                }
            }
        }
        // The sequences must reach the interesting cases, not only refusals.
        assert!(
            done > 10_000
                && refused > 1000
                && sold > 2000
                && passed > 500
                && reordered > 100
                && tied > 100,
            "{done} {refused} {sold} {passed} {panics} {reordered} {tied}"
        );
    }
}
