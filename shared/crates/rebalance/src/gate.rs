//! The wash-sale gate: which purchases a recent loss refuses, and which sales at
//! a loss an acquisition near the order refuses. Each answer is a proved integer
//! check of `books::basket` (`check_buys`, `check_losses` and `near`, proved in
//! `shared/spec/Merrillfront/Household/BrokerBasketCheck.lean` and
//! `BrokerLossCheck.lean`). This file only turns symbols, pools and dates into
//! their integers: a security is the index of its symbol, a day is a count of
//! days, and the windows are the proved `REPLACEMENT_DAYS` and `SCREENING_DAYS`.
//!
//! The rule runs the gate before it chooses a basket and on the basket it
//! chose; the verifier runs the same conversions on the rows it booked.
use std::collections::{BTreeMap, BTreeSet};

use books::basket::{
    Bought, HeldLot, Loss, REPLACEMENT_DAYS, Related, SCREENING_DAYS, Sale, check_buys,
    check_losses, near,
};
use chrono::{Datelike, NaiveDate};

/// Days since the earliest date chrono holds: whole, and ordered as the dates are.
pub(crate) fn day(date: NaiveDate) -> u64 {
    let days = i64::from(date.num_days_from_ce()) - i64::from(NaiveDate::MIN.num_days_from_ce());
    u64::try_from(days).expect("no date is before the earliest")
}

/// The index of each symbol and of each Canadian pool, in the order they are
/// first met.
#[derive(Default)]
pub(crate) struct Index<'a> {
    securities: BTreeMap<&'a str, usize>,
    pools: BTreeMap<&'a str, usize>,
    next_pool: usize,
}

impl<'a> Index<'a> {
    pub(crate) fn security(&mut self, symbol: &'a str) -> usize {
        let next = self.securities.len();
        *self.securities.entry(symbol).or_insert(next)
    }

    /// The index of a named pool. A lot or purchase with no pool is given an
    /// index that no other has.
    fn pool(&mut self, name: Option<&'a str>) -> usize {
        if let Some(at) = name.and_then(|name| self.pools.get(name)) {
            return *at;
        }
        let at = self.next_pool;
        self.next_pool += 1;
        if let Some(name) = name {
            self.pools.insert(name, at);
        }
        at
    }

    pub(crate) fn lot(
        &mut self,
        symbol: &'a str,
        pool: Option<&'a str>,
        acquired: NaiveDate,
    ) -> HeldLot {
        HeldLot {
            security: self.security(symbol),
            pool: self.pool(pool),
            day: day(acquired),
        }
    }

    pub(crate) fn bought(&mut self, symbol: &'a str, pool: Option<&'a str>) -> Bought {
        Bought {
            security: self.security(symbol),
            pool: self.pool(pool),
        }
    }

    /// The pairs as the section states them, one way only: a loss on a key is
    /// barred by an acquisition of a security the key lists.
    pub(crate) fn related(
        &mut self,
        replacements: &'a BTreeMap<String, BTreeSet<String>>,
    ) -> Vec<Related> {
        replacements
            .iter()
            .flat_map(|(symbol, listed)| listed.iter().map(move |other| (symbol, other)))
            .map(|(symbol, other)| Related {
                a: self.security(symbol),
                b: self.security(other),
            })
            .collect()
    }
}

/// The facts of the purchase check: the barred securities, and each realized
/// loss on its own security and on every security its own lists.
pub(crate) struct Purchases {
    barred: Vec<usize>,
    losses: Vec<Loss>,
    today: u64,
}

impl Purchases {
    pub(crate) fn new<'a>(
        index: &mut Index<'a>,
        barred: impl Iterator<Item = &'a String>,
        recent_losses: &'a BTreeMap<String, Vec<NaiveDate>>,
        related: &[Related],
        as_of: NaiveDate,
    ) -> Self {
        let barred = barred.map(|symbol| index.security(symbol)).collect();
        let mut losses = vec![];
        for (symbol, days) in recent_losses {
            let security = index.security(symbol);
            let replaced_by = related.iter().filter(|pair| pair.a == security);
            for security in std::iter::once(security).chain(replaced_by.map(|pair| pair.b)) {
                losses.extend(days.iter().map(|d| Loss {
                    security,
                    day: day(*d),
                }));
            }
        }
        Self {
            barred,
            losses,
            today: day(as_of),
        }
    }

    /// The proved purchase check (`check_buys`) of purchases of `bought`, in
    /// order: `(0, 0)` when every one is admissible, otherwise the reason and
    /// the index of the first that is not (1 barred, 2 a loss on it, or on a
    /// security that lists it, in the window, 3 bought twice). A loss is recent
    /// when it was realized no later than the day of the order and within
    /// `REPLACEMENT_DAYS` of it.
    pub(crate) fn refused(&self, bought: &[usize]) -> (u8, usize) {
        check_buys(
            bought,
            &self.barred,
            &self.losses,
            self.today,
            REPLACEMENT_DAYS,
        )
    }

    /// The days from the order to the first day on which the purchase check no
    /// longer finds a loss, among those realized by the day of the order, that
    /// refuses a purchase of `security`. Nothing when none refuses it now.
    pub(crate) fn frees_in(&self, security: usize) -> u64 {
        let realized: Vec<Loss> = self
            .losses
            .iter()
            .copied()
            .filter(|loss| loss.day <= self.today)
            .collect();
        // Every such loss is more than the window behind after `window + 1` days.
        let mut days = 0;
        while check_buys(
            &[security],
            &[],
            &realized,
            self.today + days,
            REPLACEMENT_DAYS,
        )
        .0 != 0
        {
            days += 1;
        }
        days
    }
}

/// The facts of the loss check for sales on one day: the acquisitions near
/// it and the related pairs.
pub(crate) struct Losses {
    today: u64,
    near: Vec<HeldLot>,
    related: Vec<Related>,
}

impl Losses {
    /// `acquisitions` are every lot the request states, sold or not. They are
    /// filtered once with `near`: only a lot acquired within the window can bar
    /// a loss (`lot_bars` in `books::basket`).
    pub(crate) fn new(
        as_of: NaiveDate,
        acquisitions: impl Iterator<Item = HeldLot>,
        related: Vec<Related>,
    ) -> Self {
        let today = day(as_of);
        Self {
            today,
            near: acquisitions
                .filter(|lot| near(lot.day, today, SCREENING_DAYS))
                .collect(),
            related,
        }
    }

    /// The proved loss check (`check_losses`) of `sales`, each beside the lot it
    /// sells, with the purchases `buys`: `(0, 0)` when every sale is admissible,
    /// otherwise the reason and the index of the first that is not (2 a
    /// purchase bars the loss, 3 a lot acquired within `SCREENING_DAYS` of the
    /// order does). The check sees the near acquisitions and the sold lots
    /// themselves.
    pub(crate) fn refused(&self, sales: &[(HeldLot, Sale)], buys: &[Bought]) -> (u8, usize) {
        let mut lots = self.near.clone();
        let sales: Vec<Sale> = sales
            .iter()
            .map(|(lot, sale)| {
                lots.push(*lot);
                Sale {
                    lot: lots.len() - 1,
                    ..*sale
                }
            })
            .collect();
        check_losses(
            &sales,
            &lots,
            buys,
            &self.related,
            self.today,
            SCREENING_DAYS,
        )
    }

    /// Whether the loss check refuses a sale of a lot alone at the marks,
    /// beside the purchases `buys`: for each lot, at a loss in US dollars or
    /// not and in Canadian dollars or not, `refused` of that one sale. The
    /// near acquisitions are copied once for all the lots asked about.
    pub(crate) fn holds_back<'s>(
        &'s self,
        buys: &'s [Bought],
    ) -> impl FnMut(HeldLot, bool, bool) -> bool + 's {
        let mut lots = self.near.clone();
        move |lot, us_loss, canadian_loss| {
            lots.push(lot);
            let sale = Sale {
                lot: lots.len() - 1,
                ..marked(us_loss, canadian_loss)
            };
            let refused = check_losses(
                &[sale],
                &lots,
                buys,
                &self.related,
                self.today,
                SCREENING_DAYS,
            )
            .0 != 0;
            lots.pop();
            refused
        }
    }
}

/// A sale at the marks, of which the request states only whether it is at a
/// loss in US dollars and whether it is at one in Canadian dollars. The loss
/// check reads nothing else of a sale.
pub(crate) fn marked(us_loss: bool, canadian_loss: bool) -> Sale {
    sale(0, 0, u64::from(us_loss), canadian_loss)
}

/// A sale in the rule's cents: the gross at the mark, the commission and the
/// cost released. Its Canadian result is the stated fact, at the marks.
pub(crate) fn sale(gross: u64, commission: u64, cost: u64, canadian_loss: bool) -> Sale {
    Sale {
        lot: 0,
        gross,
        commission,
        cost,
        canadian: canadian_loss,
        ca_negative: canadian_loss,
        ca_proceeds: 0,
        ca_cost0: 0,
        ca_cost1: 0,
        ca_cost2: 0,
    }
}
