//! A month of the household: what it needs, what it asks of its rule, the rule's
//! answer as an order, and the order carried out.
//!
//! [`month`] is the simulator's whole month. It starts the month
//! (`ledger::begin_month`), states the household to the rule
//! (`request::request`) with what bars a loss, takes the one answer
//! (`answer::answer`), turns it into the ledger's units, places and cents, and
//! finishes the month (`ledger::finish_month`). When the books then record a
//! loss that the wash-sale rules bar, the month is refused.
//! `../Merrillfront/Simulator/Ledger/RuledMonth.lean` proves that a month that
//! returns did this.
//!
//! No function here can panic or overflow while each sleeve's units fit.
#![allow(clippy::question_mark, clippy::ptr_arg)]

use crate::answer::{answer, buys, buys_some, Answered, Gate, Watched};
use crate::basket::{bars, near, Bought, HeldLot, SCREENING_DAYS};
use crate::broker_cash::{self, narrow, Charges};
use crate::choice::{needs, order, up, Holding, Offer, Sheltered, Sold, Turn};
use crate::decide::{shelter, Decision, Request};
use crate::ledger::{
    self, begin_month, finish_month, signed, Done, Engine, Failure, Ledger, Order, Told,
};
use crate::lots::{shard, Index, Inherit, Intake, Pick, PoolBook, SaleBook, Sleeve};
use crate::postings::{worth, Account, Fault, BOND, RATE, STOCK};
use crate::request::{request, today, Rule, LEAST};

/// The ledger's units in a tick of a share.
const TICK: u64 = 10_000;
/// The pool of a purchase or a lot outside the taxable account: none.
const NO_POOL: usize = usize::MAX;

/// Why a month gave out.
#[derive(Clone, Copy, Debug)]
pub enum Stopped {
    /// The ledger refused it.
    Failed(Failure),
    /// The rule's settings contradict each other.
    Unfit,
    /// The books recorded a loss that the wash-sale rules bar on the sale of
    /// `units` of the lot that was at `place` in its sleeve.
    Loss {
        sleeve: usize,
        place: usize,
        pool: usize,
        units: u64,
    },
}

/// What a month did.
#[derive(Clone, Debug)]
pub struct Ran {
    pub done: Done,
    /// Whether nothing was traded because the sales' charges come to more than
    /// there is beyond the cash to keep.
    pub refused: bool,
    /// The cents of the cash to keep that no account could give.
    pub short: u64,
    /// The cents of the order's charges.
    pub fees: u64,
}

/// How many lots each pool has.
fn lots_of(index: &Index) -> Vec<u64> {
    let mut count = vec![0u64; index.pools.len()];
    let mut i = 0;
    while i < index.lots.len() {
        let pool = index.lots[i].pool;
        if pool < count.len() {
            count[pool] = count[pool].saturating_add(1);
        }
        i += 1;
    }
    count
}

/// The cents a sale of a lot must bring for one owner's part of it, `piece`, to
/// be booked at no loss at `rate`: their cost of what is `held` (`choice::needs`),
/// carried from their `units` of the lot to `all` of it.
fn least(rate: u64, piece: u64, units: u64, all: u64, held: Holding) -> u64 {
    if units == 0 {
        return 0;
    }
    let whole = match needs(rate, piece, held) {
        Some(cents) => {
            if units == all {
                Some(cents)
            } else {
                narrow(up(cents as u128 * all as u128, units as u128))
            }
        }
        None => None,
    };
    match whole {
        Some(cents) => cents,
        None => u64::MAX,
    }
}

/// The lesser of two.
fn least_of(a: u64, b: u64) -> u64 {
    if a < b {
        a
    } else {
        b
    }
}

/// The greater of two.
fn most_of(a: u64, b: u64) -> u64 {
    if a < b {
        b
    } else {
        a
    }
}

/// What the wash-sale rules read of the lot at `place`, and the cents its
/// smallest sale, a share or all it has, needs: for each owner, in US dollars
/// against their cost of the lot and in Canadian against their cost of its pool,
/// which `count` lots share.
fn watched<S: Inherit>(
    sleeve: &Sleeve<S>,
    count: &Vec<u64>,
    ticks: &Vec<u64>,
    fx: u64,
    place: usize,
) -> Option<Watched> {
    let index = &sleeve.index;
    if place >= index.lots.len() {
        return None;
    }
    let t = &index.lots[place];
    if t.pool >= ticks.len() || t.pool >= count.len() || t.pool >= index.pools.len() {
        return None;
    }
    let book = &sleeve.shards[shard(t.pool)];
    let (first, paid) = book.lot_entry(0, t.holding, t.slot);
    let (second, more) = book.lot_entry(1, t.holding, t.slot);
    let Some(all) = first.checked_add(second) else {
        return None;
    };
    let Some(share) = ticks[t.pool].checked_mul(TICK) else {
        return None;
    };
    if all == 0 {
        return None;
    }
    let piece = least_of(all, share);
    let part = (piece as u128 * first as u128 / all as u128) as u64;
    let rest = piece.saturating_sub(part);
    let [(mine, cost), (theirs, other)] = index.pools[t.pool];
    let many = count[t.pool];
    let par = RATE as u64;
    let lot = Holding {
        units: first,
        cost: paid,
        lots: 1,
    };
    let pool = Holding {
        units: mine,
        cost,
        lots: many,
    };
    let (us, canada) = (
        least(par, part, first, all, lot),
        least(fx, part, first, all, pool),
    );
    let lot = Holding {
        units: second,
        cost: more,
        lots: 1,
    };
    let pool = Holding {
        units: theirs,
        cost: other,
        lots: many,
    };
    Some(Watched {
        lot: HeldLot {
            security: t.pool,
            pool: t.pool,
            day: t.metadata.day,
        },
        needs: (
            most_of(us, least(par, rest, second, all, lot)),
            most_of(canada, least(fx, rest, second, all, pool)),
        ),
    })
}

/// [`watched`] of each lot offered, and its place in the sleeve.
fn watch<S: Inherit>(
    sleeve: &Sleeve<S>,
    ticks: &Vec<u64>,
    fx: u64,
    offers: &Vec<Offer>,
) -> Option<(Vec<Watched>, Vec<usize>)> {
    let count = lots_of(&sleeve.index);
    let mut all: Vec<Watched> = Vec::with_capacity(offers.len());
    let mut places: Vec<usize> = Vec::with_capacity(offers.len());
    let mut i = 0;
    while i < offers.len() {
        let place = offers[i].rank.reference;
        let Some(one) = watched(sleeve, &count, ticks, fx, place) else {
            return None;
        };
        all.push(one);
        places.push(place);
        i += 1;
    }
    Some((all, places))
}

/// The lots acquired near `today`, after those `found`.
fn near_lots(index: &Index, today: u64, found: Vec<HeldLot>) -> Vec<HeldLot> {
    let mut all = found;
    let mut i = 0;
    while i < index.lots.len() {
        let t = &index.lots[i];
        if near(t.metadata.day, today, SCREENING_DAYS) {
            all.push(HeldLot {
                security: t.pool,
                pool: t.pool,
                day: t.metadata.day,
            });
        }
        i += 1;
    }
    all
}

/// `found`, and a fund that an account last `bought` near `today`.
fn near_fund(
    found: Vec<HeldLot>,
    security: usize,
    bought: Option<u64>,
    today: u64,
) -> Vec<HeldLot> {
    let mut all = found;
    if let Some(day) = bought {
        if near(day, today, SCREENING_DAYS) {
            all.push(HeldLot {
                security,
                pool: NO_POOL,
                day,
            });
        }
    }
    all
}

/// The funds the accounts bought near `today`, after the lots `found`.
fn near_funds(
    bought: &Vec<[Option<u64>; 2]>,
    funds: &Vec<[usize; 2]>,
    today: u64,
    found: Vec<HeldLot>,
) -> Vec<HeldLot> {
    let mut all = found;
    let mut a = 0;
    while a < bought.len() && a < funds.len() {
        all = near_fund(all, funds[a][STOCK], bought[a][STOCK], today);
        all = near_fund(all, funds[a][BOND], bought[a][BOND], today);
        a += 1;
    }
    all
}

/// `found`, and `security` when an account comes to hold more of it.
fn more_of(found: Vec<Bought>, security: usize, before: u64, after: u64) -> Vec<Bought> {
    let mut all = found;
    if before < after {
        all.push(Bought {
            security,
            pool: NO_POOL,
        });
    }
    all
}

/// The funds that the accounts buy in their own trades, `before` to `after`.
fn sheltered(
    funds: &Vec<[usize; 2]>,
    before: &Vec<Sheltered>,
    after: &Vec<Sheltered>,
) -> Vec<Bought> {
    let mut all: Vec<Bought> = Vec::new();
    let mut a = 0;
    while a < funds.len() && a < before.len() && a < after.len() {
        let (was, is) = (before[a], after[a]);
        all = more_of(all, funds[a][STOCK], was.stock, is.stock);
        all = more_of(all, funds[a][BOND], was.bond, is.bond);
        a += 1;
    }
    all
}

/// A purchase that joins a sleeve's pool.
fn joins<S>(sleeve: &Sleeve<S>) -> Bought {
    let pool = sleeve.index.purchase_pool;
    Bought {
        security: pool,
        pool,
    }
}

/// What bars a loss on the lots of request `r` today, and each sleeve's places.
fn gate<S: Inherit>(
    run: &Ledger<S>,
    rule: &Rule,
    today: u64,
    r: &Request,
) -> Option<(Gate, [Vec<usize>; 2])> {
    let (stock, bond) = (&run.held.pair[STOCK], &run.held.pair[BOND]);
    let fx = run.held.fx;
    let Some((stocks, stock_places)) = watch(stock, &rule.ticks, fx, &r.stocks) else {
        return None;
    };
    let Some((bonds, bond_places)) = watch(bond, &rule.ticks, fx, &r.bonds) else {
        return None;
    };
    let Some(moved) = shelter(&r.settings, &r.accounts, r.household, r.stock, r.review) else {
        return None;
    };
    let sheltered = sheltered(&rule.funds, &r.accounts, &moved.after);
    // Room for the taxable account's two funds beside them.
    if sheltered.len() > usize::MAX - 2 {
        return None;
    }
    let near = near_lots(&stock.index, today, Vec::new());
    let near = near_lots(&bond.index, today, near);
    let gate = Gate {
        bonds,
        stocks,
        near: near_funds(&run.bought, &rule.funds, today, near),
        related: rule.related.clone(),
        today,
        window: SCREENING_DAYS,
        stock_fund: joins(stock),
        bond_fund: joins(bond),
        sheltered,
    };
    Some((gate, [stock_places, bond_places]))
}

/// The ledger's units in `sold` of the rule's, of a pool with `ticks` in a share.
fn units_of(sold: u64, ticks: u64) -> Option<u64> {
    if sold % LEAST != 0 {
        return None;
    }
    (sold / LEAST).checked_mul(ticks)
}

/// The ledger's units sold of each lot, by place, and of each pool, when the
/// lots at `places` sell `sold` of the rule's.
fn placed(
    index: &Index,
    ticks: &Vec<u64>,
    places: &Vec<usize>,
    sold: &Vec<u64>,
) -> Option<(Vec<u64>, Vec<u64>)> {
    let mut parts = vec![0u64; index.lots.len()];
    let mut pools = vec![0u64; ticks.len()];
    let mut j = 0;
    while j < places.len() && j < sold.len() {
        let place = places[j];
        if place >= index.lots.len() {
            return None;
        }
        let pool = index.lots[place].pool;
        if pool >= ticks.len() {
            return None;
        }
        let Some(units) = units_of(sold[j], ticks[pool]) else {
            return None;
        };
        let Some(sum) = pools[pool].checked_add(units) else {
            return None;
        };
        parts[place] = units;
        pools[pool] = sum;
        j += 1;
    }
    Some((parts, pools))
}

/// The charge on an order of `units` of a pool with `ticks` in a share, and what
/// of it the order is not worth.
fn charge(units: u64, ticks: u64, quote: u64, charges: &Charges) -> Option<(u64, u64)> {
    if units == 0 || ticks == 0 {
        return Some((0, 0));
    }
    let Some(shares) = (units / ticks).checked_mul(LEAST) else {
        return None;
    };
    let Some(value) = (quote as u128 * ticks as u128).checked_mul(shares as u128) else {
        return None;
    };
    let sold = Sold {
        units: shares,
        worth: value,
    };
    let Some((_, commission, spread)) = order(sold, charges) else {
        return None;
    };
    match (commission.checked_add(spread), worth(units, quote)) {
        (Some(charge), Some(worth)) => Some((charge, charge.saturating_sub(worth))),
        _ => None,
    }
}

/// The charge on each pool's order, all of them, and what of them the orders are
/// not worth.
fn charged(
    pools: &Vec<u64>,
    ticks: &Vec<u64>,
    quote: u64,
    charges: &Charges,
) -> Option<(Vec<u64>, u64, u64)> {
    let mut each: Vec<u64> = Vec::new();
    let (mut all, mut over) = (0u64, 0u64);
    let mut p = 0;
    while p < pools.len() && p < ticks.len() {
        let Some((cents, rest)) = charge(pools[p], ticks[p], quote, charges) else {
            return None;
        };
        let (Some(sum), Some(left)) = (all.checked_add(cents), over.checked_add(rest)) else {
            return None;
        };
        each.push(cents);
        all = sum;
        over = left;
        p += 1;
    }
    Some((each, all, over))
}

/// The sales of a sleeve in the order of its lots, each with its pool's order
/// and the charge on that, and the pool of each.
fn picks(
    index: &Index,
    parts: &Vec<u64>,
    pools: &Vec<u64>,
    charges: &Vec<u64>,
) -> Option<(Vec<Pick>, Vec<usize>)> {
    let mut all: Vec<Pick> = Vec::new();
    let mut of: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < index.lots.len() && i < parts.len() {
        if parts[i] > 0 {
            let pool = index.lots[i].pool;
            if pool >= pools.len() || pool >= charges.len() {
                return None;
            }
            all.push(Pick {
                place: i,
                units: parts[i],
                charge: charges[pool],
                order: pools[pool],
            });
            of.push(pool);
        }
        i += 1;
    }
    Some((all, of))
}

/// A sleeve's sales as the ledger is told them.
struct Sales {
    picks: Vec<Pick>,
    /// The pool of each.
    pools: Vec<usize>,
    /// The orders' charges, and what of them the orders are not worth.
    charges: u64,
    over: u64,
}

fn sales(
    index: &Index,
    ticks: &Vec<u64>,
    quote: u64,
    charges: &Charges,
    places: &Vec<usize>,
    sold: &Vec<u64>,
) -> Option<Sales> {
    let Some((parts, pools)) = placed(index, ticks, places, sold) else {
        return None;
    };
    let Some((each, all, over)) = charged(&pools, ticks, quote, charges) else {
        return None;
    };
    match picks(index, &parts, &pools, &each) {
        Some((picks, of)) => Some(Sales {
            picks,
            pools: of,
            charges: all,
            over,
        }),
        None => None,
    }
}

/// The ledger's units and the charge of a purchase that joins a pool with
/// `ticks` in a share.
fn purchase(bought: Option<broker_cash::Bought>, ticks: u64) -> Option<(u64, u64)> {
    let Some(bought) = bought else {
        return Some((0, 0));
    };
    if bought.shares == 0 {
        return Some((0, 0));
    }
    let Some(share) = ticks.checked_mul(TICK) else {
        return None;
    };
    match (
        bought.shares.checked_mul(share),
        bought.row.commission.checked_add(bought.spread),
    ) {
        (Some(units), Some(charge)) => Some((units, charge)),
        _ => None,
    }
}

/// What an account trades of a fund, from its `units` at the `quote` to `after`
/// cents.
fn moves(units: u64, quote: u64, after: u64) -> Option<i64> {
    let Some(before) = worth(units, quote) else {
        return None;
    };
    match signed(after as i128 - before as i128) {
        Ok(cents) => Some(cents),
        Err(_) => None,
    }
}

/// What each account trades of its two funds, to come to `after`.
fn trades(held: &Vec<Account>, quote: [u64; 2], after: &Vec<Sheltered>) -> Option<Vec<[i64; 2]>> {
    let mut plan: Vec<[i64; 2]> = Vec::new();
    let mut a = 0;
    while a < held.len() && a < after.len() {
        let (Some(stock), Some(bond)) = (
            moves(held[a].units[STOCK], quote[STOCK], after[a].stock),
            moves(held[a].units[BOND], quote[BOND], after[a].bond),
        ) else {
            return None;
        };
        plan.push([stock, bond]);
        a += 1;
    }
    Some(plan)
}

/// `row` less the fund sold in a turn.
fn sells(row: [i64; 2], turn: Turn) -> Option<[i64; 2]> {
    match (
        signed(row[STOCK] as i128 - turn.stock as i128),
        signed(row[BOND] as i128 - turn.bond as i128),
    ) {
        (Ok(stock), Ok(bond)) => Some([stock, bond]),
        _ => None,
    }
}

/// The accounts at `places` give what their `turns` say: each sells its funds
/// for it in the `plan`, and withdraws the gross.
fn give(
    plan: &mut Vec<[i64; 2]>,
    gross: &mut Vec<(usize, u64)>,
    places: &Vec<usize>,
    turns: &Vec<Turn>,
) -> Option<()> {
    let mut i = 0;
    while i < places.len() && i < turns.len() {
        let (place, turn) = (places[i], turns[i]);
        if place >= plan.len() {
            return None;
        }
        let Some(row) = sells(plan[place], turn) else {
            return None;
        };
        let all = turn.cash as u128 + turn.bond as u128 + turn.stock as u128;
        let Some(all) = narrow(all) else {
            return None;
        };
        plan[place] = row;
        if all > 0 {
            gross.push((place, all));
        }
        i += 1;
    }
    Some(())
}

/// The rule's decision as the ledger is told it: the order; the withdrawals;
/// the pool of each lot sold; and the order's charges.
fn order_of<S>(
    run: &Ledger<S>,
    rule: &Rule,
    charges: &Charges,
    places: &[Vec<usize>; 2],
    d: &Decision,
) -> Option<(Order, Vec<(usize, u64)>, [Vec<usize>; 2], u64)> {
    let (stock, bond) = (&run.held.pair[STOCK].index, &run.held.pair[BOND].index);
    let (quote, ticks) = (run.quote, &rule.ticks);
    let sold = &d.cash.sold_stocks;
    let Some(stocks) = sales(stock, ticks, quote[STOCK], charges, &places[STOCK], sold) else {
        return None;
    };
    let sold = &d.cash.sold_bonds;
    let Some(bonds) = sales(bond, ticks, quote[BOND], charges, &places[BOND], sold) else {
        return None;
    };
    if stock.purchase_pool >= ticks.len() || bond.purchase_pool >= ticks.len() {
        return None;
    }
    let bills = &d.purchases.bills;
    let Some((stock_units, stock_charge)) = purchase(bills.stock, ticks[stock.purchase_pool])
    else {
        return None;
    };
    let Some((bond_units, bond_charge)) = purchase(bills.bonds, ticks[bond.purchase_pool]) else {
        return None;
    };
    let held = &run.state.cash.accounts;
    let Some(mut plan) = trades(held, quote, &d.shelter.after) else {
        return None;
    };
    let mut gross: Vec<(usize, u64)> = Vec::new();
    let (first, last) = (&rule.settings.cash_first, &rule.settings.cash_last);
    if give(&mut plan, &mut gross, first, &d.opening.first).is_none() {
        return None;
    }
    if give(&mut plan, &mut gross, last, &d.purchases.last).is_none() {
        return None;
    }
    let fees =
        stocks.charges as u128 + bonds.charges as u128 + stock_charge as u128 + bond_charge as u128;
    match (narrow(fees), stocks.over.checked_add(bonds.over)) {
        (Some(fees), Some(fee)) => {
            let order = Order {
                plan,
                sales: [stocks.picks, bonds.picks],
                fee,
                buys: [stock_units, bond_units],
                charges: [stock_charge, bond_charge],
            };
            Some((order, gross, [stocks.pools, bonds.pools], fees))
        }
        _ => None,
    }
}

/// Whether the books recorded a loss `today` on a pool, by its last in `losses`.
fn lost(losses: &Vec<Option<u64>>, pool: usize, today: u64) -> bool {
    if pool >= losses.len() {
        return false;
    }
    match losses[pool] {
        Some(day) => day == today,
        None => false,
    }
}

/// The first lot sold, of those of `pools`, whose pool the books recorded a loss
/// on today that is barred beside what was `bought`; as many as there are when
/// none is.
fn barred_loss(
    losses: &Vec<Option<u64>>,
    gate: &Gate,
    bought: &Vec<Bought>,
    pools: &Vec<usize>,
) -> usize {
    let mut i = 0;
    while i < pools.len() {
        let pool = pools[i];
        let lot = HeldLot {
            security: pool,
            pool,
            day: gate.today,
        };
        if lost(losses, pool, gate.today)
            && bars(
                lot,
                true,
                &gate.near,
                bought,
                &gate.related,
                gate.today,
                gate.window,
            )
        {
            return i;
        }
        i += 1;
    }
    i
}

/// Refuse a sleeve's sales when the books recorded a barred loss on one.
fn check<S>(
    run: &Ledger<S>,
    gate: &Gate,
    bought: &Vec<Bought>,
    sleeve: usize,
    pools: &Vec<usize>,
    picks: &Vec<Pick>,
) -> Result<(), Stopped> {
    let at = barred_loss(&run.held.pair[sleeve].losses, gate, bought, pools);
    if at < picks.len() && at < pools.len() {
        return Err(Stopped::Loss {
            sleeve,
            place: picks[at].place,
            pool: pools[at],
            units: picks[at].units,
        });
    }
    Ok(())
}

/// What the rule's answer to the month's request is, for the ledger to be told.
pub struct Asked {
    pub order: Option<Order>,
    pub withdrawals: Vec<(usize, u64)>,
    gate: Gate,
    /// What is bought, and of each lot sold the pool.
    bought: Vec<Bought>,
    pools: [Vec<usize>; 2],
    /// The cash to keep that could not be raised, and the charges of the order.
    pub short: u64,
    pub fees: u64,
}

/// Ask the rule what to do this month, when the household needs `needed` cents
/// beyond its reserve.
pub fn ask<S: Inherit>(
    run: &Ledger<S>,
    terms: &ledger::Terms,
    rule: &Rule,
    target: u32,
    needed: u64,
) -> Result<Asked, Stopped> {
    let range = Stopped::Failed(Failure::Refused(Fault::Range));
    let today = match today(run, terms) {
        Ok(today) => today,
        Err(fault) => return Err(Stopped::Failed(Failure::Refused(fault))),
    };
    let request = match request(run, terms, rule, today, target, needed) {
        Ok(request) => request,
        Err(fault) => return Err(Stopped::Failed(Failure::Refused(fault))),
    };
    let Some((gate, places)) = gate(run, rule, today, &request) else {
        return Err(range);
    };
    let charges = request.settings.charges;
    let (stock_fund, bond_fund) = (request.stock_fund, request.bond_fund);
    match answer(request, &gate) {
        Answered::Basket(chosen, _) => {
            let d = &chosen.decision;
            let Some((order, withdrawals, pools, fees)) = order_of(run, rule, &charges, &places, d)
            else {
                return Err(range);
            };
            let bills = &d.purchases.bills;
            let stock = buys_some(stock_fund, bills.stock);
            let bonds = buys_some(bond_fund, bills.bonds);
            let bought = buys(&gate, stock, bonds);
            Ok(Asked {
                order: Some(order),
                withdrawals,
                bought,
                gate,
                pools,
                short: d.purchases.short,
                fees,
            })
        }
        Answered::Charges => Ok(Asked {
            order: None,
            withdrawals: Vec::new(),
            bought: Vec::new(),
            gate,
            pools: [Vec::new(), Vec::new()],
            short: 0,
            fees: 0,
        }),
        Answered::Unfit => Err(Stopped::Unfit),
        Answered::TooLarge => Err(range),
    }
}

/// **The household's month**: the one after the last closed, told what `told`
/// says of it but its order, when the household aims at `target` millionths of
/// stock and expects `expected` cents of income.
pub fn month<S, E>(
    run: &mut Ledger<S>,
    terms: &ledger::Terms,
    rule: &Rule,
    engine: &E,
    told: Told,
    target: u32,
    expected: i64,
) -> Result<Ran, Stopped>
where
    S: SaleBook<Receipt = crate::Sale> + PoolBook + Intake + Inherit,
    E: Engine,
{
    let needed = match begin_month(run, terms, engine, told.asked, expected) {
        Ok(needed) => needed,
        Err(fault) => return Err(Stopped::Failed(Failure::Refused(fault))),
    };
    let asked = ask(run, terms, rule, target, needed)?;
    let mut told = told;
    told.order = asked.order;
    told.withdrawals = asked.withdrawals;
    let done = match finish_month(run, terms, engine, &told) {
        Ok(done) => done,
        Err(failure) => return Err(Stopped::Failed(failure)),
    };
    let refused = match &told.order {
        Some(order) => {
            let (gate, bought) = (&asked.gate, &asked.bought);
            let (sales, pools) = (&order.sales, &asked.pools);
            check(run, gate, bought, STOCK, &pools[STOCK], &sales[STOCK])?;
            check(run, gate, bought, BOND, &pools[BOND], &sales[BOND])?;
            false
        }
        None => true,
    };
    Ok(Ran {
        done,
        refused,
        short: asked.short,
        fees: asked.fees,
    })
}
