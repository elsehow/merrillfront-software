//! A US return for a year (`Law/US/Year.lean`), and its sales' losses in the
//! limit on its credit (`Law/US/StockSales.lean`).
use crate::schedule::{by_kind, share};
use crate::us::{
    self, add_sources, basket, carried_year, copy_carried, couple, foreign_in, in_category,
    limit_shares, sale_at_home, Baskets, Carried, Category, Figures, Filing, Limit, Losses, Moved,
    Owed, PerCategory, Received, Totals, Year,
};
use crate::{all_at, at, min, nothing, pick, sub, Income, PerKind, PerSource, Source};

/// What one person carries from year to year in the US (`US.Carry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carry {
    pub foreign: PerCategory<PerSource<Carried>>,
    pub losses: Losses,
}

fn none_from() -> Carried {
    Carried {
        left: crate::zeros(10),
        room: 0,
    }
}

/// No unused foreign tax carried from any source.
fn none_carried() -> PerSource<Carried> {
    PerSource {
        us: none_from(),
        canada: none_from(),
        resourced: none_from(),
    }
}

/// Nothing carried (`US.Carry.none`).
pub fn carry_none() -> Carry {
    Carry {
        foreign: PerCategory {
            passive: none_carried(),
            general: none_carried(),
        },
        losses: Losses { short: 0, long: 0 },
    }
}

/// One person's year as the US reads it (`US.Member`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub received: Received,
    pub foreign: PerCategory<PerSource<Carried>>,
}

type AllMoved = PerCategory<PerSource<(Carried, Moved)>>;

/// A US return for the year (`US.Assessed`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assessed {
    pub members: Vec<usize>,
    pub filing: Filing,
    pub owed: Owed,
    pub agi: u128,
    pub carried: Vec<(usize, AllMoved)>,
    pub losses: Vec<(usize, Losses)>,
}

/// What the return owes for the year (`Assessed.due`).
pub fn due(r: &Assessed) -> u128 {
    us::owed_total(&r.owed)
}

/// What it refunds of the year before's tax (`Assessed.refund`).
pub fn refund(r: &Assessed) -> u128 {
    let c = &r.carried;
    let mut sum = 0;
    let mut i = 0;
    while i < c.len() {
        let x = &c[i].1;
        sum += x.passive.canada.1.back
            + (x.passive.resourced.1.back
                + (x.general.canada.1.back + (x.general.resourced.1.back + 0)));
        i += 1;
    }
    sum
}

// Before any credit

/// What a US return counts of a year's income arising in the US, but for
/// gains (`Received.inUS`).
fn in_us(m: &Received) -> PerKind<u128> {
    let i = &m.income;
    PerKind {
        wages: i.wages.us,
        interest: i.interest.us,
        dividends: i.dividends.us,
        gains: 0,
        pensions: i.pensions.us + us::count(&m.distributions, us::Counts::At(Source::Us)),
        benefits: i.benefits.us,
    }
}

/// The US tax a person's income of each kind arising in the US bears, before
/// any credit, on a return whose members' totals are `members`
/// (`US.homeTax`).
pub fn home_tax(y: &Figures, filing: Filing, members: &Vec<Totals>, m: &Received) -> PerKind<u128> {
    let t = us::total(members, 0);
    let gross = sub(us::gross(filing, &t), us::absorbed(&t.capital));
    by_kind(us::regular_tax(y, filing, &t), &in_us(m), gross)
}

// Gains and losses, by where they arise

/// A person's gains and losses by where they arise (`StockSales.Sourced`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sourced {
    pub gain: PerSource<u128>,
    pub long: PerSource<u128>,
    pub foreign_loss: u128,
    pub domestic_loss: u128,
}

/// A member's year with their gains where they arise: `Member.sourced`,
/// `Member.opening` and `Member.taxed`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placed {
    pub sourced: Sourced,
    pub opening: Baskets,
    pub taxed: Baskets,
}

/// Where a person's gains of the year arise (`Member.gainsArise`).
pub fn gains_arise(abroad: bool, gains: u128, paid: u128) -> Source {
    if sale_at_home(true, abroad, gains, paid) {
        if abroad {
            Source::Resourced
        } else {
            Source::Us
        }
    } else {
        Source::Canada
    }
}

/// A category's from each source.
fn foreign_sources(x: &Income, c: Category) -> PerSource<u128> {
    PerSource {
        us: foreign_in(x, c, Source::Us),
        canada: foreign_in(x, c, Source::Canada),
        resourced: foreign_in(x, c, Source::Resourced),
    }
}

/// The foreign tax in each separate limitation (`Member.taxed`).
fn taxed(paid: &Income, arise: Source) -> Baskets {
    let x = Income {
        gains: all_at(paid.gains.canada, arise),
        ..*paid
    };
    PerCategory {
        passive: foreign_sources(&x, Category::Passive),
        general: foreign_sources(&x, Category::General),
    }
}

/// `Member.sourced`.
fn sourced(m: &Received, gains: u128, arise: Source) -> Sourced {
    let loss = m.loss + m.short_loss + m.carried.short + m.carried.long;
    Sourced {
        gain: all_at(gains, arise),
        long: all_at(m.income.gains.us, arise),
        foreign_loss: if m.abroad { loss } else { 0 },
        domestic_loss: if m.abroad { 0 } else { loss },
    }
}

/// `Member.opening`, of the income `foreign` with the gains in the US.
fn opening(foreign: &Baskets, gains: u128, placed: &PerSource<u128>) -> Baskets {
    PerCategory {
        passive: PerSource {
            us: sub(foreign.passive.us, gains) + placed.us,
            canada: foreign.passive.canada + placed.canada,
            resourced: foreign.passive.resourced + placed.resourced,
        },
        general: foreign.general,
    }
}

fn placed(m: &Received, paid: &Income) -> Placed {
    let gains = m.income.gains.us + m.short_gain;
    let arise = gains_arise(m.abroad, gains, paid.gains.canada);
    let sourced = sourced(m, gains, arise);
    Placed {
        opening: opening(&us::member_totals(m).foreign, gains, &sourced.gain),
        taxed: taxed(paid, arise),
        sourced,
    }
}

// A return's sales together (`Law/US/StockSales.lean`)

/// §1.904(b)-1(a)(1). Only an excess of net foreign gain over worldwide
/// net gain reduces positive categories. Domestic loss is already net.
pub fn stock_reduction(gains: u128, foreign_loss: u128, domestic_loss: u128) -> u128 {
    min(sub(gains, foreign_loss), domestic_loss)
}

/// Positive capital weights and unused losses in each category after
/// the capital gain limitation. Losses supplied here are allowable now.
/// The residual cent goes to the treaty category (`StockSales.capitalWeights`).
pub fn capital_weights(
    canada: u128,
    treaty: u128,
    foreign_loss: u128,
    domestic_loss: u128,
) -> (u128, u128, u128, u128) {
    let same = min(foreign_loss, canada);
    let ordinary = canada - same;
    let positive = ordinary + treaty;
    let cut = stock_reduction(canada + treaty, foreign_loss, domestic_loss);
    let admitted = positive - cut;
    let first = share(admitted, ordinary, positive);
    (
        first,
        admitted - first,
        foreign_loss - same,
        domestic_loss - cut,
    )
}

/// The gains of the members from the `i`th on, by where they arise.
fn gains_from(members: &Vec<Placed>, i: usize) -> PerSource<u128> {
    if i < members.len() {
        add_sources(&members[i].sourced.gain, &gains_from(members, i + 1))
    } else {
        nothing()
    }
}

/// Their candidate losses, foreign and domestic.
fn losses_from(members: &Vec<Placed>, i: usize) -> (u128, u128) {
    if i < members.len() {
        let r = &members[i].sourced;
        let rest = losses_from(members, i + 1);
        (r.foreign_loss + rest.0, r.domestic_loss + rest.1)
    } else {
        (0, 0)
    }
}

/// The members' bases with the admitted gains `left` in place of theirs
/// (`StockSales.restore`).
fn restore(members: &Vec<Placed>, mut left: PerSource<u128>) -> Vec<Baskets> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        let b = members[i].opening;
        let mine = members[i].sourced.gain;
        let all = gains_from(members, i);
        let admit = PerSource {
            us: share(left.us, mine.us, all.us),
            canada: share(left.canada, mine.canada, all.canada),
            resourced: share(left.resourced, mine.resourced, all.resourced),
        };
        out.push(PerCategory {
            passive: PerSource {
                us: sub(b.passive.us, mine.us) + admit.us,
                canada: sub(b.passive.canada, mine.canada) + admit.canada,
                resourced: sub(b.passive.resourced, mine.resourced) + admit.resourced,
            },
            general: b.general,
        });
        left = PerSource {
            us: sub(left.us, admit.us),
            canada: sub(left.canada, admit.canada),
            resourced: sub(left.resourced, admit.resourced),
        };
        i += 1;
    }
    out
}

/// The columns of the bases §904(f)(5) applies a loss against, in its order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Columns {
    /// The ordinary Canadian passive income.
    Ordinary,
    /// The other foreign income.
    Foreign,
    /// US income.
    Domestic,
}

/// What a basis holds in the columns (`StockSales.capacity`).
fn capacity(columns: Columns, b: &Baskets) -> u128 {
    match columns {
        Columns::Ordinary => b.passive.canada,
        Columns::Foreign => b.passive.resourced + b.general.canada + b.general.resourced,
        Columns::Domestic => b.passive.us + b.general.us,
    }
}

/// One balance's share of a reduction (`StockSales.reduceBalance`).
fn reduce(cell: u128, left: u128, total: u128) -> (u128, u128, u128) {
    let take = share(min(left, total), cell, total);
    (sub(cell, take), sub(left, take), sub(total, cell))
}

/// One basis's (`StockSales.reduceRow`).
fn reduce_row(columns: Columns, b: &Baskets, left: u128, total: u128) -> (Baskets, u128, u128) {
    let mut b = *b;
    match columns {
        Columns::Ordinary => {
            let (cell, left, total) = reduce(b.passive.canada, left, total);
            b.passive.canada = cell;
            (b, left, total)
        }
        Columns::Foreign => {
            let (cell, left, total) = reduce(b.passive.resourced, left, total);
            b.passive.resourced = cell;
            let (cell, left, total) = reduce(b.general.canada, left, total);
            b.general.canada = cell;
            let (cell, left, total) = reduce(b.general.resourced, left, total);
            b.general.resourced = cell;
            (b, left, total)
        }
        Columns::Domestic => {
            let (cell, left, total) = reduce(b.passive.us, left, total);
            b.passive.us = cell;
            let (cell, left, total) = reduce(b.general.us, left, total);
            b.general.us = cell;
            (b, left, total)
        }
    }
}

/// What the bases from the `i`th on hold in the columns.
fn capacity_from(columns: Columns, basis: &Vec<Baskets>, i: usize) -> u128 {
    if i < basis.len() {
        capacity(columns, &basis[i]) + capacity_from(columns, basis, i + 1)
    } else {
        0
    }
}

/// `left` applied against the members' columns in proportion to them, and
/// what is left of it (`StockSales.reduceAcross`).
fn reduce_across(columns: Columns, basis: &Vec<Baskets>, mut left: u128) -> (Vec<Baskets>, u128) {
    let mut out = Vec::new();
    let mut i = 0;
    while i < basis.len() {
        let total = capacity_from(columns, basis, i);
        let row = reduce_row(columns, &basis[i], left, total);
        out.push(row.0);
        left = row.1;
        i += 1;
    }
    (out, left)
}

/// The members' bases after their sales' losses (`StockSales.allocate`).
fn allocate(filing: Filing, members: &Vec<Placed>) -> Vec<Baskets> {
    let (foreign_loss, domestic_loss) = losses_from(members, 0);
    let candidates = foreign_loss + domestic_loss;
    let gross = gains_from(members, 0);
    let gains = gross.canada + gross.resourced + gross.us;
    let used = min(candidates, gains + us::loss_limit(filing));
    let foreign = share(used, foreign_loss, candidates);
    let domestic = sub(used, foreign);
    let net = sub(domestic, gross.us);
    let w = capital_weights(gross.canada, gross.resourced, foreign, net);
    let admitted = PerSource {
        us: sub(gross.us, domestic),
        canada: w.0,
        resourced: w.1,
    };
    let (basis, left) = reduce_across(Columns::Ordinary, &restore(members, admitted), w.2);
    let (basis, left) = reduce_across(Columns::Foreign, &basis, left);
    reduce_across(Columns::Domestic, &basis, left + w.3).0
}

// A return

/// What a return reads of a member, with their basis (`Member.totals`).
fn totals(m: &Received, sales: &Sourced, basis: Baskets) -> Totals {
    Totals {
        foreign: basis,
        preferred: PerCategory {
            passive: add_sources(&m.qualified, &sales.long),
            general: nothing(),
        },
        foreign_loss: sales.foreign_loss,
        own_gain: sales.gain.canada,
        ..us::member_totals(m)
    }
}

/// Of each member (`Assessed.each`).
fn each(of: &Vec<Member>, members: &Vec<usize>, rows: &Vec<Placed>, filing: Filing) -> Vec<Totals> {
    let basis = allocate(filing, rows);
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        out.push(totals(&of[members[i]].received, &rows[i].sourced, basis[i]));
        i += 1;
    }
    out
}

/// Each member's year with their gains where they arise.
fn all_placed(of: &Vec<Member>, members: &Vec<usize>, paid: &Vec<Income>) -> Vec<Placed> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        let p = members[i];
        out.push(placed(&of[p].received, &paid[p]));
        i += 1;
    }
    out
}

/// The limit on each source's income in a category (`US.basketLimit`).
fn basket_limits(regular: u128, l: &Limit, c: Category) -> PerSource<u128> {
    PerSource {
        us: 0,
        canada: share(regular, basket(&l.income, c, Source::Canada), l.whole),
        resourced: share(regular, basket(&l.income, c, Source::Resourced), l.whole),
    }
}

/// The foreign tax paid on a member's income in a category from a source,
/// their US income's among Canada's, within `limit`.
fn year_in(row: &Placed, c: Category, s: Source, limit: u128) -> Year {
    let paid = match s {
        Source::Us => 0,
        Source::Canada => basket(&row.taxed, c, s) + basket(&row.taxed, c, Source::Us),
        Source::Resourced => basket(&row.taxed, c, s),
    };
    Year { limit, paid }
}

/// What `p` carries in a category from a source.
fn carried_in(of: &Vec<Member>, p: usize, c: Category, s: Source) -> &Carried {
    at(in_category(&of[p].foreign, c), s)
}

/// What the year does with the carried tax of the first or the second of a
/// return's members in a category from a source (`Assessed.carriedOn`).
fn moved_in(
    of: &Vec<Member>,
    rows: &Vec<Placed>,
    each: &Vec<Totals>,
    members: &Vec<usize>,
    limits: &Baskets,
    first: bool,
    c: Category,
    s: Source,
) -> (Carried, Moved) {
    let a = carried_in(of, members[0], c, s);
    let limit = basket(limits, c, s);
    if members.len() == 1 {
        return carried_year(a, &year_in(&rows[0], c, s, limit));
    }
    let shares = limit_shares(
        limit,
        basket(&each[0].foreign, c, s),
        basket(&each[1].foreign, c, s),
    );
    let (left, moved) = couple(
        a,
        carried_in(of, members[1], c, s),
        &year_in(&rows[0], c, s, shares.0),
        &year_in(&rows[1], c, s, shares.1),
    );
    if first {
        (left.0, moved.0)
    } else {
        (left.1, moved.1)
    }
}

fn moved_all(
    of: &Vec<Member>,
    rows: &Vec<Placed>,
    each: &Vec<Totals>,
    members: &Vec<usize>,
    limits: &Baskets,
    first: bool,
) -> AllMoved {
    PerCategory {
        passive: PerSource {
            us: moved_in(
                of,
                rows,
                each,
                members,
                limits,
                first,
                Category::Passive,
                Source::Us,
            ),
            canada: moved_in(
                of,
                rows,
                each,
                members,
                limits,
                first,
                Category::Passive,
                Source::Canada,
            ),
            resourced: moved_in(
                of,
                rows,
                each,
                members,
                limits,
                first,
                Category::Passive,
                Source::Resourced,
            ),
        },
        general: PerSource {
            us: moved_in(
                of,
                rows,
                each,
                members,
                limits,
                first,
                Category::General,
                Source::Us,
            ),
            canada: moved_in(
                of,
                rows,
                each,
                members,
                limits,
                first,
                Category::General,
                Source::Canada,
            ),
            resourced: moved_in(
                of,
                rows,
                each,
                members,
                limits,
                first,
                Category::General,
                Source::Resourced,
            ),
        },
    }
}

/// What the year does with each member's carried tax (`Assessed.carriedOn`).
fn carried_on(
    of: &Vec<Member>,
    rows: &Vec<Placed>,
    each: &Vec<Totals>,
    members: &Vec<usize>,
    limits: &Baskets,
) -> Vec<(usize, AllMoved)> {
    let mut out = Vec::new();
    out.push((members[0], moved_all(of, rows, each, members, limits, true)));
    if members.len() == 2 {
        out.push((
            members[1],
            moved_all(of, rows, each, members, limits, false),
        ));
    }
    out
}

/// The foreign tax a return credits in a category from a source: Canada's on
/// each member's income, and each member's carried tax absorbed.
fn paid_in(rows: &Vec<Placed>, carried: &Vec<(usize, AllMoved)>, c: Category, s: Source) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rows.len() {
        sum += basket(&rows[i].taxed, c, s);
        i += 1;
    }
    let mut i = 0;
    while i < carried.len() {
        sum += at(in_category(&carried[i].1, c), s).1.absorbed;
        i += 1;
    }
    sum
}

fn paid_sources(
    rows: &Vec<Placed>,
    carried: &Vec<(usize, AllMoved)>,
    c: Category,
) -> PerSource<u128> {
    PerSource {
        us: paid_in(rows, carried, c, Source::Us),
        canada: paid_in(rows, carried, c, Source::Canada),
        resourced: paid_in(rows, carried, c, Source::Resourced),
    }
}

/// What each member carries out of the capital losses `out` the return
/// carries out (`Assessed.lossesOn`).
fn losses_on(members: &Vec<usize>, out: &Losses, each: &Vec<Totals>) -> Vec<(usize, Losses)> {
    let mut v = Vec::new();
    if members.len() == 1 {
        v.push((members[0], *out));
    } else {
        let (a, b) = us::split(out, &each[0].capital, &each[1].capital);
        v.push((members[0], a));
        v.push((members[1], b));
    }
    v
}

/// The members, again.
fn names(members: &Vec<usize>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        out.push(members[i]);
        i += 1;
    }
    out
}

/// A US return for the year (`US.assess`), of one member or two: their years
/// `of`, the foreign tax they `paid` and what a `treaty` has it credit them
/// besides, by person.
pub fn assess(
    y: &Figures,
    filing: Filing,
    members: &Vec<usize>,
    of: &Vec<Member>,
    paid: &Vec<Income>,
    treaty: &Vec<u128>,
) -> Assessed {
    assert!(1 <= members.len() && members.len() <= 2);
    let rows = all_placed(of, members, paid);
    let each = each(of, members, &rows, filing);
    let t = us::total(&each, 0);
    let regular = us::regular_tax(y, filing, &t);
    let l = us::limit(y, filing, &t);
    let limits = PerCategory {
        passive: basket_limits(regular, &l, Category::Passive),
        general: basket_limits(regular, &l, Category::General),
    };
    let carried = carried_on(of, &rows, &each, members, &limits);
    let credited = PerCategory {
        passive: paid_sources(&rows, &carried, Category::Passive),
        general: paid_sources(&rows, &carried, Category::General),
    };
    let treaty = crate::list_sum(&pick(treaty, members), 0);
    Assessed {
        members: names(members),
        filing,
        owed: us::owed(y, filing, &t, &credited, treaty),
        agi: us::agi(filing, &t),
        carried,
        losses: losses_on(members, &us::losses_out(y, filing, &t), &each),
    }
}

// What someone carries out of the year

/// What the first entry of a list by person says of `p`.
fn entry_of<T>(c: &Vec<(usize, T)>, p: usize) -> Option<&T> {
    let mut i = 0;
    while i < c.len() {
        if c[i].0 == p {
            return Some(&c[i].1);
        }
        i += 1;
    }
    None
}

/// What the US returns did with `p`'s carried tax, if they are on one.
fn moved_of(returns: &Vec<Assessed>, p: usize) -> Option<&AllMoved> {
    let mut i = 0;
    while i < returns.len() {
        match entry_of(&returns[i].carried, p) {
            Some(x) => return Some(x),
            None => {}
        }
        i += 1;
    }
    None
}

/// The capital losses they carry out, if they are on one.
fn losses_of(returns: &Vec<Assessed>, p: usize) -> Option<&Losses> {
    let mut i = 0;
    while i < returns.len() {
        match entry_of(&returns[i].losses, p) {
            Some(x) => return Some(x),
            None => {}
        }
        i += 1;
    }
    None
}

type AllCarried = PerCategory<PerSource<Carried>>;

/// What is carried of a category's tax from a source: what the year left of
/// it, or what was carried in.
fn left_in(moved: Option<&AllMoved>, carried: &AllCarried, c: Category, s: Source) -> Carried {
    match moved {
        Some(x) => copy_carried(&at(in_category(x, c), s).0),
        None => copy_carried(at(in_category(carried, c), s)),
    }
}

/// All of it.
fn left(moved: Option<&AllMoved>, carried: &AllCarried) -> AllCarried {
    PerCategory {
        passive: PerSource {
            us: left_in(moved, carried, Category::Passive, Source::Us),
            canada: left_in(moved, carried, Category::Passive, Source::Canada),
            resourced: left_in(moved, carried, Category::Passive, Source::Resourced),
        },
        general: PerSource {
            us: left_in(moved, carried, Category::General, Source::Us),
            canada: left_in(moved, carried, Category::General, Source::Canada),
            resourced: left_in(moved, carried, Category::General, Source::Resourced),
        },
    }
}

/// The capital losses `p` carries out: a US return's, or what they carried in.
fn losses_out(of: Option<&Losses>, carried: &Losses) -> Losses {
    match of {
        Some(x) => *x,
        None => *carried,
    }
}

/// What `p` carries out of the year, or what they carried in, if they are on
/// no return (`US.carries`).
pub fn carries(returns: &Vec<Assessed>, p: usize, carried: &Carry) -> Carry {
    Carry {
        foreign: left(moved_of(returns, p), &carried.foreign),
        losses: losses_out(losses_of(returns, p), &carried.losses),
    }
}
