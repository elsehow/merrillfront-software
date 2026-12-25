//! The US returns: each return's sales' losses applied to its members' credit
//! bases (`StockSales.allocate`), and each return's tax and credits
//! (`Returns.Stage`, from `weights` to `usReturn`).
use super::filing::contains;
use super::sales::MemberSales;
use super::treaty_stage::{totals_of, Member};
use super::{canadian_part, from_us_total, stock_reduction, Input, UsReturn};
use crate::schedule::share;
use crate::us::{
    self, add_sources, basket, carried_year, couple, in_category, limit_shares, Baskets, Carried,
    Category, Filing, Limit, Losses, Moved, PerCategory, Received, Relief, Totals, Year,
};
use crate::{at, min, nothing, sub, PerSource, Source};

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
    let first = canadian_part(admitted, ordinary, positive);
    (
        first,
        admitted - first,
        foreign_loss - same,
        domestic_loss - cut,
    )
}

/// The gains the sales of the members from the `i`th on source in each place.
fn gains_from(rows: &Vec<MemberSales>, members: &Vec<usize>, i: usize) -> PerSource<u128> {
    if i < members.len() {
        let r = &rows[members[i]].sourced;
        let mine = PerSource {
            us: r.domestic_gain,
            canada: r.canadian_gain,
            resourced: r.treaty_gain,
        };
        add_sources(&mine, &gains_from(rows, members, i + 1))
    } else {
        nothing()
    }
}

/// Their candidate losses, foreign and domestic.
fn losses_from(rows: &Vec<MemberSales>, members: &Vec<usize>, i: usize) -> (u128, u128) {
    if i < members.len() {
        let r = &rows[members[i]].sourced;
        let rest = losses_from(rows, members, i + 1);
        (r.foreign_loss + rest.0, r.domestic_loss + rest.1)
    } else {
        (0, 0)
    }
}

/// The bases without the members' gains.
fn stripped(rows: &Vec<MemberSales>, members: &Vec<usize>, basis: &Vec<Baskets>) -> Vec<Baskets> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < basis.len() {
        let mut b = basis[p];
        if contains(members, p) {
            let r = &rows[p].sourced;
            b.passive = PerSource {
                us: sub(b.passive.us, r.domestic_gain),
                canada: sub(b.passive.canada, r.canadian_gain),
                resourced: sub(b.passive.resourced, r.treaty_gain),
            };
        }
        out.push(b);
        p += 1;
    }
    out
}

/// The admitted gains `left`, put back in proportion to the gains of the
/// members from the `i`th on (`StockSales.restore`).
fn restore(
    rows: &Vec<MemberSales>,
    members: &Vec<usize>,
    i: usize,
    mut basis: Vec<Baskets>,
    left: PerSource<u128>,
) -> Vec<Baskets> {
    if i < members.len() {
        let p = members[i];
        let r = &rows[p].sourced;
        let all = gains_from(rows, members, i);
        let admit = PerSource {
            us: share(left.us, r.domestic_gain, all.us),
            canada: share(left.canada, r.canadian_gain, all.canada),
            resourced: share(left.resourced, r.treaty_gain, all.resourced),
        };
        let b = basis[p];
        basis[p] = PerCategory {
            passive: add_sources(&b.passive, &admit),
            general: b.general,
        };
        let left = PerSource {
            us: sub(left.us, admit.us),
            canada: sub(left.canada, admit.canada),
            resourced: sub(left.resourced, admit.resourced),
        };
        restore(rows, members, i + 1, basis, left)
    } else {
        basis
    }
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

/// `left` applied against the members' columns in proportion to them, in the
/// household's order, and what is left of it (`StockSales.reduceAcross`).
fn reduce_across(
    columns: Columns,
    members: &Vec<usize>,
    basis: &Vec<Baskets>,
    left: u128,
) -> (Vec<Baskets>, u128) {
    let mut total = 0;
    let mut p = 0;
    while p < basis.len() {
        if contains(members, p) {
            total += capacity(columns, &basis[p]);
        }
        p += 1;
    }
    let mut out = Vec::new();
    let mut left = left;
    let mut p = 0;
    while p < basis.len() {
        if contains(members, p) {
            let (b, l, t) = reduce_row(columns, &basis[p], left, total);
            out.push(b);
            left = l;
            total = t;
        } else {
            out.push(basis[p]);
        }
        p += 1;
    }
    (out, left)
}

/// The bases after a return's sales' losses (`StockSales.allocate`).
fn allocate(
    rows: &Vec<MemberSales>,
    g: &(Vec<usize>, Filing),
    basis: Vec<Baskets>,
) -> Vec<Baskets> {
    let members = &g.0;
    let (foreign_loss, domestic_loss) = losses_from(rows, members, 0);
    let candidates = foreign_loss + domestic_loss;
    if candidates == 0 {
        return basis;
    }
    let gross = gains_from(rows, members, 0);
    let gains = gross.canada + gross.resourced + gross.us;
    let used = min(candidates, gains + us::loss_limit(g.1));
    let foreign = share(used, foreign_loss, candidates);
    let domestic = sub(used, foreign);
    let net = sub(domestic, gross.us);
    let w = capital_weights(gross.canada, gross.resourced, foreign, net);
    let admitted = PerSource {
        us: sub(gross.us, domestic),
        canada: w.0,
        resourced: w.1,
    };
    let basis = restore(rows, members, 0, stripped(rows, members, &basis), admitted);
    let (basis, left) = reduce_across(Columns::Ordinary, members, &basis, w.2);
    let (basis, left) = reduce_across(Columns::Foreign, members, &basis, left);
    reduce_across(Columns::Domestic, members, &basis, left + w.3).0
}

/// Everyone's credit basis after the losses of each return (`weights`).
fn weights(rows: &Vec<MemberSales>, groups: &Vec<(Vec<usize>, Filing)>) -> Vec<Baskets> {
    let mut basis = Vec::new();
    let mut p = 0;
    while p < rows.len() {
        basis.push(rows[p].opening);
        p += 1;
    }
    let mut i = 0;
    while i < groups.len() {
        basis = allocate(rows, &groups[i], basis);
        i += 1;
    }
    basis
}

/// What a return reads of a member (`memberTotals`).
fn member_totals(m: &Member, r: &MemberSales, weights: Baskets) -> Totals {
    let long = PerSource {
        us: r.sourced.domestic_long,
        canada: r.sourced.canadian_long,
        resourced: r.sourced.treaty_long,
    };
    Totals {
        foreign: weights,
        preferred: PerCategory {
            passive: add_sources(&m.received.qualified, &long),
            general: nothing(),
        },
        foreign_loss: r.sourced.foreign_loss,
        own_gain: r.sourced.canadian_gain,
        ..m.totals
    }
}

/// Everyone's.
fn all_totals(
    members: &Vec<Member>,
    rows: &Vec<MemberSales>,
    groups: &Vec<(Vec<usize>, Filing)>,
) -> Vec<Totals> {
    let weights = weights(rows, groups);
    let mut out = Vec::new();
    let mut p = 0;
    while p < members.len() {
        out.push(member_totals(&members[p], &rows[p], weights[p]));
        p += 1;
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
fn year_in(row: &MemberSales, c: Category, s: Source, limit: u128) -> Year {
    let paid = match s {
        Source::Us => 0,
        Source::Canada => basket(&row.canada_paid, c, s) + basket(&row.canada_paid, c, Source::Us),
        Source::Resourced => basket(&row.canada_paid, c, s),
    };
    Year {
        limit,
        paid,
        relief: Relief::Credit,
    }
}

/// What `p` carries in a category from a source.
fn carried_in(input: &Input, p: usize, c: Category, s: Source) -> &Carried {
    at(in_category(&input.people[p].carried.foreign, c), s)
}

/// What the year does with the carried tax of the first or the second of a
/// return's members in a category from a source (`Returns.carriedOn`).
fn moved_in(
    input: &Input,
    rows: &Vec<MemberSales>,
    each: &Vec<Totals>,
    members: &Vec<usize>,
    limits: &Baskets,
    first: bool,
    c: Category,
    s: Source,
) -> (Carried, Moved) {
    let a = members[0];
    let limit = basket(limits, c, s);
    if members.len() == 1 {
        return carried_year(carried_in(input, a, c, s), &year_in(&rows[a], c, s, limit));
    }
    let b = members[1];
    let shares = limit_shares(
        limit,
        basket(&each[a].foreign, c, s),
        basket(&each[b].foreign, c, s),
    );
    let (left, moved) = couple(
        carried_in(input, a, c, s),
        carried_in(input, b, c, s),
        &year_in(&rows[a], c, s, shares.0),
        &year_in(&rows[b], c, s, shares.1),
        true,
        input.joint_before,
    );
    if first {
        (left.0, moved.0)
    } else {
        (left.1, moved.1)
    }
}

type AllMoved = PerCategory<PerSource<(Carried, Moved)>>;

fn moved_all(
    input: &Input,
    rows: &Vec<MemberSales>,
    each: &Vec<Totals>,
    members: &Vec<usize>,
    limits: &Baskets,
    first: bool,
) -> AllMoved {
    PerCategory {
        passive: PerSource {
            us: moved_in(
                input,
                rows,
                each,
                members,
                limits,
                first,
                Category::Passive,
                Source::Us,
            ),
            canada: moved_in(
                input,
                rows,
                each,
                members,
                limits,
                first,
                Category::Passive,
                Source::Canada,
            ),
            resourced: moved_in(
                input,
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
                input,
                rows,
                each,
                members,
                limits,
                first,
                Category::General,
                Source::Us,
            ),
            canada: moved_in(
                input,
                rows,
                each,
                members,
                limits,
                first,
                Category::General,
                Source::Canada,
            ),
            resourced: moved_in(
                input,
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

/// What the year does with each member's carried tax (`Returns.carriedOn`).
fn carried_on(
    input: &Input,
    rows: &Vec<MemberSales>,
    each: &Vec<Totals>,
    members: &Vec<usize>,
    limits: &Baskets,
) -> Vec<(usize, AllMoved)> {
    let mut out = Vec::new();
    out.push((
        members[0],
        moved_all(input, rows, each, members, limits, true),
    ));
    if members.len() == 2 {
        out.push((
            members[1],
            moved_all(input, rows, each, members, limits, false),
        ));
    }
    out
}

/// The foreign tax a return credits in a category from a source: Canada's on
/// each member's income, and each member's carried tax absorbed.
fn paid_in(
    rows: &Vec<MemberSales>,
    members: &Vec<usize>,
    carried: &Vec<(usize, AllMoved)>,
    c: Category,
    s: Source,
) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < members.len() {
        sum += basket(&rows[members[i]].canada_paid, c, s);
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
    rows: &Vec<MemberSales>,
    members: &Vec<usize>,
    carried: &Vec<(usize, AllMoved)>,
    c: Category,
) -> PerSource<u128> {
    PerSource {
        us: paid_in(rows, members, carried, c, Source::Us),
        canada: paid_in(rows, members, carried, c, Source::Canada),
        resourced: paid_in(rows, members, carried, c, Source::Resourced),
    }
}

/// The treaty's credit on the members' income.
fn treaty_credit(rows: &Vec<MemberSales>, members: &Vec<usize>) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < members.len() {
        sum += from_us_total(&rows[members[i]].treaty);
        i += 1;
    }
    sum
}

/// What each member carries out of the capital losses `out` the return
/// carries out (`Returns.lossesOn`).
fn losses_on(members: &Vec<usize>, out: &Losses, each: &Vec<Totals>) -> Vec<(usize, Losses)> {
    let mut v = Vec::new();
    if members.len() == 1 {
        v.push((members[0], *out));
    } else {
        let (a, b) = us::split(out, &each[members[0]].capital, &each[members[1]].capital);
        v.push((members[0], a));
        v.push((members[1], b));
    }
    v
}

fn copy_received(m: &Received) -> Received {
    let mut distributions = Vec::new();
    let mut i = 0;
    while i < m.distributions.len() {
        distributions.push(m.distributions[i]);
        i += 1;
    }
    Received {
        distributions,
        ..*m
    }
}

/// Each member's year, and the members.
fn years(all: &Vec<Member>, members: &Vec<usize>) -> (Vec<(usize, Received)>, Vec<usize>) {
    let mut years = Vec::new();
    let mut names = Vec::new();
    let mut i = 0;
    while i < members.len() {
        let m = members[i];
        years.push((m, copy_received(&all[m].received)));
        names.push(m);
        i += 1;
    }
    (years, names)
}

/// One US return (`usReturn`), of one member or two.
fn us_return(
    input: &Input,
    all: &Vec<Member>,
    rows: &Vec<MemberSales>,
    each: &Vec<Totals>,
    g: &(Vec<usize>, Filing),
) -> UsReturn {
    let (members, filing) = (&g.0, g.1);
    assert!(1 <= members.len() && members.len() <= 2);
    let y = &input.us_figures;
    let t = totals_of(each, members, 0);
    let regular = us::regular_tax(y, filing, &t);
    let l = us::limit(y, filing, &t);
    let limits = PerCategory {
        passive: basket_limits(regular, &l, Category::Passive),
        general: basket_limits(regular, &l, Category::General),
    };
    let carried = carried_on(input, rows, each, members, &limits);
    let paid = PerCategory {
        passive: paid_sources(rows, members, &carried, Category::Passive),
        general: paid_sources(rows, members, &carried, Category::General),
    };
    let (years, names) = years(all, members);
    UsReturn {
        members: names,
        filing,
        years,
        owed: us::owed(y, filing, &t, &paid, treaty_credit(rows, members)),
        agi: us::agi(filing, &t),
        carried,
        losses: losses_on(members, &us::losses_out(y, filing, &t), each),
    }
}

/// The US's returns (`usReturns`).
pub fn us_returns(
    input: &Input,
    all: &Vec<Member>,
    rows: &Vec<MemberSales>,
    groups: &Vec<(Vec<usize>, Filing)>,
) -> Vec<UsReturn> {
    let each = all_totals(all, rows, groups);
    let mut out = Vec::new();
    let mut i = 0;
    while i < groups.len() {
        out.push(us_return(input, all, rows, &each, &groups[i]));
        i += 1;
    }
    out
}
