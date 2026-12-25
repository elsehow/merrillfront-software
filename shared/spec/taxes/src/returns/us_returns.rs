//! The US returns: each return's sales' losses applied to its members' credit
//! bases (`StockSales.allocate`), and each return's tax and credits
//! (`Returns.Stage`, from `each` to `usReturn`).
use super::filing::pick;
use super::sales::{MemberSales, Sources};
use super::treaty_stage::Member;
use super::{canadian_part, from_us_total, stock_reduction, Input, UsReturn};
use crate::schedule::share;
use crate::us::{
    self, add_sources, basket, carried_year, couple, in_category, limit_shares, Baskets, Carried,
    Category, Filing, Limit, Losses, Moved, PerCategory, Totals, Year,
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

/// The gains a member's sales source in each place (`Sourced.gainAt`).
fn gains(r: &Sources) -> PerSource<u128> {
    PerSource {
        us: r.domestic_gain,
        canada: r.canadian_gain,
        resourced: r.treaty_gain,
    }
}

/// Those of the members from the `i`th on.
fn gains_from(members: &Vec<MemberSales>, i: usize) -> PerSource<u128> {
    if i < members.len() {
        add_sources(&gains(&members[i].sourced), &gains_from(members, i + 1))
    } else {
        nothing()
    }
}

/// Their candidate losses, foreign and domestic.
fn losses_from(members: &Vec<MemberSales>, i: usize) -> (u128, u128) {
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
fn restore(members: &Vec<MemberSales>, mut left: PerSource<u128>) -> Vec<Baskets> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        let b = members[i].opening;
        let mine = gains(&members[i].sourced);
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
fn allocate(filing: Filing, members: &Vec<MemberSales>) -> Vec<Baskets> {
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

/// What a return reads of a member, with their basis (`Returns.Stage.each`).
fn member_totals(m: &Member, r: &MemberSales, basis: Baskets) -> Totals {
    let long = PerSource {
        us: r.sourced.domestic_long,
        canada: r.sourced.canadian_long,
        resourced: r.sourced.treaty_long,
    };
    Totals {
        foreign: basis,
        preferred: PerCategory {
            passive: add_sources(&m.received.qualified, &long),
            general: nothing(),
        },
        foreign_loss: r.sourced.foreign_loss,
        own_gain: r.sourced.canadian_gain,
        ..m.totals
    }
}

/// Of each member (`Returns.Stage.each`).
fn each(
    all: &Vec<Member>,
    members: &Vec<usize>,
    rows: &Vec<MemberSales>,
    filing: Filing,
) -> Vec<Totals> {
    let basis = allocate(filing, rows);
    let mut out = Vec::new();
    let mut i = 0;
    while i < members.len() {
        out.push(member_totals(&all[members[i]], &rows[i], basis[i]));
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
fn year_in(row: &MemberSales, c: Category, s: Source, limit: u128) -> Year {
    let paid = match s {
        Source::Us => 0,
        Source::Canada => basket(&row.canada_paid, c, s) + basket(&row.canada_paid, c, Source::Us),
        Source::Resourced => basket(&row.canada_paid, c, s),
    };
    Year { limit, paid }
}

/// What `p` carries in a category from a source.
fn carried_in(input: &Input, p: usize, c: Category, s: Source) -> &Carried {
    at(in_category(&input.people[p].carried.us.foreign, c), s)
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
    let a = carried_in(input, members[0], c, s);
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
        carried_in(input, members[1], c, s),
        &year_in(&rows[0], c, s, shares.0),
        &year_in(&rows[1], c, s, shares.1),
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
    carried: &Vec<(usize, AllMoved)>,
    c: Category,
    s: Source,
) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rows.len() {
        sum += basket(&rows[i].canada_paid, c, s);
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
    carried: &Vec<(usize, AllMoved)>,
    c: Category,
) -> PerSource<u128> {
    PerSource {
        us: paid_in(rows, carried, c, Source::Us),
        canada: paid_in(rows, carried, c, Source::Canada),
        resourced: paid_in(rows, carried, c, Source::Resourced),
    }
}

/// The treaty's credit on the members' income.
fn treaty_credit(rows: &Vec<MemberSales>) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < rows.len() {
        sum += from_us_total(&rows[i].treaty);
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

/// One US return (`usReturn`), of one member or two.
fn us_return(
    input: &Input,
    all: &Vec<Member>,
    rows: &Vec<MemberSales>,
    g: &(Vec<usize>, Filing),
) -> UsReturn {
    let (members, filing) = (&g.0, g.1);
    assert!(1 <= members.len() && members.len() <= 2);
    let y = &input.us_figures;
    let rows = pick(rows, members);
    let each = each(all, members, &rows, filing);
    let t = us::total(&each, 0);
    let regular = us::regular_tax(y, filing, &t);
    let l = us::limit(y, filing, &t);
    let limits = PerCategory {
        passive: basket_limits(regular, &l, Category::Passive),
        general: basket_limits(regular, &l, Category::General),
    };
    let carried = carried_on(input, &rows, &each, members, &limits);
    let paid = PerCategory {
        passive: paid_sources(&rows, &carried, Category::Passive),
        general: paid_sources(&rows, &carried, Category::General),
    };
    UsReturn {
        members: names(members),
        filing,
        owed: us::owed(y, filing, &t, &paid, treaty_credit(&rows)),
        agi: us::agi(filing, &t),
        carried,
        losses: losses_on(members, &us::losses_out(y, filing, &t), &each),
    }
}

/// The US's returns (`usReturns`).
pub fn us_returns(
    input: &Input,
    all: &Vec<Member>,
    rows: &Vec<MemberSales>,
    groups: &Vec<(Vec<usize>, Filing)>,
) -> Vec<UsReturn> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < groups.len() {
        out.push(us_return(input, all, rows, &groups[i]));
        i += 1;
    }
    out
}
