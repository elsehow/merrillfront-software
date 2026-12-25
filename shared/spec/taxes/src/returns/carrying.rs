//! The Canadian returns, and what each person carries out of the year
//! (`Returns.Stage`, `caReturn` and `carriedOut`).
use super::gifts::gifts_out;
use super::reading::{distributions, paid_total, Of, Reported};
use super::treaty_stage::Member;
use super::{CanadaReturn, Carry, Input, UsReturn};
use crate::canada::{self, Return};
use crate::schedule::forward_year;
use crate::us::{copy_carried, in_category, Carried, Category, Losses, Moved, PerCategory};
use crate::{at, copy_list, sub, PerSource, Source};

/// One Canadian return (`caReturn`), everyone's in `filed`.
fn canada_return(
    input: &Input,
    reports: &Vec<Reported>,
    filed: &Vec<Return>,
    p: usize,
) -> CanadaReturn {
    let r = &input.canada_rates;
    let x = &filed[p];
    let (carried, moved) = forward_year(
        &input.people[p].carried.minimum,
        canada::carry_room(r, x),
        canada::additional_tax(r, x),
    );
    let (gifts, gifts_moved) = gifts_out(input, reports, filed, p);
    CanadaReturn {
        person: p,
        filed: *x,
        federal: canada::federal(r, x),
        provincial: canada::provincial(r, x),
        recovery: canada::recovery(r, x),
        contributions: canada::contributions(&r.payroll, x.income.employment, x.income.top_up),
        carried,
        moved,
        gifts,
        gifts_moved,
    }
}

/// Canada's returns (`caReturns`), of `filers`.
pub fn canada_returns(
    input: &Input,
    reports: &Vec<Reported>,
    all: &Vec<Member>,
    filers: &Vec<usize>,
) -> Vec<CanadaReturn> {
    let mut filed = Vec::new();
    let mut p = 0;
    while p < all.len() {
        filed.push(all[p].filed);
        p += 1;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < filers.len() {
        out.push(canada_return(input, reports, &filed, filers[i]));
        i += 1;
    }
    out
}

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

type AllMoved = PerCategory<PerSource<(Carried, Moved)>>;

/// What the US returns did with `p`'s carried tax, if they are on one.
fn moved_of(us_returns: &Vec<UsReturn>, p: usize) -> Option<&AllMoved> {
    let mut i = 0;
    while i < us_returns.len() {
        match entry_of(&us_returns[i].carried, p) {
            Some(x) => return Some(x),
            None => {}
        }
        i += 1;
    }
    None
}

/// The capital losses they carry out, if they are on one.
fn losses_of(us_returns: &Vec<UsReturn>, p: usize) -> Option<&Losses> {
    let mut i = 0;
    while i < us_returns.len() {
        match entry_of(&us_returns[i].losses, p) {
            Some(x) => return Some(x),
            None => {}
        }
        i += 1;
    }
    None
}

/// The first Canadian return of `p`.
pub fn canada_of(ca_returns: &Vec<CanadaReturn>, p: usize) -> Option<&CanadaReturn> {
    let mut i = 0;
    while i < ca_returns.len() {
        if ca_returns[i].person == p {
            return Some(&ca_returns[i]);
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
pub fn left(moved: Option<&AllMoved>, carried: &AllCarried) -> AllCarried {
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

/// What `p`'s Canadian return carries out, or what they carried in: the
/// minimum tax, the RRSP room, the capital losses and the gifts.
fn canada_out(
    input: &Input,
    of: Option<&CanadaReturn>,
    carried: &Carry,
) -> (Vec<u128>, u128, u128, Vec<u128>) {
    match of {
        Some(r) => {
            let x = &r.filed;
            let new = canada::new_room(input.canada_rates.rrsp_limit, x.income.employment, 0);
            (
                copy_list(&r.carried),
                sub(carried.rrsp_room, x.rrsp_deduction) + new,
                canada::losses_out(x),
                copy_list(&r.gifts),
            )
        }
        None => (
            copy_list(&carried.minimum),
            carried.rrsp_room,
            carried.canada_losses,
            copy_list(&carried.gifts),
        ),
    }
}

/// What `p` carries out (`carriedOut`).
fn carried_out(
    input: &Input,
    reports: &Vec<Reported>,
    us_returns: &Vec<UsReturn>,
    ca_returns: &Vec<CanadaReturn>,
    p: usize,
) -> Carry {
    let person = &input.people[p];
    let y = &reports[p];
    let w = &input.wrappers;
    let abroad = person.facts.status.resident_in_canada;
    let carried = &person.carried;
    let (minimum, rrsp_room, canada_losses, gifts) =
        canada_out(input, canada_of(ca_returns, p), carried);
    Carry {
        foreign: left(moved_of(us_returns, p), &carried.foreign),
        investment: distributions(w, &person.born, abroad, &carried.investment, &y.paid).1,
        minimum,
        rrsp_room,
        sponsor_wages: paid_total(w, &y.paid, Of::Sponsored),
        owing: 0,
        us_losses: losses_out(losses_of(us_returns, p), &carried.us_losses),
        canada_losses,
        gifts,
    }
}

/// Everyone's.
pub fn all_carried_out(
    input: &Input,
    reports: &Vec<Reported>,
    us_returns: &Vec<UsReturn>,
    ca_returns: &Vec<CanadaReturn>,
) -> Vec<Carry> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        out.push(carried_out(input, reports, us_returns, ca_returns, p));
        p += 1;
    }
    out
}
