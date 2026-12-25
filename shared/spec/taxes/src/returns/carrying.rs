//! What each person carries out of the year (`Returns.Stage.carriedOut`).
use super::{Input, UsReturn};
use crate::canada_year::{copy_carry, Assessed, Carry};
use crate::us::{self, copy_carried, in_category, Carried, Category, Losses, Moved, PerCategory};
use crate::{at, PerSource, Source};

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

/// What `p`'s Canadian return carries out, or what they carried in.
fn canada_out(of: &Option<Assessed>, carried: &Carry) -> Carry {
    match of {
        Some(r) => copy_carry(&r.carries),
        None => Carry {
            owing: 0,
            ..copy_carry(carried)
        },
    }
}

/// What everyone carries out (`carriedOut`).
pub fn all_carried_out(
    input: &Input,
    us_returns: &Vec<UsReturn>,
    canada: &Vec<Option<Assessed>>,
) -> Vec<super::Carry> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let carried = &input.people[p].carried;
        out.push(super::Carry {
            us: us::Carry {
                foreign: left(moved_of(us_returns, p), &carried.us.foreign),
                losses: losses_out(losses_of(us_returns, p), &carried.us.losses),
            },
            canada: canada_out(&canada[p], &carried.canada),
        });
        p += 1;
    }
    out
}
