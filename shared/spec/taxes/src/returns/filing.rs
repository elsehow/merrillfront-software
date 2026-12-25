//! Who files, and how (`Law/Returns.lean`).
use super::reading::Reported;
use super::Input;
use crate::us::Filing;

/// Whether a country files for `p`.
fn files(input: &Input, reports: &Vec<Reported>, us: bool, p: usize) -> bool {
    let person = &input.people[p];
    let y = &reports[p];
    let (view, gain) = if us {
        (person.us_view, y.us_gain)
    } else {
        (person.canada_view, y.canada_gain)
    };
    let member = person.facts.member && view.spouse.is_some();
    let other = us
        && (person.us_currency_gain != 0
            || person.us_currency_loss != 0
            || person.us_short_gain != 0
            || person.us_short_loss != 0);
    view.taxes && (0 < y.paid.len() || gain != 0 || member || other)
}

/// Whom a country files for (`Returns.filers`).
pub fn filers(input: &Input, reports: &Vec<Reported>, us: bool) -> Vec<usize> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        if files(input, reports, us, p) {
            out.push(p);
        }
        p += 1;
    }
    out
}

/// The place of `x` in `v`, or its length if it is not there (`List.idxOf`).
pub fn idx_of(v: &Vec<usize>, x: usize) -> usize {
    let mut i = 0;
    while i < v.len() {
        if v[i] == x {
            return i;
        }
        i += 1;
    }
    v.len()
}

/// Whether `x` is in `v`.
pub fn contains(v: &Vec<usize>, x: usize) -> bool {
    idx_of(v, x) < v.len()
}

/// A filer's spouse for the US, if they file too.
fn partner(input: &Input, filers: &Vec<usize>, q: usize) -> Option<usize> {
    match input.people[q].us_view.spouse {
        Some(s) => {
            if contains(filers, s) {
                Some(s)
            } else {
                None
            }
        }
        None => None,
    }
}

/// Whether `a` is `p`.
pub fn is(a: Option<usize>, p: usize) -> bool {
    match a {
        Some(q) => q == p,
        None => false,
    }
}

/// The return a filer is named on first, if there is one.
fn group(input: &Input, filers: &Vec<usize>, p: usize) -> Option<(Vec<usize>, Filing)> {
    let mut members = Vec::new();
    members.push(p);
    match partner(input, filers, p) {
        None => Some((members, Filing::Other)),
        Some(q) => {
            if input.joint && is(partner(input, filers, q), p) && q != p {
                if idx_of(filers, p) < idx_of(filers, q) {
                    members.push(q);
                    Some((members, Filing::Joint))
                } else {
                    None
                }
            } else {
                Some((members, Filing::Separate))
            }
        }
    }
}

/// The US's returns for the year (`Returns.usGroups`).
pub fn us_groups(input: &Input, filers: &Vec<usize>) -> Vec<(Vec<usize>, Filing)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < filers.len() {
        match group(input, filers, filers[i]) {
            None => {}
            Some(g) => out.push(g),
        }
        i += 1;
    }
    out
}

/// The first return with `p` on it.
pub fn group_of(groups: &Vec<(Vec<usize>, Filing)>, p: usize) -> Option<&(Vec<usize>, Filing)> {
    let mut i = 0;
    while i < groups.len() {
        if contains(&groups[i].0, p) {
            return Some(&groups[i]);
        }
        i += 1;
    }
    None
}
