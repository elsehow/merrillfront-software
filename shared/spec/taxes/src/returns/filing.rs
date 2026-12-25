//! Who files, and how (`Law/Returns.lean`).
use super::Input;
use crate::us::rates::Filing;
use crate::{contains, idx_of};

/// Whom a country files for: everyone it taxes (`Returns.filers`).
pub fn filers(input: &Input, us: bool) -> Vec<usize> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        let person = &input.people[p];
        let view = if us {
            person.us_view
        } else {
            person.canada_view
        };
        if view.taxes {
            out.push(p);
        }
        p += 1;
    }
    out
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
