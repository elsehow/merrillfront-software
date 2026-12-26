//! Who files, and how (`Law/Returns.lean`).
use super::Input;
use crate::us::rates::Filing;

/// Whether `a` is `p`.
pub fn is(a: Option<usize>, p: usize) -> bool {
    match a {
        Some(q) => q == p,
        None => false,
    }
}

/// The return `p` is named on first, if there is one.
fn group(input: &Input, p: usize) -> Option<(Vec<usize>, Filing)> {
    let mut members = Vec::new();
    members.push(p);
    match input.people[p].spouse {
        None => Some((members, Filing::Other)),
        Some(q) => {
            if is(input.people[q].spouse, p) && q != p {
                if p < q {
                    members.push(q);
                    Some((members, Filing::Joint))
                } else {
                    None
                }
            } else {
                Some((members, Filing::Other))
            }
        }
    }
}

/// The US's returns for the year (`Returns.usGroups`).
pub fn us_groups(input: &Input) -> Vec<(Vec<usize>, Filing)> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < input.people.len() {
        match group(input, p) {
            None => {}
            Some(g) => out.push(g),
        }
        p += 1;
    }
    out
}
