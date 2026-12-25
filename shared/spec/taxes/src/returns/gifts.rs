//! Whose return claims each person's gifts in Canada (`Law/Returns.lean`).
use super::filing::is;
use super::reading::{paid_total, Of, Reported};
use super::{zeros, Input};
use crate::canada::{total_gifts, Return};
use crate::schedule::{forward_both, Moved};
use crate::{copy_list, list_sum, min};

/// Whether `p` and `s` may claim each other's gifts (`Returns.giftSpouses`).
fn gift_spouses(input: &Input, p: usize, s: usize) -> bool {
    let a = &input.people[p];
    let b = &input.people[s];
    is(a.canada_view.spouse, s)
        && is(b.canada_view.spouse, p)
        && a.canada_view.taxes
        && b.canada_view.taxes
        && a.facts.member
        && b.facts.member
}

/// Whose return claims `q`'s gifts (`Returns.claimant`).
fn claimant(input: &Input, q: usize) -> usize {
    match input.people[q].claim.claimed_by {
        Some(s) => {
            if gift_spouses(input, q, s) {
                s
            } else {
                q
            }
        }
        None => q,
    }
}

/// The spouse whose gifts `c`'s return claims (`Returns.partnerOf`).
fn partner_of(input: &Input, c: usize) -> Option<usize> {
    match input.people[c].canada_view.spouse {
        Some(s) => {
            if s != c && claimant(input, s) == c {
                Some(s)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The gifts of `q` a return may claim (`Returns.giftsOf`): what they carry
/// in, and what they gave in the year.
fn gifts_of(input: &Input, reports: &Vec<Reported>, q: usize) -> (Vec<u128>, u128) {
    (
        copy_list(&input.people[q].carried.gifts),
        paid_total(&input.wrappers, &reports[q].canadian, Of::Given(false)),
    )
}

/// The gifts `c`'s return may claim of its own person (`Returns.ownGifts`).
fn own_gifts(input: &Input, reports: &Vec<Reported>, c: usize) -> (Vec<u128>, u128) {
    if claimant(input, c) == c {
        gifts_of(input, reports, c)
    } else {
        (zeros(5), 0)
    }
}

/// The gifts `c`'s return may claim of its spouse (`Returns.partnerGifts`).
fn partner_gifts(input: &Input, reports: &Vec<Reported>, c: usize) -> (Vec<u128>, u128) {
    match partner_of(input, c) {
        Some(s) => gifts_of(input, reports, s),
        None => (zeros(5), 0),
    }
}

/// The gifts `c`'s return claims (`Returns.claimedGifts`).
pub fn claimed_gifts(input: &Input, reports: &Vec<Reported>, c: usize) -> u128 {
    let own = own_gifts(input, reports, c);
    let other = partner_gifts(input, reports, c);
    let may = list_sum(&own.0, 0) + own.1 + (list_sum(&other.0, 0) + other.1);
    match input.people[c].claim.up_to {
        Some(most) => min(most, may),
        None => may,
    }
}

/// What `q` carries out of their gifts, and what the year did with them, of
/// everyone's returns `filed` (`Returns.giftsOut`).
pub fn gifts_out(
    input: &Input,
    reports: &Vec<Reported>,
    filed: &Vec<Return>,
    q: usize,
) -> (Vec<u128>, Moved) {
    let c = claimant(input, q);
    let own = own_gifts(input, reports, c);
    let other = partner_gifts(input, reports, c);
    let used = total_gifts(&input.canada_rates, &filed[c]);
    let (mine, theirs) = forward_both(&own.0, &other.0, used, own.1, other.1);
    if q == c {
        mine
    } else {
        theirs
    }
}
