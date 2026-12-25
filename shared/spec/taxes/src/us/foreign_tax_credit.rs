//! The foreign tax credit's limit (`Law/US/ForeignTaxCredit.lean`): §§901, 904.

use crate::schedule::{credit, owed_all, share, Schedule};
use crate::{at, div, sub, Income, PerSource, Source};

/// The separate limitation categories (`US.Category`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    Passive,
    General,
}

/// Whether two categories are the same.
pub fn same_category(a: Category, b: Category) -> bool {
    match a {
        Category::Passive => match b {
            Category::Passive => true,
            Category::General => false,
        },
        Category::General => match b {
            Category::Passive => false,
            Category::General => true,
        },
    }
}

/// Something for each category.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerCategory<T> {
    pub passive: T,
    pub general: T,
}

/// What `x` holds for `c`.
pub fn in_category<T>(x: &PerCategory<T>, c: Category) -> &T {
    match c {
        Category::Passive => &x.passive,
        Category::General => &x.general,
    }
}

/// An amount for each category and source.
pub type Baskets = PerCategory<PerSource<u128>>;

/// `x c s`.
pub fn basket(x: &Baskets, c: Category, s: Source) -> u128 {
    *at(in_category(x, c), s)
}

/// A category's income from a source (`US.foreignIn`).
pub fn foreign_in(i: &Income, c: Category, s: Source) -> u128 {
    match c {
        Category::General => *at(&i.wages, s),
        Category::Passive => {
            *at(&i.interest, s)
                + *at(&i.dividends, s)
                + *at(&i.gains, s)
                + *at(&i.pensions, s)
                + *at(&i.benefits, s)
        }
    }
}

/// The credit on the four baskets (`US.creditOn`): passive and general, from
/// Canada, with US-source tax there, and re-sourced.
pub fn credit_on(tax: u128, whole: u128, foreign: &Baskets, paid: &Baskets) -> u128 {
    credit(
        tax,
        whole,
        foreign.passive.canada,
        paid.passive.canada + paid.passive.us,
    ) + credit(
        tax,
        whole,
        foreign.passive.resourced,
        paid.passive.resourced,
    ) + credit(
        tax,
        whole,
        foreign.general.canada,
        paid.general.canada + paid.general.us,
    ) + credit(
        tax,
        whole,
        foreign.general.resourced,
        paid.general.resourced,
    )
}

/// Whether a sale's gain arises at home (`US.saleAtHome`).
pub fn sale_at_home(us_person: bool, home_abroad: bool, gain: u128, paid: u128) -> bool {
    !home_abroad || (us_person && 10 * paid < gain)
}

/// How much of `part` of a gain the regular credit's limit counts, at the
/// highest §1 rate `top` (`US.counted`).
pub fn counted(top: u128, rates: &Schedule, below: u128, gain: u128, part: u128) -> u128 {
    let tax = sub(owed_all(rates, below + gain), owed_all(rates, below));
    div(share(tax, part, gain), top)
}
