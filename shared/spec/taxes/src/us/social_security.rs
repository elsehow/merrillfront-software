//! Social security benefits included (`Law/US/SocialSecurity.lean`): §86.

use crate::us::rates::Filing;
use crate::{min, sub};

/// §86(c)'s base amount (`US.baseAmount`).
pub fn base_amount(f: Filing) -> u128 {
    match f {
        Filing::Joint => 3200000,
        Filing::Separate => 0,
        Filing::Other => 2500000,
    }
}

/// §86(c)(2)'s adjusted base amount (`US.adjustedBase`).
pub fn adjusted_base(f: Filing) -> u128 {
    match f {
        Filing::Joint => 4400000,
        Filing::Separate => 0,
        Filing::Other => 3400000,
    }
}

/// §86(a), (b): the benefits included (`US.inclusion`).
pub fn inclusion(base: u128, adjusted: u128, magi: u128, benefits: u128) -> u128 {
    let half = benefits / 2;
    let first = min(half, sub(magi + half, base) / 2);
    if magi + half <= adjusted {
        first
    } else {
        min(
            85 * sub(magi + half, adjusted) / 100 + min(first, sub(adjusted, base) / 2),
            85 * benefits / 100,
        )
    }
}

/// `US.included`.
pub fn included(f: Filing, magi: u128, benefits: u128) -> u128 {
    inclusion(base_amount(f), adjusted_base(f), magi, benefits)
}
