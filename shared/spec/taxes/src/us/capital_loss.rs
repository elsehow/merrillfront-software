//! Capital losses (`Law/US/CapitalLoss.lean`): §§1211, 1212, 1222.

use crate::us::carryover::limit_shares;
use crate::us::rates::Filing;
use crate::{min, sub};

/// Capital losses carried into a year (`US.Losses`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Losses {
    pub short: u128,
    pub long: u128,
}

/// A return's capital gains and losses for a year (`US.Capital`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capital {
    pub long_gain: u128,
    pub short_gain: u128,
    pub short: u128,
    pub long: u128,
}

/// §1211(b)(1): $3,000, or $1,500 separately (`US.lossLimit`).
pub fn loss_limit(f: Filing) -> u128 {
    match f {
        Filing::Separate => 150000,
        _ => 300000,
    }
}

/// §1222(11)'s net capital gain (`Capital.netGain`).
pub fn long_taxable(c: &Capital) -> u128 {
    sub(sub(c.long_gain, c.long), sub(c.short, c.short_gain))
}

/// The net short-term gain taxed at ordinary rates (§1222).
pub fn short_taxable(c: &Capital) -> u128 {
    sub(sub(c.short_gain, c.short), sub(c.long, c.long_gain))
}

/// The losses' excess over the gains (`Capital.excess`).
pub fn capital_excess(c: &Capital) -> u128 {
    sub(c.short + c.long, c.long_gain + c.short_gain)
}

/// What the losses absorb of the gains (`Capital.absorbed`).
pub fn absorbed(c: &Capital) -> u128 {
    min(c.long_gain + c.short_gain, c.short + c.long)
}

/// §1211(b): what is allowed against other income (`Capital.allowed`).
pub fn capital_allowed(f: Filing, c: &Capital) -> u128 {
    min(loss_limit(f), capital_excess(c))
}

/// §1212(b)(1): what the year carries to the next (`Capital.carriedOut`).
pub fn carried_out(c: &Capital, deemed: u128) -> Losses {
    Losses {
        short: sub(
            sub(sub(c.short, c.short_gain), deemed),
            sub(c.long_gain, c.long),
        ),
        long: sub(
            sub(c.long, c.long_gain),
            sub(c.short_gain + deemed, c.short),
        ),
    }
}

/// Two spouses' parts of a joint return's carryover (`Losses.split`).
pub fn split(out: &Losses, a: &Capital, b: &Capital) -> (Losses, Losses) {
    let s = limit_shares(out.short, a.short, b.short);
    let l = limit_shares(out.long, a.long, b.long);
    (
        Losses {
            short: s.0,
            long: l.0,
        },
        Losses {
            short: s.1,
            long: l.1,
        },
    )
}
