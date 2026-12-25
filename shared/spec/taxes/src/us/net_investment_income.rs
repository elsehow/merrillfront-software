//! The net investment income tax (`Law/US/NetInvestmentIncome.lean`): §1411.

use crate::schedule::rate_of;
use crate::us::rates::Filing;
use crate::{min, sub};

/// §1411(b)'s threshold (`US.threshold`).
pub fn threshold(f: Filing) -> u128 {
    match f {
        Filing::Joint => 25000000,
        Filing::Separate => 12500000,
        Filing::Other => 20000000,
    }
}

/// The NIIT (`US.niit`).
pub fn niit(f: Filing, magi: u128, nii: u128) -> u128 {
    rate_of(38000, min(nii, sub(magi, threshold(f))))
}
