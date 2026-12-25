//! How a nonresident alien files (`Law/US/Nonresident.lean`).

use crate::us::rates::Filing;

/// A nonresident alien's filing (`US.nonresidentFiling`).
pub fn nonresident_filing(married: bool) -> Filing {
    if married {
        Filing::Separate
    } else {
        Filing::Other
    }
}
