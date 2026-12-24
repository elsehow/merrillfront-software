//! What is due (`Facts.law`).
use crate::*;

/// Every year's bill so far.
pub fn bills(_h: &Household, _f: &Facts) -> Vec<Bill> {
    unimplemented!()
}

/// What follows from the returns of the year before this one. `arrive` asks
/// as February begins, before anything happens in it.
pub fn close(_h: &Household, _f: &Facts) -> Closed {
    unimplemented!()
}
