//! Retirement distributions (`Law/US/Retirement.lean`): §72.

use crate::schedule::share;
use crate::us::foreign_tax_credit::Category;
use crate::{min, sub, Source};

/// What pays a retirement distribution (`US.Plan`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plan {
    Employer(u128),
    Governmental,
    Canadian(u128),
    Benefit,
}

/// A retirement distribution (`US.Distribution`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Distribution {
    pub plan: Plan,
    pub amount: u128,
    pub investment: u128,
    pub aged: bool,
    pub category: Category,
    pub source: Source,
}

/// The part of a distribution excluded (`Distribution.excluded`).
pub fn excluded(d: &Distribution) -> u128 {
    match d.plan {
        Plan::Employer(after) => min(
            d.investment,
            share(d.amount, d.investment, after + d.amount),
        ),
        Plan::Canadian(value) => min(
            d.investment,
            sub(d.amount, min(d.amount, sub(value, d.investment))),
        ),
        Plan::Governmental => 0,
        Plan::Benefit => 0,
    }
}

/// The part included (`Distribution.taxable`).
pub fn taxable(d: &Distribution) -> u128 {
    sub(d.amount, excluded(d))
}

/// The part §72(t) reaches (`Distribution.early`).
pub fn early(d: &Distribution) -> u128 {
    match d.plan {
        Plan::Employer(_) => {
            if d.aged {
                0
            } else {
                taxable(d)
            }
        }
        _ => 0,
    }
}

pub fn copy_distributions(x: &Vec<Distribution>) -> Vec<Distribution> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < x.len() {
        out.push(x[i]);
        i += 1;
    }
    out
}
