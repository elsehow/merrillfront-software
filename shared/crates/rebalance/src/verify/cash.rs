//! Compile rounded broker orders into book calls and reconcile both cash views.
//! Explicit option matches keep the translated code free of opaque Try methods.
#![allow(clippy::question_mark)]

pub(crate) fn reconciles(
    opening: u64,
    proceeds: u64,
    purchases: u64,
    commissions: u64,
    spread: u64,
    closing: u64,
) -> bool {
    // At most four u64 values enter either total.
    opening as u128 + proceeds as u128
        == purchases as u128 + commissions as u128 + spread as u128 + closing as u128
}

/// Only protect cash that was available before trading. The two thresholds
/// are rounded up because the closing balance is in whole cents.
pub(crate) fn keeps_reserve(opening_ceiling: u64, requested_ceiling: u64, closing: u64) -> bool {
    closing >= opening_ceiling || closing >= requested_ceiling
}

/// Inputs to the book after pricing and allocating commissions, in cents.
#[derive(Clone, Copy)]
pub(crate) struct Sale {
    pub slot: usize,
    pub shares: u64,
    pub gross: u64,
    pub commission: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct Purchase {
    pub security: usize,
    pub shares: u64,
    pub marked: u64,
    pub limit: u64,
    pub commission: u64,
    pub cad_basis: Option<u64>,
}

pub(crate) enum Posting {
    Sell(usize, usize, u64, u64),
    Deposit(usize, u64),
    Acquire(usize, usize, u64, u64, u64, Vec<u64>),
    Withdraw(usize, u64),
}

pub(crate) struct Plan {
    pub calls: Vec<Posting>,
    pub gross: u64,
    pub marked: u64,
    pub limits: u64,
    pub commissions: u64,
}

fn sales_at(marks: usize, limits: usize, sales: &[Sale]) -> Option<(Vec<Posting>, u64, u64)> {
    let mut calls = Vec::new();
    let mut gross = 0u64;
    let mut commissions = 0u64;
    let mut deferred = 0u64;
    let mut i = 0;
    while i < sales.len() {
        let s = sales[i];
        let credit = s.gross.saturating_sub(s.commission);
        calls.push(Posting::Sell(marks, s.slot, s.shares, credit));
        calls.push(Posting::Deposit(limits, credit));
        let Some(next) = gross.checked_add(s.gross) else {
            return None;
        };
        gross = next;
        let Some(next) = commissions.checked_add(s.commission) else {
            return None;
        };
        commissions = next;
        let Some(next) = deferred.checked_add(s.commission.saturating_sub(s.gross)) else {
            return None;
        };
        deferred = next;
        i += 1;
    }
    calls.push(Posting::Withdraw(marks, deferred));
    calls.push(Posting::Withdraw(limits, deferred));

    Some((calls, gross, commissions))
}

/// Preserve order within each side. All sales fund both cash views before
/// any excess sale commissions, purchases or spreads are debited.
pub(crate) fn plan(
    marks: usize,
    limits: usize,
    day: u64,
    sales: &[Sale],
    buys: &[Purchase],
    spread: u64,
) -> Option<Plan> {
    let Some((mut calls, gross, mut commissions)) = sales_at(marks, limits, sales) else {
        return None;
    };
    let mut marked = 0u64;
    let mut reserved = 0u64;
    let mut j = 0;
    while j < buys.len() {
        let p = buys[j];
        let Some(paid) = p.marked.checked_add(p.commission) else {
            return None;
        };
        let Some(at_limit) = p.limit.checked_add(p.commission) else {
            return None;
        };
        let mut costs = Vec::new();
        costs.push(paid);
        if let Some(cad) = p.cad_basis {
            costs.push(cad);
            costs.push(cad);
            costs.push(cad);
        }
        calls.push(Posting::Acquire(
            marks, p.security, day, p.shares, paid, costs,
        ));
        calls.push(Posting::Withdraw(limits, at_limit));
        let Some(next) = marked.checked_add(p.marked) else {
            return None;
        };
        marked = next;
        let Some(next) = reserved.checked_add(p.limit) else {
            return None;
        };
        reserved = next;
        let Some(next) = commissions.checked_add(p.commission) else {
            return None;
        };
        commissions = next;
        j += 1;
    }
    calls.push(Posting::Withdraw(marks, spread));
    calls.push(Posting::Withdraw(limits, spread));
    Some(Plan {
        calls,
        gross,
        marked,
        limits: reserved,
        commissions,
    })
}
