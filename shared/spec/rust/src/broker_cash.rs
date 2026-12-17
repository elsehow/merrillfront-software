//! Compile rounded broker orders into book calls and reconcile both cash views.
//! Explicit option matches keep the translated code free of opaque Try methods.
#![allow(clippy::question_mark)]

pub fn reconciles(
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
pub fn keeps_reserve(opening_ceiling: u64, requested_ceiling: u64, closing: u64) -> bool {
    closing >= opening_ceiling || closing >= requested_ceiling
}

/// Inputs to the book after pricing and allocating commissions, in cents.
#[derive(Clone, Copy)]
pub struct SaleRow {
    pub slot: usize,
    pub shares: u64,
    pub gross: u64,
    pub commission: u64,
}

#[derive(Clone, Copy)]
pub struct Purchase {
    pub security: usize,
    pub shares: u64,
    pub marked: u64,
    pub limit: u64,
    pub commission: u64,
    pub cad_basis: Option<u64>,
}

pub enum Posting {
    Sell(usize, usize, u64, u64),
    Deposit(usize, u64),
    Acquire(usize, usize, u64, u64, u64, Vec<u64>),
    Withdraw(usize, u64),
}

pub struct Plan {
    pub calls: Vec<Posting>,
    pub gross: u64,
    pub marked: u64,
    pub limits: u64,
    pub commissions: u64,
}

fn sales_at(marks: usize, limits: usize, sales: &[SaleRow]) -> Option<(Vec<Posting>, u64, u64)> {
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
pub fn plan(
    marks: usize,
    limits: usize,
    day: u64,
    sales: &[SaleRow],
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

/// Check additions to existing pools before calling the book. Each broker
/// account here has a single owner and uses a separate country for each
/// alternative basis scenario.
pub fn pool_room(
    book: &crate::Books,
    account: usize,
    owner: usize,
    security: usize,
    quantity: u64,
    costs: &[u64],
) -> bool {
    let mut country = 0;
    while country < costs.len() {
        if book.pooled(country, account) {
            let (held, basis) = book.entry(country, owner, crate::Key::Pool(security));
            if held.checked_add(quantity).is_none() || basis.checked_add(costs[country]).is_none() {
                return false;
            }
        }
        country += 1;
    }
    true
}

#[derive(Debug)]
pub enum Refusal {
    Sale(usize),
    Pool,
    Purchase(usize),
    Cash,
}

/// A successful step returns the sale report, if any. A failed basket's
/// temporary book is discarded by the caller.
fn post(
    book: &mut crate::Books,
    owner: usize,
    posting: &Posting,
) -> Result<Option<crate::Sale>, Refusal> {
    match posting {
        Posting::Sell(account, slot, shares, credit) => {
            match book.sell(*account, *slot, *shares, *credit) {
                Some(sale) => Ok(Some(sale)),
                None => Err(Refusal::Sale(*slot)),
            }
        }
        Posting::Deposit(account, credit) => {
            book.deposit(*account, *credit);
            Ok(None)
        }
        Posting::Withdraw(account, charge) => {
            if book.withdraw(*account, *charge) {
                Ok(None)
            } else {
                Err(Refusal::Cash)
            }
        }
        Posting::Acquire(account, security, day, shares, paid, costs) => {
            if !pool_room(book, *account, owner, *security, *shares, costs) {
                return Err(Refusal::Pool);
            }
            if book.acquire(*account, *security, *day, *shares, *paid, costs) {
                Ok(None)
            } else {
                Err(Refusal::Purchase(*security))
            }
        }
    }
}

/// Apply a basket in order, preserving sale reports in the same order.
pub fn execute(
    book: &mut crate::Books,
    owner: usize,
    calls: &[Posting],
) -> Result<Vec<crate::Sale>, Refusal> {
    let mut sales = Vec::new();
    let mut i = 0;
    while i < calls.len() {
        match post(book, owner, &calls[i]) {
            Err(error) => return Err(error),
            Ok(Some(sale)) => sales.push(sale),
            Ok(None) => {}
        }
        i += 1;
    }
    Ok(sales)
}

/// One offered lot from a single symbol's order. Gross is booked in
/// cents. Commission weights use a finer common scale, before rounding.
#[derive(Clone, Copy)]
pub struct Offered {
    pub slot: usize,
    pub held: u64,
    pub shares: u64,
    pub gross: u64,
}

/// Preserve source order and assign one symbol's commission exactly once.
pub fn price_group(offers: &[Offered], weights: &[u128], commission: u64) -> Option<Vec<SaleRow>> {
    let Some(parts) = crate::rounding::split(commission, weights) else {
        return None;
    };
    if offers.len() != parts.len() {
        return None;
    }
    priced_rows(offers, &parts)
}

fn priced_rows(offers: &[Offered], parts: &[u64]) -> Option<Vec<SaleRow>> {
    let mut rows = Vec::new();
    let mut i = 0;
    while i < offers.len() {
        let source = &offers[i];
        if source.shares == 0 || source.shares > source.held {
            return None;
        }
        rows.push(SaleRow {
            slot: source.slot,
            shares: source.shares,
            gross: source.gross,
            commission: parts[i],
        });
        i += 1;
    }
    Some(rows)
}

/// Check the result of joining symbol orders back to the original offers.
/// No missing row, transposed lot, changed quantity or changed mark may post.
pub fn assemble_sales(sales: &[(Offered, Option<SaleRow>)]) -> Option<Vec<SaleRow>> {
    let mut rows = Vec::new();
    let mut i = 0;
    while i < sales.len() {
        let (offer, priced) = sales[i];
        let Some(row) = priced else {
            return None;
        };
        if row.slot != offer.slot || row.shares != offer.shares || row.gross != offer.gross {
            return None;
        }
        rows.push(row);
        i += 1;
    }
    Some(rows)
}

/// Fund only the shortfall at each payment. The sum of the returned amounts
/// is the least extra opening balance that makes every payment possible.
/// Events are chronological (is_inflow, amount) in one common integer unit.
pub fn cashflow_reserve(opening: u128, events: &[(bool, u128)]) -> Option<Vec<u128>> {
    let mut cash = opening;
    let mut sales = Vec::new();
    let mut i = 0;
    while i < events.len() {
        let (inflow, amount) = events[i];
        if inflow {
            let Some(total) = cash.checked_add(amount) else {
                return None;
            };
            cash = total;
            sales.push(0);
        } else {
            sales.push(amount.saturating_sub(cash));
            cash = cash.saturating_sub(amount);
        }
        i += 1;
    }
    Some(sales)
}
