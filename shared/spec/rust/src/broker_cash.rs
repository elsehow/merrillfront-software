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

/// One fund's quote. `mark` is the price of one share in units of
/// 10^-mark_scale dollars; `limit` is the limit price of one share in cents;
/// `most` is the most whole shares wanted.
#[derive(Clone, Copy)]
pub struct Quote {
    pub security: usize,
    pub mark: u128,
    pub mark_scale: u32,
    pub limit: u64,
    pub most: u64,
}

/// The broker's charges. `minimum` and `per_share` are dollars in units of
/// 10^-fee_scale; `spread` is a rate in units of 10^-spread_scale; `unit` is
/// the number of book share units in one share.
#[derive(Clone, Copy)]
pub struct Charges {
    pub minimum: u128,
    pub per_share: u128,
    pub fee_scale: u32,
    pub spread: u128,
    pub spread_scale: u32,
    pub unit: u64,
}

/// A whole-share purchase as the books post it (`row`, in book share units
/// and cents, with no Canadian basis) and its spread allowance in cents.
/// `shares` counts whole shares; `row.shares` counts book share units.
#[derive(Clone, Copy)]
pub struct Bought {
    pub shares: u64,
    pub row: Purchase,
    pub spread: u64,
}

fn narrow(x: u128) -> Option<u64> {
    if x > 18_446_744_073_709_551_615u128 {
        None
    } else {
        Some(x as u64)
    }
}

/// The limit price of one share in cents: the mark times `factor` (in units
/// of 10^-factor_scale), to the nearest cent, ties to even. None if it does
/// not fit or rounds to zero.
pub fn limit_price(mark: u128, mark_scale: u32, factor: u128, factor_scale: u32) -> Option<u64> {
    let Some(product) = mark.checked_mul(factor) else {
        return None;
    };
    let Some(scale) = mark_scale.checked_add(factor_scale) else {
        return None;
    };
    let Some(cents) = crate::rounding::units(product, scale, 2, false) else {
        return None;
    };
    match narrow(cents) {
        Some(0) => None,
        other => other,
    }
}

/// A whole-share purchase as the books post it, and its spread allowance in
/// cents, each rounded once to the nearest cent, ties to even:
///   row.shares     = shares * unit
///   row.marked     = shares * mark
///   row.limit      = shares * quote.limit
///   row.commission = max(minimum, per_share * shares)
///   row.cad_basis  = None (the caller fills it; cash does not depend on it)
///   spread         = spread_rate * shares * mark
pub fn price(quote: &Quote, charges: &Charges, shares: u64) -> Option<(Purchase, u64)> {
    let n = shares as u128;
    let Some(value) = quote.mark.checked_mul(n) else {
        return None;
    };
    let Some(marked) = crate::rounding::units(value, quote.mark_scale, 2, false) else {
        return None;
    };
    let Some(marked) = narrow(marked) else {
        return None;
    };
    let Some(limit) = quote.limit.checked_mul(shares) else {
        return None;
    };
    let Some(per) = charges.per_share.checked_mul(n) else {
        return None;
    };
    let fee = if per > charges.minimum {
        per
    } else {
        charges.minimum
    };
    let Some(commission) = crate::rounding::units(fee, charges.fee_scale, 2, false) else {
        return None;
    };
    let Some(commission) = narrow(commission) else {
        return None;
    };
    let Some(weighted) = charges.spread.checked_mul(value) else {
        return None;
    };
    let Some(scale) = charges.spread_scale.checked_add(quote.mark_scale) else {
        return None;
    };
    let Some(spread) = crate::rounding::units(weighted, scale, 2, false) else {
        return None;
    };
    let Some(spread) = narrow(spread) else {
        return None;
    };
    let Some(book) = shares.checked_mul(charges.unit) else {
        return None;
    };
    let row = Purchase {
        security: quote.security,
        shares: book,
        marked,
        limit,
        commission,
        cad_basis: None,
    };
    Some((row, spread))
}

/// What a purchase takes from either cash view: the larger of its marked and
/// limit amounts, its commission and its spread.
pub fn cost(row: &Purchase, spread: u64) -> Option<u64> {
    let held = if row.marked > row.limit {
        row.marked
    } else {
        row.limit
    };
    let Some(with_commission) = held.checked_add(row.commission) else {
        return None;
    };
    with_commission.checked_add(spread)
}

/// What is left for purchases once the sales are booked and the protected
/// cash is set aside: opening + sum(gross) - sum(commission) - spread -
/// protected. None if that is negative or a sum overflows.
pub fn buying_power(opening: u64, protected: u64, sales: &[SaleRow], spread: u64) -> Option<u64> {
    let mut income = opening;
    let mut outgo = 0u64;
    let mut i = 0;
    while i < sales.len() {
        let Some(next) = income.checked_add(sales[i].gross) else {
            return None;
        };
        income = next;
        let Some(next) = outgo.checked_add(sales[i].commission) else {
            return None;
        };
        outgo = next;
        i += 1;
    }
    let Some(outgo) = outgo.checked_add(spread) else {
        return None;
    };
    let Some(outgo) = outgo.checked_add(protected) else {
        return None;
    };
    income.checked_sub(outgo)
}

/// The most shares, up to `quote.most`, whose cost is within `power`: start
/// from min(most, power / limit) and step down while the cost exceeds the
/// power. Cost never falls as shares rise, so the first fit is the most.
/// Zero shares (a row of zeros) is a valid answer: the caller skips the fund.
/// None only if an amount leaves the integer range or the limit is zero.
pub fn size(power: u64, quote: &Quote, charges: &Charges) -> Option<Bought> {
    if quote.limit == 0 {
        return None;
    }
    let mut n = power / quote.limit;
    if n > quote.most {
        n = quote.most;
    }
    while n > 0 {
        let Some((row, spread)) = price(quote, charges, n) else {
            return None;
        };
        let Some(total) = cost(&row, spread) else {
            return None;
        };
        if total <= power {
            return Some(Bought {
                shares: n,
                row,
                spread,
            });
        }
        n -= 1;
    }
    let row = Purchase {
        security: quote.security,
        shares: 0,
        marked: 0,
        limit: 0,
        commission: 0,
        cad_basis: None,
    };
    Some(Bought {
        shares: 0,
        row,
        spread: 0,
    })
}

/// What a sized purchase leaves of the power for the next fund. A zero
/// purchase costs nothing.
pub fn remaining(power: u64, bought: &Bought) -> Option<u64> {
    let Some(total) = cost(&bought.row, bought.spread) else {
        return None;
    };
    power.checked_sub(total)
}
