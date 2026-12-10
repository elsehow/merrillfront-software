//! A ledger of cash and share lots, written to meet the specification in
//! `../Merrillfront/Ledger/Spec.lean`.
//!
//! An account is an index. `cash[account]` is the cash it holds, in cents.
//! `lots[account]` has one slot per purchase, in the order they were made,
//! holding what is left of it: a lot, or `None` once it has all been sold.

/// Shares bought together, and what was paid for those still held, in cents.
/// A lot in a ledger always has shares.
pub struct Lot {
    pub shares: u64,
    pub basis: u64,
}

pub struct Ledger {
    pub cash: Vec<u64>,
    pub lots: Vec<Vec<Option<Lot>>>,
}

/// Add cash from outside the household to one account.
pub fn deposit(mut ledger: Ledger, account: usize, amount: u64) -> Ledger {
    ledger.cash[account] += amount;
    ledger
}

/// Take cash out of the household from one account, or `None` if the account
/// does not hold that much.
pub fn withdraw(mut ledger: Ledger, account: usize, amount: u64) -> Option<Ledger> {
    if amount <= ledger.cash[account] {
        ledger.cash[account] -= amount;
        Some(ledger)
    } else {
        None
    }
}

/// Move cash between two accounts, or `None` if the source does not hold that much.
pub fn transfer(ledger: Ledger, source: usize, target: usize, amount: u64) -> Option<Ledger> {
    match withdraw(ledger, source, amount) {
        Some(debited) => Some(deposit(debited, target, amount)),
        None => None,
    }
}

/// Take in a lot that was not bought: inherited, given, or moved in from
/// elsewhere. No cash moves, and `basis` is whatever the rule for that kind of
/// receipt says. `None` if there are no shares.
pub fn receive(mut ledger: Ledger, account: usize, shares: u64, basis: u64) -> Option<Ledger> {
    if 0 < shares {
        ledger.lots[account].push(Some(Lot { shares, basis }));
        Some(ledger)
    } else {
        None
    }
}

/// Pay `cost` from an account's cash for a new lot of `shares`: withdraw the
/// cost, then receive the lot with the cost as its basis. `None` if the
/// account does not hold that much cash or there are no shares.
pub fn buy(ledger: Ledger, account: usize, shares: u64, cost: u64) -> Option<Ledger> {
    match withdraw(ledger, account, cost) {
        Some(paid) => receive(paid, account, shares, cost),
        None => None,
    }
}

/// Sell `shares` out of what is left of one purchase for `proceeds`, which go
/// to the account's cash. Returns the ledger and the basis of the shares sold,
/// or `None` if nothing is left of that purchase, no shares are being sold, or
/// the lot holds fewer.
pub fn sell(
    mut ledger: Ledger,
    account: usize,
    lot: usize,
    shares: u64,
    proceeds: u64,
) -> Option<(Ledger, u64)> {
    let lots = &mut ledger.lots[account];
    if lot < lots.len() {
        match &lots[lot] {
            Some(held) => {
                if 0 < shares && shares <= held.shares {
                    // The product of two `u64`s always fits in a `u128`.
                    let basis = (held.basis as u128 * shares as u128 / held.shares as u128) as u64;
                    lots[lot] = if shares < held.shares {
                        Some(Lot {
                            shares: held.shares - shares,
                            basis: held.basis - basis,
                        })
                    } else {
                        None
                    };
                    Some((deposit(ledger, account, proceeds), basis))
                } else {
                    None
                }
            }
            None => None,
        }
    } else {
        None
    }
}
