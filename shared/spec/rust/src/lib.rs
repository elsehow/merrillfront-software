//! A cash ledger, written to meet the specification in `../Merrillfront/Ledger/Spec.lean`.
//!
//! An account is an index; `balances[account]` is the cash it holds, in cents.

/// Add cash from outside the household to one account.
pub fn deposit(mut balances: Vec<u64>, account: usize, amount: u64) -> Vec<u64> {
    balances[account] += amount;
    balances
}

/// Take cash out of the household from one account, or `None` if the account
/// does not hold that much.
pub fn withdraw(mut balances: Vec<u64>, account: usize, amount: u64) -> Option<Vec<u64>> {
    if amount <= balances[account] {
        balances[account] -= amount;
        Some(balances)
    } else {
        None
    }
}

/// Move cash between two accounts, or `None` if the source does not hold that much.
pub fn transfer(
    balances: Vec<u64>,
    source: usize,
    target: usize,
    amount: u64,
) -> Option<Vec<u64>> {
    match withdraw(balances, source, amount) {
        Some(debited) => Some(deposit(debited, target, amount)),
        None => None,
    }
}
