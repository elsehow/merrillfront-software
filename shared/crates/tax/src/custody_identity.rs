//! Explicit source coordinates used only to serialize custody evidence.
//! These names neither change runtime identities nor reconstruct a tax book.
use domain::id::{AccountId, LotId, MemberId};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Default)]
pub struct Names {
    pub accounts: BTreeMap<AccountId, String>,
    pub members: BTreeMap<MemberId, String>,
    pub lots: BTreeMap<(AccountId, LotId), String>,
}

impl Names {
    pub fn validate(&self) -> Result<(), &'static str> {
        for values in [
            self.accounts.values().collect::<Vec<_>>(),
            self.members.values().collect(),
        ] {
            if values.iter().any(|s| s.trim().is_empty())
                || values.iter().collect::<BTreeSet<_>>().len() != values.len()
            {
                return Err("custody names must be nonempty and unique");
            }
        }
        let mut lots = BTreeSet::new();
        for ((account, _), name) in &self.lots {
            if name.trim().is_empty() || !lots.insert((self.account(*account)?, name)) {
                return Err("custody lot names must be unique within each account");
            }
        }
        Ok(())
    }
    pub fn account(&self, id: AccountId) -> Result<&str, &'static str> {
        self.accounts
            .get(&id)
            .map(String::as_str)
            .ok_or("unbound custody account")
    }
    pub fn member(&self, id: MemberId) -> Result<&str, &'static str> {
        self.members
            .get(&id)
            .map(String::as_str)
            .ok_or("unbound custody owner")
    }
    pub fn lot(&self, account: AccountId, id: LotId) -> Result<&str, &'static str> {
        self.lots
            .get(&(account, id))
            .map(String::as_str)
            .ok_or("unbound custody lot")
    }
}
