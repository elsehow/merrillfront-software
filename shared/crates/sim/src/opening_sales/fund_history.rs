//! Immutable opening RIC cash evidence, shared by candidate execution and the
//! continuation book. Per-share amounts use the declared provider share basis;
//! native custody supplies its explicit conversion. No market draws or tax
//! character arithmetic are duplicated here.
use domain::{id::AccountId, symbol::Symbol, time::Date};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use tax::us::fund_loss::CashCapitalHistory;

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Contract {
    OrdinaryUnhedgedUsRicCashConstantShares,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Payout {
    pub ex_date: Date,
    pub usd_per_share: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Series {
    pub source_sha256: String,
    pub contract: Contract,
    pub observed_from: Date,
    pub observed_through: Date,
    pub capital: Vec<Payout>,
}
impl Series {
    pub(crate) fn validate(&self) -> Result<(), &'static str> {
        if self.source_sha256.len() != 64
            || !self.source_sha256.bytes().all(|b| b.is_ascii_hexdigit())
            || self.observed_from > self.observed_through
            || self.capital.iter().any(|p| {
                p.ex_date < self.observed_from
                    || p.ex_date > self.observed_through
                    || !p.usd_per_share.is_finite()
                    || p.usd_per_share <= 0.
            })
            || self
                .capital
                .windows(2)
                .any(|p| p[0].ex_date >= p[1].ex_date)
        {
            return Err("invalid opening fund distribution series");
        }
        Ok(())
    }

    fn history(
        &self,
        purchased_at: Option<Date>,
        at: Date,
        shares_per_native_unit: f64,
    ) -> Result<CashCapitalHistory, &'static str> {
        self.validate()?;
        if at < self.observed_from
            || at > self.observed_through
            || purchased_at.is_some_and(|d| d > at)
            || !shares_per_native_unit.is_finite()
            || shares_per_native_unit <= 0.
        {
            return Err("opening fund history date or share basis is unsupported");
        }
        let start = purchased_at.map_or(at, |b| b.max(self.observed_from));
        let mut history = CashCapitalHistory::new(start);
        if let Some(bought) = purchased_at {
            for payout in self
                .capital
                .iter()
                .filter(|p| p.ex_date > bought && p.ex_date <= at)
            {
                history.record(
                    payout.ex_date,
                    payout.usd_per_share * shares_per_native_unit,
                )?;
            }
        }
        // Missing purchase stays missing on the lot and blocks an otherwise-ST
        // loss. An incomplete source prefix likewise remains explicit coverage.
        history.record(at, 0.)?;
        Ok(history)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Serialize)]
pub struct FundHistory(BTreeMap<AccountId, BTreeMap<Symbol, Series>>);
impl FundHistory {
    pub fn insert(
        &mut self,
        account: AccountId,
        symbol: Symbol,
        series: Series,
    ) -> Result<(), &'static str> {
        series.validate()?;
        if symbol.as_str().trim().is_empty() || self.contains(account, &symbol) {
            return Err("duplicate or empty opening fund identity");
        }
        self.0.entry(account).or_default().insert(symbol, series);
        Ok(())
    }
    pub fn contains(&self, account: AccountId, symbol: &Symbol) -> bool {
        self.0.get(&account).is_some_and(|s| s.contains_key(symbol))
    }
    pub(crate) fn accounts(&self) -> impl Iterator<Item = AccountId> + '_ {
        self.0.keys().copied()
    }
    pub fn for_lot(
        &self,
        account: AccountId,
        symbol: &Symbol,
        purchased_at: Option<Date>,
        at: Date,
        shares_per_native_unit: f64,
    ) -> Result<Option<CashCapitalHistory>, &'static str> {
        self.0
            .get(&account)
            .and_then(|s| s.get(symbol))
            .map(|series| series.history(purchased_at, at, shares_per_native_unit))
            .transpose()
    }
    pub(super) fn named_binding(
        &self,
        names: &tax::custody_identity::Names,
    ) -> Result<BTreeMap<String, &BTreeMap<Symbol, Series>>, &'static str> {
        self.0
            .iter()
            .map(|(id, series)| Ok((names.account(*id)?.to_owned(), series)))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn d(m: u32) -> Date {
        Date::from_ymd(2026, m, 1).unwrap()
    }
    fn source() -> Series {
        Series {
            source_sha256: "a".repeat(64),
            contract: Contract::OrdinaryUnhedgedUsRicCashConstantShares,
            observed_from: d(1),
            observed_through: d(10),
            capital: vec![
                Payout {
                    ex_date: d(3),
                    usd_per_share: 2.,
                },
                Payout {
                    ex_date: d(8),
                    usd_per_share: 3.,
                },
            ],
        }
    }
    #[test]
    fn purchase_cutoff_and_native_share_conversion_are_exactly_once() {
        let s = source();
        let h = s.history(Some(d(4)), d(9), 0.5).unwrap();
        assert_eq!(h.capital_per_unit, 1.5);
        assert_eq!(
            h.short_loss_as_long(Some(d(4)), d(9), 10., -100.).unwrap(),
            15.
        );
        let new = s.history(Some(d(9)), d(9), 0.5).unwrap();
        assert_eq!(new.capital_per_unit, 0.);
        assert_eq!(new.observed_from, d(9));
    }
    #[test]
    fn unknown_purchase_and_incomplete_prefix_are_not_verified_zero() {
        let mut s = source();
        s.observed_from = d(2);
        let h = s.history(Some(d(1)), d(5), 1.).unwrap();
        assert!(h.short_loss_as_long(Some(d(1)), d(5), 10., -100.).is_err());
        let h = s.history(None, d(5), 1.).unwrap();
        assert!(h.short_loss_as_long(None, d(5), 10., -100.).is_err());
        assert!(s.history(Some(d(4)), d(11), 1.).is_err());
        assert!(s.history(Some(d(6)), d(5), 1.).is_err());
    }
    #[test]
    fn inconsistent_series_cannot_admit() {
        let mut s = source();
        s.capital.push(s.capital[0].clone());
        assert!(s.validate().is_err());
        let mut s = source();
        s.capital[0].usd_per_share = -1.;
        assert!(s.validate().is_err());
        let mut s = source();
        s.source_sha256.clear();
        assert!(s.validate().is_err());
    }
}
