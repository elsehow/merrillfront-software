//! Nominal CAD bank custody with an explicitly chosen US pro-rata basis method.
//!
//! Treasury Reg. 1.988-2(a)(2)(iii)(B) permits consistently applied pro-rata
//! bank-account basis; (a)(1)(iii) preserves basis on same-currency transfers.
//! <https://www.ecfr.gov/current/title-26/section-1.988-2>
//! This ledger does not determine investment/personal classification, an
//! exclusion, deductibility, residence, or tax character. It returns raw gain.
//! Opening USD costs must be supplied; current FX is never historical basis.
use crate::quantity::{cents_as_decimal, exact_cents};
use domain::{
    currency::{CAD, Currency, USD},
    id::{AccountId, MemberId},
};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Custody {
    pub owner: MemberId,
    pub units: Currency<CAD>,
    pub cost: Currency<USD>,
}

/// Method selection is part of persisted accounting identity, not a per-sale
/// choice that can select whichever currency cost gives the smallest tax.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BasisMethod {
    ConsistentProRataBankAccounts,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Book {
    method: BasisMethod,
    custody: BTreeMap<AccountId, Custody>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Disposition {
    pub account: AccountId,
    pub owner: MemberId,
    pub units: Currency<CAD>,
    pub proceeds: Currency<USD>,
    pub cost: Currency<USD>,
    pub gain: Currency<USD>,
}

impl Disposition {
    /// Caller must establish Section 988 investment treatment. This is NOT the
    /// treatment of personal spending under IRC §988(e). Ordinary character:
    /// <https://www.govinfo.gov/content/pkg/CFR-2025-title26-vol12/pdf/CFR-2025-title26-vol12-sec1-988-3.pdf>
    /// Investment-property gain/loss enters NIIT under Reg.1.1411-4(d)/(f).
    pub fn investment_tax_observation(
        &self,
        id: smol_str::SmolStr,
        at: domain::time::Date,
    ) -> cashflow::CashflowEvent {
        cashflow::CashflowEvent::IncomeObserved {
            id,
            category: "investment-currency-disposition".into(),
            member: self.owner,
            amount: self.gain,
            at,
            facets: cashflow::FacetBag {
                category: cashflow::CategoryFacet::TaxObservation,
                path_dependence: cashflow::PathDependenceFacet::Nominal,
                tax: cashflow::TaxFacet::CurrencyInvestmentGainUS,
                currency: cashflow::CurrencyFacet::Usd,
                social_insurance: Default::default(),
            },
        }
    }
}

fn valid(held: Custody) -> Result<(), &'static str> {
    if held.units.amount() < Decimal::ZERO
        || held.cost.amount() < Decimal::ZERO
        || (held.units.amount().is_zero() && !held.cost.amount().is_zero())
    {
        return Err("CAD cash needs nonnegative units/cost and no cost without custody");
    }
    Ok(())
}

fn add_units(a: Decimal, b: Decimal) -> Result<Decimal, &'static str> {
    use crate::quantity::ExactUnits;
    ExactUnits::from_decimal(a)
        .add(&ExactUnits::from_decimal(b))
        .to_decimal()
        .ok_or("CAD cash units cannot be represented exactly")
}

fn add(a: Decimal, b: Decimal) -> Result<Decimal, &'static str> {
    a.checked_add(b).ok_or("CAD cash addition overflow")
}

/// Allocate aggregate cost once and retain the remaining cost. Whole-cent
/// records take the proved proportion rounded down. Fractional custody and
/// values outside the books' range retain the original Decimal accounting.
fn debit(held: &mut Custody, units: Currency<CAD>) -> Result<Currency<USD>, &'static str> {
    let take = units.amount();
    let total = held.units.amount();
    const REFUSED: &str = "CAD cash disposition exceeds custody or is not positive";
    if let (Some(count), Some(basis), Some(spend)) = (
        exact_cents(total),
        exact_cents(held.cost.amount()),
        exact_cents(take),
    ) {
        let (left, remaining, taken) = books::foreign_debit(count, basis, spend).ok_or(REFUSED)?;
        held.units = Currency::new(cents_as_decimal(left));
        held.cost = Currency::new(cents_as_decimal(remaining));
        return Ok(Currency::new(cents_as_decimal(taken)));
    }
    if take <= Decimal::ZERO || take > total {
        return Err(REFUSED);
    }
    let cost = if take == total {
        held.cost.amount()
    } else {
        held.cost
            .amount()
            .checked_mul(take)
            .and_then(|v| v.checked_div(total))
            .ok_or("CAD cash pro-rata cost overflow")?
    };
    use crate::quantity::ExactUnits;
    held.units = Currency::new(
        ExactUnits::from_decimal(total)
            .checked_sub(&ExactUnits::from_decimal(take))
            .and_then(|left| left.to_decimal())
            .ok_or("CAD cash units cannot be represented exactly")?,
    );
    held.cost = Currency::new(
        held.cost
            .amount()
            .checked_sub(cost)
            .ok_or("CAD cash cost overflow")?,
    );
    valid(*held)?;
    Ok(Currency::new(cost))
}

impl Book {
    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn from_opening(
        method: BasisMethod,
        custody: BTreeMap<AccountId, Custody>,
    ) -> Result<Self, &'static str> {
        for held in custody.values() {
            valid(*held)?;
        }
        Ok(Self { method, custody })
    }

    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn custody(&self, account: AccountId) -> Result<Custody, &'static str> {
        self.custody
            .get(&account)
            .copied()
            .ok_or("CAD cash custody missing")
    }

    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn accounts(&self) -> impl Iterator<Item = (AccountId, Custody)> + '_ {
        self.custody.iter().map(|(id, held)| (*id, *held))
    }

    pub(crate) fn exchange_position(held: Custody) -> Option<books::CurrencyPosition> {
        let balance = exact_cents(held.units.amount())?;
        Some(books::CurrencyPosition {
            balance,
            units: balance,
            basis: exact_cents(held.cost.amount())?,
        })
    }

    pub(crate) fn post_exchange(
        &mut self,
        account: AccountId,
        owner: MemberId,
        position: books::CurrencyPosition,
    ) {
        self.custody.insert(
            account,
            Custody {
                owner,
                units: Currency::new(cents_as_decimal(position.balance)),
                cost: Currency::new(cents_as_decimal(position.basis)),
            },
        );
    }

    /// A fresh acquisition or interest receipt. Income tax on the interest is
    /// separate; its USD value is also the acquired currency's historical cost.
    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn acquire(
        &mut self,
        account: AccountId,
        units: Currency<CAD>,
        cost: Currency<USD>,
    ) -> Result<(), &'static str> {
        if units.amount() <= Decimal::ZERO || cost.amount() < Decimal::ZERO {
            return Err("invalid CAD cash acquisition");
        }
        let mut held = self.custody(account)?;
        held.units = Currency::new(add_units(held.units.amount(), units.amount())?);
        held.cost = Currency::new(add(held.cost.amount(), cost.amount())?);
        self.custody.insert(account, held);
        Ok(())
    }

    /// Realized gain is nominal USD proceeds less nominal USD historical cost.
    /// Classification and any exemption must be supplied by the tax caller.
    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn dispose(
        &mut self,
        account: AccountId,
        units: Currency<CAD>,
        proceeds: Currency<USD>,
    ) -> Result<Disposition, &'static str> {
        if proceeds.amount() < Decimal::ZERO {
            return Err("negative CAD cash proceeds");
        }
        let mut held = self.custody(account)?;
        let cost = debit(&mut held, units)?;
        let gain = Currency::new(
            proceeds
                .amount()
                .checked_sub(cost.amount())
                .ok_or("CAD cash gain overflow")?,
        );
        self.custody.insert(account, held);
        Ok(Disposition {
            account,
            owner: held.owner,
            units,
            proceeds,
            cost,
            gain,
        })
    }

    /// Move owned currency and its allocated cost. This emits no realization,
    /// does not reset basis to spot FX, and cannot transfer beneficial ownership.
    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn transfer(
        &mut self,
        from: AccountId,
        to: AccountId,
        units: Currency<CAD>,
    ) -> Result<(), &'static str> {
        if from == to {
            return Err("CAD cash transfer needs distinct accounts");
        }
        let mut source = self.custody(from)?;
        let mut destination = self.custody(to)?;
        if source.owner != destination.owner {
            return Err("CAD cash transfer cannot change beneficial owner");
        }
        let cost = debit(&mut source, units)?;
        destination.units = Currency::new(add_units(destination.units.amount(), units.amount())?);
        destination.cost = Currency::new(add(destination.cost.amount(), cost.amount())?);
        self.custody.insert(from, source);
        self.custody.insert(to, destination);
        Ok(())
    }

    /// Apply an already-established IRC §1014 date-of-death basis adjustment.
    /// This changes owner and nominal USD cost, not currency units or income.
    /// Caller establishes inheritance eligibility (including exclusions for
    /// income in respect of a decedent and returned appreciated gifts); this
    /// is not a generic gift/transfer rule or an alternate-valuation election.
    /// <https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapO-partII-sec1014.htm>
    pub fn inherit_owner_at_fmv(
        &mut self,
        from: MemberId,
        to: MemberId,
        cad_to_usd: Decimal,
    ) -> Result<Vec<AccountId>, &'static str> {
        if from == to || cad_to_usd <= Decimal::ZERO {
            return Err("inherited CAD cash needs a different owner and positive FX");
        }
        let mut staged = self.custody.clone();
        let mut inherited = vec![];
        for (id, held) in &mut staged {
            if held.owner == from {
                held.cost = Currency::new(
                    held.units
                        .amount()
                        .checked_mul(cad_to_usd)
                        .ok_or("inherited CAD cash basis overflow")?,
                );
                held.owner = to;
                valid(*held)?;
                inherited.push(*id);
            }
        }
        if inherited.is_empty() {
            return Err("inherited CAD cash owner has no custody");
        }
        self.custody = staged;
        Ok(inherited)
    }

    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn named_binding<'a>(
        &'a self,
        names: &'a crate::custody_identity::Names,
    ) -> Result<impl Serialize + 'a, &'static str> {
        names.validate()?;
        let held = self
            .custody
            .iter()
            .map(|(id, held)| {
                Ok((
                    names.account(*id)?,
                    (names.member(held.owner)?, held.units, held.cost),
                ))
            })
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        Ok((self.method, held))
    }

    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn archive(&self) -> Archive {
        Archive {
            schema_version: 1,
            method: self.method,
            custody: self.accounts().collect(),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    method: BasisMethod,
    custody: Vec<(AccountId, Custody)>,
}
impl Archive {
    /// Accounting evidence for IRC §988; treatment remains separately admitted.
    pub fn restore(&self) -> Result<Book, &'static str> {
        if self.schema_version != 1 {
            return Err("unsupported CAD cash archive");
        }
        let custody: BTreeMap<_, _> = self.custody.iter().copied().collect();
        if custody.len() != self.custody.len() {
            return Err("duplicate CAD cash custody");
        }
        Book::from_opening(self.method, custody)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn dollars<C: domain::currency::CurrencyTag>(n: i64) -> Currency<C> {
        Currency::new(Decimal::from(n))
    }
    fn fixture(units: i64, cost: i64) -> (Book, AccountId, AccountId) {
        let a = AccountId::new();
        let b = AccountId::new();
        let owner = MemberId::new();
        (
            Book::from_opening(
                BasisMethod::ConsistentProRataBankAccounts,
                BTreeMap::from([
                    (
                        a,
                        Custody {
                            owner,
                            units: dollars(units),
                            cost: dollars(cost),
                        },
                    ),
                    (
                        b,
                        Custody {
                            owner,
                            units: dollars(0),
                            cost: dollars(0),
                        },
                    ),
                ]),
            )
            .unwrap(),
            a,
            b,
        )
    }
    #[test]
    fn regulation_pro_rata_example_in_the_supported_currency() {
        // Same arithmetic as Reg.1.988-2(a)(2)(iii)(B)(2), in CAD instead of CHF.
        let (mut book, a, _) = fixture(1000, 500);
        for cost in [25, 24, 25, 26] {
            book.acquire(a, dollars(50), dollars(cost)).unwrap();
        }
        let disposition = book.dispose(a, dollars(500), dollars(300)).unwrap();
        assert_eq!(disposition.cost, dollars(250));
        assert_eq!(disposition.gain, dollars(50));
        assert_eq!(book.custody(a).unwrap().units, dollars(700));
        assert_eq!(book.custody(a).unwrap().cost, dollars(350));
    }
    #[test]
    fn transfers_and_partial_disposals_conserve_cost_through_roundtrips() {
        let (mut book, a, b) = fixture(3, 1);
        book.transfer(a, b, dollars(1)).unwrap();
        let carried = book.custody(b).unwrap().cost;
        assert_eq!(book.custody(a).unwrap().cost + carried, dollars(1));
        book = book.archive().restore().unwrap();
        book.transfer(b, a, dollars(1)).unwrap();
        let mut disposed = dollars(0);
        for _ in 0..3 {
            disposed = disposed + book.dispose(a, dollars(1), dollars(1)).unwrap().cost;
        }
        assert_eq!(disposed, dollars(1));
        assert_eq!(book.custody(a).unwrap().cost, dollars(0));
        assert_eq!(book.custody(a).unwrap().units, dollars(0));
    }
    #[test]
    fn cent_debits_leave_rounding_in_the_account_until_the_final_debit() {
        let (mut book, a, b) = fixture(3, 1);
        book.transfer(a, b, Currency::new(Decimal::new(1000, 3)))
            .unwrap();
        assert_eq!(book.custody(b).unwrap().cost.amount(), Decimal::new(33, 2));
        let next = book.dispose(a, dollars(1), dollars(1)).unwrap();
        assert_eq!(next.cost.amount(), Decimal::new(33, 2));
        assert_eq!(next.gain.amount(), Decimal::new(67, 2));
        let last = book.dispose(a, dollars(1), dollars(1)).unwrap();
        assert_eq!(last.cost.amount(), Decimal::new(34, 2));
        assert_eq!(book.custody(a).unwrap().cost, dollars(0));
    }

    #[test]
    fn fractional_custody_is_never_rounded_to_cents_for_a_debit() {
        let (mut book, a, b) = fixture(1, 1);
        book.transfer(a, b, Currency::new(Decimal::new(999, 3)))
            .unwrap();
        let tiny = Decimal::new(1, 3);
        assert_eq!(book.custody(a).unwrap().units.amount(), tiny);
        assert_eq!(book.custody(a).unwrap().cost.amount(), tiny);
        let last = book.dispose(a, Currency::new(tiny), dollars(0)).unwrap();
        assert_eq!(last.cost.amount(), tiny);
        assert_eq!(book.custody(a).unwrap().units, dollars(0));
        assert_eq!(book.custody(a).unwrap().cost, dollars(0));

        let (mut book, a, _) = fixture(0, 0);
        book.acquire(a, dollars(2), Currency::new(tiny)).unwrap();
        let half = book.dispose(a, dollars(1), dollars(0)).unwrap();
        assert_eq!(half.cost.amount(), Decimal::new(5, 4));
        assert_eq!(book.custody(a).unwrap().cost, half.cost);
    }

    #[test]
    fn errors_never_partially_move_cash_or_cost() {
        let (mut book, a, b) = fixture(100, 70);
        let original = book.clone();
        assert!(book.dispose(a, dollars(101), dollars(80)).is_err());
        assert!(book.dispose(a, dollars(1), dollars(-1)).is_err());
        assert!(book.transfer(a, b, dollars(101)).is_err());
        assert!(book.acquire(a, dollars(0), dollars(1)).is_err());
        assert_eq!(book, original);
        book.custody.get_mut(&b).unwrap().owner = MemberId::new();
        let original = book.clone();
        assert!(book.transfer(a, b, dollars(1)).is_err());
        assert_eq!(book, original);
    }

    #[test]
    fn inherited_basis_adjusts_up_or_down_only_for_decedent_and_is_atomic() {
        for cost in [200, 900] {
            let (mut book, a, empty) = fixture(1000, cost);
            let from = book.custody(a).unwrap().owner;
            let to = MemberId::new();
            let survivor = AccountId::new();
            let own = Custody {
                owner: to,
                units: dollars(100),
                cost: dollars(50),
            };
            book.custody.insert(survivor, own);
            let before = book.clone();
            assert!(book.inherit_owner_at_fmv(from, from, Decimal::ONE).is_err());
            assert!(book.inherit_owner_at_fmv(from, to, Decimal::ZERO).is_err());
            assert!(book.inherit_owner_at_fmv(from, to, Decimal::MAX).is_err());
            assert!(
                book.inherit_owner_at_fmv(MemberId::new(), to, Decimal::ONE)
                    .is_err()
            );
            assert_eq!(book, before);
            let affected = book
                .inherit_owner_at_fmv(from, to, Decimal::new(75, 2))
                .unwrap();
            assert_eq!(
                affected
                    .into_iter()
                    .collect::<std::collections::BTreeSet<_>>(),
                [a, empty].into()
            );
            assert_eq!(
                book.custody(a).unwrap(),
                Custody {
                    owner: to,
                    units: dollars(1000),
                    cost: dollars(750)
                }
            );
            assert_eq!(
                book.custody(empty).unwrap(),
                Custody {
                    owner: to,
                    units: dollars(0),
                    cost: dollars(0)
                }
            );
            assert_eq!(book.custody(survivor).unwrap(), own);
            let mut restored = book.archive().restore().unwrap();
            let sold = restored.dispose(a, dollars(100), dollars(80)).unwrap();
            assert_eq!(sold.owner, to);
            assert_eq!(sold.cost, dollars(75));
            assert_eq!(sold.gain, dollars(5));
        }
    }
}
