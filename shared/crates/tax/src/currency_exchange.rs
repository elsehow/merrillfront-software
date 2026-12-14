//! Settlement between bound investment CAD and capital USD cash accounts.
use crate::{
    ca::currency::usd_cash,
    quantity::{ExactCurrency, ExactUnits, cents_as_decimal},
    us::currency as cad_cash,
};
use domain::{currency::Currency, id::AccountId, time::Date};
use rust_decimal::Decimal;

/// Whole nominal cents to sell from one owner's bound account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exchange {
    SellCad(u64),
    SellUsd(u64),
}

pub enum Disposition {
    Cad(cad_cash::Disposition),
    Usd(usd_cash::Disposition),
}

impl Disposition {
    pub fn tax_observation(self, id: smol_str::SmolStr, at: Date) -> cashflow::CashflowEvent {
        match self {
            Self::Cad(disposition) => disposition.investment_tax_observation(id, at),
            Self::Usd(disposition) => disposition.tax_observation(id, at),
        }
    }
}

impl Exchange {
    /// Both books post together. The destination basis is the actual amount
    /// sold, and the taxable proceeds are the actual amount bought.
    pub fn settle(
        self,
        from: AccountId,
        to: AccountId,
        cad_book: &mut cad_cash::Book,
        usd_book: &mut usd_cash::Book,
        cad_to_usd: Decimal,
    ) -> Result<Disposition, &'static str> {
        if from == to {
            return Err("exchange needs distinct bound cash accounts");
        }
        let (cad, usd, sold, inverse) = match self {
            Self::SellCad(cents) => (from, to, cents, false),
            Self::SellUsd(cents) => (to, from, cents, true),
        };
        let bought = crate::engine::figures::exchange_cents(sold, cad_to_usd, inverse)
            .and_then(|amount| u64::try_from(amount).ok())
            .filter(|amount| *amount > 0)
            .ok_or("exchange requires positive representable proceeds")?;
        let cad_held = cad_book.custody(cad)?;
        let usd_held = usd_book.custody(usd)?;
        let same_owner = cad_held.owner == usd_held.owner;
        if let (Some(cad_pos), Some(usd_pos)) = (
            cad_cash::Book::exchange_position(cad_held),
            usd_book.exchange_position(&usd_held),
        ) {
            let (source, target) = if inverse {
                (usd_pos, cad_pos)
            } else {
                (cad_pos, usd_pos)
            };
            let exchanged = books::exchange_currency(source, target, same_owner, sold, bought)
                .ok_or("exchange exceeds custody, ownership, or cents book limits")?;
            let units = cents_as_decimal(sold);
            let proceeds = cents_as_decimal(bought);
            let cost = cents_as_decimal(exchanged.basis_sold);
            let gain = Decimal::from_i128_with_scale(exchanged.gain, 2);
            if inverse {
                usd_book.post_exchange(usd, usd_held.owner, exchanged.source);
                cad_book.post_exchange(cad, cad_held.owner, exchanged.target);
                return Ok(Disposition::Usd(usd_cash::Disposition {
                    account: usd,
                    owner: usd_held.owner,
                    units: ExactCurrency::new(ExactUnits::from_decimal(units)),
                    proceeds: Currency::new(proceeds),
                    cost: Currency::new(cost),
                    gain: Currency::new(gain),
                }));
            }
            cad_book.post_exchange(cad, cad_held.owner, exchanged.source);
            usd_book.post_exchange(usd, usd_held.owner, exchanged.target);
            return Ok(Disposition::Cad(cad_cash::Disposition {
                account: cad,
                owner: cad_held.owner,
                units: Currency::new(units),
                proceeds: Currency::new(proceeds),
                cost: Currency::new(cost),
                gain: Currency::new(gain),
            }));
        }

        // The representability check never rounds custody or historical cost.
        // Fractional and wider positions keep the exact-quantity book path.
        if !same_owner {
            return Err("exchange cannot change ownership");
        }
        let sold = cents_as_decimal(sold);
        let bought = cents_as_decimal(bought);
        let mut cad_stage = cad_book.clone();
        let mut usd_stage = usd_book.clone();
        let disposition = if inverse {
            let disposition = usd_stage.dispose(usd, Currency::new(sold), Currency::new(bought))?;
            cad_stage.acquire(cad, Currency::new(bought), Currency::new(sold))?;
            Disposition::Usd(disposition)
        } else {
            let disposition = cad_stage.dispose(cad, Currency::new(sold), Currency::new(bought))?;
            usd_stage.acquire(usd, Currency::new(bought), Currency::new(sold))?;
            Disposition::Cad(disposition)
        };
        *cad_book = cad_stage;
        *usd_book = usd_stage;
        Ok(disposition)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::id::MemberId;

    fn fixture() -> (
        cad_cash::Book,
        usd_cash::Book,
        AccountId,
        AccountId,
        AccountId,
        MemberId,
    ) {
        let owner = MemberId::new();
        let cad = AccountId::new();
        let usd = AccountId::new();
        let other_usd = AccountId::new();
        let cad_book = cad_cash::Book::from_opening(
            cad_cash::BasisMethod::ConsistentProRataBankAccounts,
            [(
                cad,
                cad_cash::Custody {
                    owner,
                    units: Currency::zero(),
                    cost: Currency::zero(),
                },
            )]
            .into(),
        )
        .unwrap();
        let usd_book = usd_cash::Book::from_opening(
            [(usd, 1), (other_usd, 3)]
                .map(|(id, cents)| {
                    (
                        id,
                        usd_cash::Custody {
                            owner,
                            units: Currency::new(cents_as_decimal(cents)),
                        },
                    )
                })
                .into(),
            &[(owner, Currency::new(cents_as_decimal(2)))].into(),
        )
        .unwrap();
        (cad_book, usd_book, cad, usd, other_usd, owner)
    }

    #[test]
    fn exchange_distinguishes_account_custody_and_owner_pool_and_keeps_basis_cents() {
        let (mut cad_book, mut usd_book, cad, usd, other_usd, owner) = fixture();
        let before = (cad_book.clone(), usd_book.clone());
        assert!(
            Exchange::SellUsd(2)
                .settle(usd, cad, &mut cad_book, &mut usd_book, Decimal::ONE)
                .is_err()
        );
        assert_eq!((&cad_book, &usd_book), (&before.0, &before.1));
        let Disposition::Usd(disposition) = Exchange::SellUsd(1)
            .settle(usd, cad, &mut cad_book, &mut usd_book, Decimal::ONE)
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(disposition.cost.amount(), Decimal::ZERO);
        assert_eq!(disposition.gain.amount(), cents_as_decimal(1));
        assert!(usd_book.custody(usd).unwrap().units.amount().is_zero());
        assert_eq!(
            usd_book.owner_cost(owner).unwrap().amount(),
            cents_as_decimal(2)
        );
        assert_eq!(
            cad_book.custody(cad).unwrap().cost.amount(),
            cents_as_decimal(1)
        );
        let saved = serde_json::to_string(&usd_book.archive()).unwrap();
        let restored: usd_cash::archive::Archive = serde_json::from_str(&saved).unwrap();
        let mut usd_book = restored.restore().unwrap();
        assert_eq!(
            usd_book.owner_cost(owner).unwrap().amount(),
            cents_as_decimal(2)
        );
        let Disposition::Usd(last) = Exchange::SellUsd(3)
            .settle(other_usd, cad, &mut cad_book, &mut usd_book, Decimal::ONE)
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(last.cost.amount(), cents_as_decimal(2));
        assert_eq!(usd_book.owner_cost(owner).unwrap().amount(), Decimal::ZERO);
    }

    #[test]
    fn exchange_refuses_to_change_owners() {
        let (_, mut usd_book, cad, usd, _, _) = fixture();
        let mut cad_book = cad_cash::Book::from_opening(
            cad_cash::BasisMethod::ConsistentProRataBankAccounts,
            [(
                cad,
                cad_cash::Custody {
                    owner: MemberId::new(),
                    units: Currency::zero(),
                    cost: Currency::zero(),
                },
            )]
            .into(),
        )
        .unwrap();
        let before = (cad_book.clone(), usd_book.clone());
        assert!(
            Exchange::SellUsd(1)
                .settle(usd, cad, &mut cad_book, &mut usd_book, Decimal::ONE)
                .is_err()
        );
        assert_eq!((cad_book, usd_book), before);
    }

    #[test]
    fn exchange_keeps_fractional_usd_while_crediting_and_debiting_whole_cents() {
        let (mut cad_book, mut usd_book, cad, usd, _, _) = fixture();
        let tiny = Decimal::new(1, 28);
        usd_book
            .acquire(usd, Currency::new(tiny), Currency::zero())
            .unwrap();
        Exchange::SellUsd(1)
            .settle(usd, cad, &mut cad_book, &mut usd_book, Decimal::ONE)
            .unwrap();
        assert_eq!(
            usd_book.custody(usd).unwrap().units.amount().to_decimal(),
            Some(tiny)
        );
        Exchange::SellCad(1)
            .settle(cad, usd, &mut cad_book, &mut usd_book, Decimal::ONE)
            .unwrap();
        assert_eq!(
            usd_book.custody(usd).unwrap().units.amount().to_string(),
            "0.0100000000000000000000000001"
        );
    }
}
