//! The approved future-home ownership assumption, connected to the shared US
//! basis/exclusion engine. This is tax history only; housing cash, loan balances
//! and actual funding remain exclusively in sim::housing_accounting::Book.
use domain::id::MemberId;
use sim::housing_accounting::{HomeSaleTax, Month};
use std::collections::{BTreeMap, BTreeSet};
use tax::us::home_sale::Residence;

pub mod archive;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct History {
    homes: BTreeMap<String, Residence>,
    owners: BTreeSet<MemberId>,
    last_exclusion: Option<usize>,
}
impl History {
    pub fn new(owners: BTreeSet<MemberId>) -> Self {
        assert_eq!(
            owners.len(),
            2,
            "future-home assumption requires the two spouses"
        );
        Self {
            owners,
            ..Self::default()
        }
    }
    /// Pure proposal. Commit the returned history only after the matching home
    /// purchase/payment has been funded by the actual native account fold.
    pub fn prepare(
        &self,
        month: usize,
        quote: &Month,
        alive: &BTreeSet<MemberId>,
    ) -> (Self, Vec<HomeSaleTax>) {
        let mut next = self.clone();
        let remaining: BTreeSet<_> = self.owners.intersection(alive).copied().collect();
        assert!(!remaining.is_empty(), "no living home owner");
        if remaining.len() < self.owners.len() {
            assert_eq!((self.owners.len(), remaining.len()), (2, 1));
            for (key, home) in &mut next.homes {
                home.inherit_spousal_half(month, quote.valuations()[key]);
            }
        }
        next.owners = remaining;
        for purchase in quote.acquisitions() {
            let basis = purchase.purchase_price_usd + purchase.purchase_costs_usd;
            assert!(
                next.homes
                    .insert(
                        purchase.key.clone(),
                        Residence::purchase(month, basis, next.owners.len())
                    )
                    .is_none()
            );
        }
        let mut assessed = Vec::new();
        for sale in quote.sales() {
            let home = next
                .homes
                .remove(&sale.key)
                .expect("missing home tax history");
            assert_eq!(month - home.opened, sale.months_owned);
            let tax = home.assess(month, sale.amount_realized_usd, next.last_exclusion);
            if tax.exclusion_used_usd > 0. {
                next.last_exclusion = Some(month);
            }
            assessed.push(HomeSaleTax {
                key: sale.key.clone(),
                member: *next.owners.first().unwrap(),
                adjusted_basis_usd: tax.adjusted_basis_usd,
                exclusion_used_usd: tax.exclusion_used_usd,
                us_short_term_usd: tax.taxable_short_usd,
                us_long_term_usd: tax.taxable_long_usd,
            });
        }
        (next, assessed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::{currency::Currency, time::Date};
    use sim::{
        housing_accounting::{Book, HomeChoice, World},
        mortgage::{Mortgage, RateConvention},
    };

    fn restored(history: &History, book: &Book) -> History {
        let bytes = serde_json::to_vec(&book.archive()).unwrap();
        let saved: sim::housing_accounting::archive::Archive =
            serde_json::from_slice(&bytes).unwrap();
        let book = saved.restore().unwrap();
        let bytes = serde_json::to_vec(&history.archive()).unwrap();
        let saved: archive::Archive = serde_json::from_slice(&bytes).unwrap();
        let result = saved.restore(&book).unwrap();
        assert_eq!(&result, history);
        assert_eq!(serde_json::to_vec(&result.archive()).unwrap(), bytes);
        result
    }
    fn home(key: &str, month: usize) -> HomeChoice {
        HomeChoice {
            key: key.into(),
            price_cad: 1_000_000.,
            carrying_cad: 0.,
            closing_cad: 0.,
            selling_fraction: 0.,
            service_cad: 2000.,
            rate_spread: 0.,
            mortgage: Mortgage::new(
                Currency::from_f64(800_000.),
                300,
                60,
                RateConvention::Monthly,
                Date::from_ymd(2026 + (month / 12) as i32, (month % 12 + 1) as u32, 1).unwrap(),
            ),
        }
    }
    #[test]
    fn archived_residence_must_match_funded_home_and_exclusion_clock() {
        use serde_json::json;
        let owners = BTreeSet::from([MemberId::new(), MemberId::new()]);
        let history = History::new(owners.clone());
        let empty = Book::default();
        restored(&history, &empty);
        let quote = empty.prepare(
            0,
            World {
                cad_to_usd: 1.,
                house_return: 0.,
                government_annual_rate: 0.,
            },
            Some(home("family:r1", 0)),
        );
        let (history, _) = history.prepare(0, &quote, &owners);
        let due = quote.cash_due_usd();
        let book = quote.settle(due).0;
        assert!(history.archive().restore(&empty).is_err());
        assert!(
            History::new(owners.clone())
                .archive()
                .restore(&book)
                .is_err()
        );
        let value = serde_json::to_value(history.archive()).unwrap();
        for (path, replacement) in [
            ("/schema_version", json!(2)),
            ("/homes/0/0", json!("other-home")),
            ("/homes/0/1/opened", json!(1)),
            ("/last_exclusion", json!(1)),
            ("/owners", json!([])),
            ("/owners", json!([owners.first().unwrap()])),
        ] {
            let mut changed = value.clone();
            *changed.pointer_mut(path).unwrap() = replacement;
            let saved: archive::Archive = serde_json::from_value(changed).unwrap();
            assert!(saved.restore(&book).is_err(), "{path}");
        }
        let mut changed = value;
        let homes = changed["homes"].as_array_mut().unwrap();
        homes.push(homes[0].clone());
        assert!(
            serde_json::from_value::<archive::Archive>(changed)
                .unwrap()
                .restore(&book)
                .is_err()
        );
        restored(&history, &book);
    }
    #[test]
    fn proposed_purchase_is_not_committed_and_survivor_sale_uses_inherited_basis() {
        let a = MemberId::new();
        let b = MemberId::new();
        let both = BTreeSet::from([a, b]);
        let survivor = BTreeSet::from([b]);
        let mut history = History::new(both.clone());
        let mut book = Book::default();
        for month in 0..=85 {
            let quote = book.prepare(
                month,
                World {
                    cad_to_usd: 1.,
                    government_annual_rate: 0.,
                    // Each month's return marks the home at its close: it
                    // opens month 60 at $1.6M and month 85 at $2M.
                    house_return: if month == 59 {
                        0.6
                    } else if month == 84 {
                        0.25
                    } else {
                        0.
                    },
                },
                (month < 85).then(|| home("family:r1", month)),
            );
            let (next, assessments) =
                history.prepare(month, &quote, if month < 60 { &both } else { &survivor });
            if month == 0 {
                assert!(history.homes.is_empty(), "proposal mutated actual history");
                assert_eq!(next.homes["family:r1"].basis_usd(), 1_000_000.);
            }
            if month == 60 {
                assert_eq!(next.homes["family:r1"].basis_usd(), 1_300_000.);
            }
            if month == 85 {
                assert_eq!(assessments.len(), 1);
                let sale = &assessments[0];
                assert_eq!(sale.member, b);
                assert_eq!(sale.adjusted_basis_usd, 1_300_000.);
                assert_eq!(sale.exclusion_used_usd, 250_000.);
                assert_eq!(sale.us_long_term_usd, 450_000.);
                assert_eq!(sale.us_short_term_usd, 0.);
                assert!(
                    quote.sale_proceeds_usd() < 2_000_000.,
                    "mortgage must still be repaid"
                );
                assert!(next.homes.is_empty());
            } else {
                assert!(assessments.is_empty());
            }
            let due = quote.cash_due_usd();
            book = quote.with_sale_tax(assessments).settle(due).0;
            history = restored(&next, &book);
        }
        // A subsequent purchase belongs entirely to the survivor, not to the
        // original couple, and cannot reuse an exclusion claimed last month.
        let quote = book.prepare(
            86,
            World {
                cad_to_usd: 1.,
                house_return: 0.,
                government_annual_rate: 0.,
            },
            Some(home("empty_nest:r1", 86)),
        );
        let (next, _) = history.prepare(86, &quote, &survivor);
        let sale = next.homes["empty_nest:r1"].assess(110, 1_600_000., next.last_exclusion);
        assert_eq!(sale.exclusion_used_usd, 250_000.);
        assert_eq!(sale.taxable_long_usd, 350_000.);
    }
    #[test]
    fn nominal_home_basis_and_inheritance_do_not_move_with_the_us_deflator() {
        use sim::housing_accounting::{HousingPrices, HousingValuation};
        let a = MemberId::new();
        let b = MemberId::new();
        let both = BTreeSet::from([a, b]);
        let survivor = BTreeSet::from([b]);
        let mut history = History::new(both.clone());
        let mut book = Book::default();
        for month in 0..=37 {
            let fx = if month == 37 { 1.2 } else { 1. };
            let opening = HousingPrices::new(
                if month == 0 { 1. } else { 3. },
                if month == 0 { 1. } else { 2. },
                fx,
            )
            .unwrap();
            let quote = book.prepare_nominal(
                month,
                World {
                    cad_to_usd: fx,
                    house_return: 0.,
                    government_annual_rate: 0.,
                },
                (month < 37).then(|| home("family:r1", month)),
                HousingValuation {
                    opening,
                    closing: HousingPrices::new(3., 2., fx).unwrap(),
                },
            );
            let (next, tax) =
                history.prepare(month, &quote, if month < 12 { &both } else { &survivor });
            if month == 0 {
                assert_eq!(next.homes["family:r1"].basis_usd(), 1_000_000.);
            }
            if month == 12 {
                // Nominal home value 2m at death; decedent half steps to 1m.
                // Survivor's original half remains 500k, regardless of US CPI3.
                assert_eq!(next.homes["family:r1"].basis_usd(), 1_500_000.);
            }
            if month == 37 {
                let t = &tax[0];
                assert_eq!(t.adjusted_basis_usd, 1_500_000.);
                assert_eq!(t.exclusion_used_usd, 250_000.);
                assert_eq!(t.us_long_term_usd, 650_000.); // 2mCAD * FX1.2 - basis - exclusion
                assert_eq!(t.us_short_term_usd, 0.);
            }
            let due = quote.cash_due_usd();
            book = quote.with_sale_tax(tax).settle(due).0;
            history = restored(&next, &book);
        }
    }
}
