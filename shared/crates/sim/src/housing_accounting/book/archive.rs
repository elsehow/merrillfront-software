//! Only settled housing books can be archived; a pending quote is not an
//! executed purchase or payment. Callers bind these bytes to the complete
//! continuation, its source inputs and the native engine identity.
use super::*;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredPosition {
    ledger: crate::mortgage::archive::Housing,
    terms: HomeChoice,
    opened: usize,
    unpaid_costs_cad: f64,
    purchase_fx: f64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    positions: Vec<(String, StoredPosition)>,
    last_month: Option<usize>,
    closing_prices: Option<HousingPrices>,
}

impl Book {
    pub fn archive(&self) -> Archive {
        Archive {
            schema_version: 1,
            positions: self
                .positions
                .iter()
                .map(|(key, p)| {
                    (
                        key.clone(),
                        StoredPosition {
                            ledger: crate::mortgage::archive::Housing::capture(&p.ledger),
                            terms: p.terms.clone(),
                            opened: p.opened,
                            unpaid_costs_cad: p.unpaid_costs_cad,
                            purchase_fx: p.purchase_fx,
                        },
                    )
                })
                .collect(),
            last_month: self.last_month,
            closing_prices: self.closing_prices,
        }
    }
}

impl Archive {
    pub fn restore(&self) -> Result<Book, &'static str> {
        if self.schema_version != 1
            || (self.last_month.is_none()
                && (!self.positions.is_empty() || self.closing_prices.is_some()))
        {
            return Err("invalid archived housing clock");
        }
        let mut positions = BTreeMap::new();
        let mut owned = 0;
        for (key, p) in &self.positions {
            let c = &p.terms;
            let elapsed = self
                .last_month
                .and_then(|m| m.checked_sub(p.opened))
                .ok_or("archived home acquired after the current month")?;
            if key != &c.key
                || key.trim().is_empty()
                || [
                    c.price_cad,
                    c.carrying_cad,
                    c.closing_cad,
                    c.service_cad,
                    p.unpaid_costs_cad,
                ]
                .iter()
                .any(|v| !v.is_finite() || *v < 0.)
                || !c.selling_fraction.is_finite()
                || !(0.0..=1.0).contains(&c.selling_fraction)
                || !c.rate_spread.is_finite()
                || !p.purchase_fx.is_finite()
                || p.purchase_fx <= 0.
                || c.mortgage.principal().to_f64_lossy() > c.price_cad
            {
                return Err("invalid archived housing terms or costs");
            }
            let ledger = p.ledger.restore(&c.mortgage, elapsed)?;
            owned += usize::from(ledger.is_owned());
            if positions
                .insert(
                    key.clone(),
                    Position {
                        ledger,
                        terms: c.clone(),
                        opened: p.opened,
                        unpaid_costs_cad: p.unpaid_costs_cad,
                        purchase_fx: p.purchase_fx,
                    },
                )
                .is_some()
            {
                return Err("duplicate archived home identity");
            }
        }
        if owned > 1 {
            return Err("archived book has multiple occupied homes");
        }
        Ok(Book {
            positions,
            last_month: self.last_month,
            closing_prices: self.closing_prices,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{housing_accounting::HousingValuation, mortgage::RateConvention};
    use domain::{currency::Currency, time::Date};
    use serde_json::json;

    fn home(key: &str) -> HomeChoice {
        HomeChoice {
            key: key.into(),
            price_cad: 100_000.,
            carrying_cad: 100.,
            closing_cad: 2000.,
            selling_fraction: 0.05,
            service_cad: 500.,
            rate_spread: 0.,
            mortgage: Mortgage::new(
                Currency::from_f64(80_000.),
                60,
                12,
                RateConvention::CanadianFixed,
                Date::from_ymd(2026, 1, 1).unwrap(),
            ),
        }
    }
    fn roundtrip(book: &Book) -> Book {
        let bytes = serde_json::to_vec(&book.archive()).unwrap();
        let saved: Archive = serde_json::from_slice(&bytes).unwrap();
        let copy = saved.restore().unwrap();
        assert_eq!(&copy, book);
        assert_eq!(serde_json::to_vec(&copy.archive()).unwrap(), bytes);
        copy
    }

    #[test]
    fn archive_retains_renewals_unpaid_bills_sale_deficiency_and_nominal_prices() {
        for nominal in [false, true] {
            let mut original = Book::default();
            let mut resumed = roundtrip(&original);
            let mut usd = 1.;
            let mut cad = 1.;
            for m in 0..80 {
                let fx = 0.73 + (m % 7) as f64 * 0.01;
                let prices = HousingValuation {
                    opening: HousingPrices::new(usd, cad, fx).unwrap(),
                    closing: HousingPrices::new(usd * 1.003, cad * 1.004, fx).unwrap(),
                };
                let world = World {
                    cad_to_usd: fx,
                    house_return: if m == 13 { -0.9 } else { 0.002 },
                    government_annual_rate: 0.03 + (m / 12) as f64 * 0.01,
                };
                let selected = match m {
                    0..=13 => Some(home("first")),
                    14..=39 => Some(home("second")),
                    _ => None,
                };
                let prepare = |book: &Book| {
                    if nominal {
                        book.prepare_nominal(m, world, selected.clone(), prices)
                    } else {
                        book.prepare(m, world, selected.clone())
                    }
                };
                let a = prepare(&original);
                let b = prepare(&resumed);
                assert_eq!(a.cash_due_usd(), b.cash_due_usd());
                assert_eq!(a.sale_proceeds_usd(), b.sale_proceeds_usd());
                assert_eq!(a.sales(), b.sales());
                let funded = a.upfront_usd() + (a.cash_due_usd() - a.upfront_usd()) * 0.4;
                let (next, expected) = a.settle(funded);
                let (copy, actual) = b.settle(funded);
                assert_eq!(actual, expected);
                assert_eq!(copy, next);
                if m == 14 {
                    assert_eq!(copy.positions.len(), 2);
                    assert!(actual.unpaid_costs_cad > 0.);
                }
                original = next;
                resumed = roundtrip(&copy);
                usd = prices.closing.usd_price_level();
                cad = prices.closing.cad_price_level();
            }
        }
    }

    #[test]
    fn archive_rejects_inconsistent_home_loan_and_clock() {
        let quote = Book::default().prepare(
            0,
            World {
                cad_to_usd: 0.75,
                house_return: 0.,
                government_annual_rate: 0.04,
            },
            Some(home("home")),
        );
        let due = quote.cash_due_usd();
        let book = quote.settle(due).0;
        let value = serde_json::to_value(book.archive()).unwrap();
        for (path, replacement) in [
            ("/schema_version", json!(2)),
            ("/last_month", json!(null)),
            ("/positions/0/1/opened", json!(1)),
            ("/positions/0/1/ledger/elapsed", json!(1)),
            ("/positions/0/1/ledger/monthly_rate", json!(-1.)),
            ("/positions/0/1/ledger/balance", json!(-1.)),
            ("/positions/0/1/ledger/payment", json!(-1.)),
            ("/positions/0/1/ledger/owned", json!(false)),
            ("/positions/0/1/ledger/contract/principal", json!("70000")),
            ("/positions/0/1/ledger/contract/term_months", json!(0)),
            ("/positions/0/1/terms/selling_fraction", json!(1.1)),
            ("/positions/0/1/terms/key", json!("different")),
            ("/positions/0/1/purchase_fx", json!(0.)),
            ("/positions/0/1/unpaid_costs_cad", json!(-1.)),
        ] {
            let mut changed = value.clone();
            *changed.pointer_mut(path).unwrap() = replacement;
            let result = serde_json::from_value::<Archive>(changed);
            assert!(
                result.is_err() || result.unwrap().restore().is_err(),
                "{path}"
            );
        }
        let mut changed = value;
        let rows = changed["positions"].as_array_mut().unwrap();
        rows.push(rows[0].clone());
        assert!(
            serde_json::from_value::<Archive>(changed)
                .unwrap()
                .restore()
                .is_err()
        );
        roundtrip(&book);
    }
}
