//! Explicit within-security liquidation policy. Account/sleeve sourcing and
//! security exposure remain upstream decisions. This module chooses quantities;
//! realization and both jurisdictions' gain accounting stay in `realization`.
//! Highest US basis is a declared heuristic, not a claim to minimize household
//! tax (holding periods, Canadian tax, credits and replacement rules can matter).
use crate::{
    portfolio_state::{PricingUnits, Sleeve},
    realization::LotDecrement,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LotSelection {
    #[default]
    Proportional,
    /// Sell the highest USD basis per dollar of proceeds within EACH security.
    /// Ties sell the oldest adjusted holding period, then oldest purchase,
    /// then book order. This is not an account-wide sale of selected stocks.
    UsHighestBasisWithinSecurity,
}
impl LotSelection {
    pub fn is_proportional(&self) -> bool {
        *self == Self::Proportional
    }
}

pub struct SelectedLots {
    pub sold: Vec<LotDecrement>,
}

/// Preserve the same fraction of each security's VALUE. Relative quote weights
/// need not be equal across lots; comparing raw unit basis would be wrong when
/// a legacy book uses different unit scales for the same security.
pub fn select(
    sleeve: &Sleeve,
    retained_fraction: f64,
    policy: LotSelection,
) -> Result<SelectedLots, &'static str> {
    let quantities = retained_quantities(sleeve, retained_fraction, policy)?;
    let mut sold = Vec::new();
    for (lot, quantity) in sleeve.lots.iter().zip(quantities) {
        let shares = lot.quantity - quantity;
        if shares > 0. {
            sold.push(LotDecrement {
                lot_id: lot.id,
                shares,
            });
        }
    }
    Ok(SelectedLots { sold })
}

/// Retained quantities computed directly, not by subtracting a nearly full
/// sale. A tax payment can leave less than one ULP of the original holding.
fn retained_quantities(
    sleeve: &Sleeve,
    retained_fraction: f64,
    policy: LotSelection,
) -> Result<Vec<f64>, &'static str> {
    if !retained_fraction.is_finite() || !(0. ..=1.).contains(&retained_fraction) {
        return Err("invalid retained fraction");
    }
    let mut ids = BTreeSet::new();
    let mut groups = BTreeMap::<&str, Vec<usize>>::new();
    for (i, lot) in sleeve.lots.iter().enumerate() {
        if !ids.insert(lot.id)
            || !lot.quantity.is_finite()
            || lot.quantity < 0.
            || !lot.price_weight.is_finite()
            || lot.price_weight <= 0.
            || !lot.basis.us_per_unit.is_finite()
            || !lot.basis.ca_per_unit.is_finite()
            || !((lot.basis.us_per_unit / lot.price_weight).is_finite())
            || !(lot.quantity * lot.price_weight).is_finite()
            || (lot.quantity > 0. && lot.quantity * lot.price_weight == 0.)
            || lot.symbol.as_str().trim().is_empty()
        {
            return Err("invalid lot selection book");
        }
        groups.entry(lot.symbol.as_str()).or_default().push(i);
    }
    let mut quantities = vec![0.; sleeve.lots.len()];
    if policy.is_proportional() || retained_fraction == 0. || retained_fraction == 1. {
        for (q, lot) in quantities.iter_mut().zip(&sleeve.lots) {
            *q = lot.quantity * retained_fraction;
        }
    } else {
        for mut indices in groups.into_values() {
            let units = indices
                .iter()
                .fold(PricingUnits::default(), |sum, i| {
                    let l = &sleeve.lots[*i];
                    sum.adding(l.quantity * l.price_weight)
                })
                .total();
            if !units.is_finite() {
                return Err("lot selection value overflow");
            }
            // Keep lowest basis first, reversing the declared sale tie order.
            // Runtime UUIDs never determine an economic choice.
            indices.sort_by(|a, b| {
                let x = &sleeve.lots[*a];
                let y = &sleeve.lots[*b];
                (x.basis.us_per_unit / x.price_weight)
                    .total_cmp(&(y.basis.us_per_unit / y.price_weight))
                    .then_with(|| y.acquired_at.cmp(&x.acquired_at))
                    .then_with(|| y.purchased_at.cmp(&x.purchased_at))
                    .then_with(|| b.cmp(a))
            });
            let target = units * retained_fraction;
            if units > 0. && target == 0. {
                return Err("retained security value underflow");
            }
            // The target and its running remainder use the same compensated
            // pricing arithmetic as custody valuation. Repeated naive subtraction
            // otherwise drifts with lot count and changes the requested exposure.
            let mut remaining = PricingUnits::default().adding(target);
            for i in indices {
                let lot = &sleeve.lots[i];
                let available = lot.quantity * lot.price_weight;
                let value = remaining.total();
                if value >= available {
                    quantities[i] = lot.quantity;
                    remaining = remaining.adding(-available);
                } else if value > 0. {
                    quantities[i] = (value / lot.price_weight).min(lot.quantity);
                    break;
                } else {
                    break;
                }
            }
        }
    }
    Ok(quantities)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::RuntimeLot;
    use domain::id::LotId;
    use domain::{asset_class::AssetClass, symbol::Symbol, time::Date};
    fn date(day: u32) -> Date {
        Date::from_ymd(2020, 1, day).unwrap()
    }
    fn lot(symbol: &str, quantity: f64, weight: f64, basis: f64, day: u32) -> RuntimeLot {
        RuntimeLot {
            fund_history: None,
            id: LotId::new(),
            symbol: Symbol::new(symbol),
            quantity,
            price_weight: weight,
            basis: portfolio::LotBasis {
                us_per_unit: basis,
                ca_per_unit: basis * 2.,
            },
            acquired_at: date(day),
            purchased_at: Some(date(day)),
            asset_class: AssetClass::Equity,
        }
    }
    fn book() -> Sleeve {
        Sleeve::new(
            400.,
            vec![
                lot("A", 10., 1., 5., 1),
                lot("A", 5., 2., 30., 2),
                lot("B", 4., 1., 9., 1),
                lot("B", 4., 4., 16., 2),
            ],
        )
    }
    struct Picked {
        retained: BTreeMap<LotId, f64>,
        sold: Vec<LotDecrement>,
    }
    fn pick(sleeve: &Sleeve, fraction: f64, policy: LotSelection) -> Result<Picked, &'static str> {
        let quantities = retained_quantities(sleeve, fraction, policy)?;
        Ok(Picked {
            retained: sleeve
                .lots
                .iter()
                .zip(quantities)
                .map(|(lot, q)| (lot.id, q))
                .collect(),
            sold: select(sleeve, fraction, policy)?.sold,
        })
    }
    const HIGHEST: LotSelection = LotSelection::UsHighestBasisWithinSecurity;
    #[test]
    fn preserves_each_security_value_while_selecting_us_basis_per_dollar() {
        let s = book();
        let p = pick(&s, 0.5, HIGHEST).unwrap();
        assert_eq!(p.retained[&s.lots[0].id], 10.);
        assert_eq!(p.retained[&s.lots[1].id], 0.);
        // B's 16-dollar basis represents 4 units: it is lower per dollar
        // than the other B lot's 9, despite having the larger raw unit basis.
        assert_eq!(p.retained[&s.lots[2].id], 0.);
        assert_eq!(p.retained[&s.lots[3].id], 2.5);
        for fraction in [0., 0.01, 0.25, 0.9, 1.] {
            let p = pick(&s, fraction, HIGHEST).unwrap();
            for symbol in ["A", "B"] {
                let rows: Vec<_> = s
                    .lots
                    .iter()
                    .filter(|l| l.symbol.as_str() == symbol)
                    .collect();
                let before: f64 = rows.iter().map(|l| l.quantity * l.price_weight).sum();
                let after: f64 = rows
                    .iter()
                    .map(|l| p.retained[&l.id] * l.price_weight)
                    .sum();
                assert!((after - before * fraction).abs() < 1e-12);
                assert!(
                    rows.iter()
                        .filter(|l| p.retained[&l.id] > 0. && p.retained[&l.id] < l.quantity)
                        .count()
                        <= 1
                );
            }
        }
    }
    #[test]
    fn selected_quantities_use_the_existing_dual_basis_realization() {
        let s = book();
        let p = pick(&s, 0.5, HIGHEST).unwrap();
        let r = crate::realization::realize_selected_lots_at_fx(&s, &p.sold, date(3), 0.5).unwrap();
        assert!(
            (r.sells
                .iter()
                .map(|l| l.quantity * l.unit_proceeds)
                .sum::<f64>()
                - 200.)
                .abs()
                < 1e-12
        );
        // A sells 5 @20 with USD basis30; B sells 4 @10 with basis9
        // and 1.5 @40 with basis16. One shared native gain calculation.
        assert!(
            (r.sells.iter().map(|l| l.tax.us_gain).sum::<f64>() - (-50. + 4. + 36.)).abs() < 1e-12
        );
        assert!(
            (r.sells.iter().map(|l| l.tax.ca_gain).sum::<f64>() - 2. * (-50. + 4. + 36.)).abs()
                < 1e-12
        );
    }
    #[test]
    fn ties_use_holding_age_and_book_order_never_random_ids() {
        let mut s = book();
        s.lots = vec![
            lot("A", 1., 1., 2., 1),
            lot("A", 1., 1., 2., 2),
            lot("A", 1., 1., 2., 2),
        ];
        let p = pick(&s, 0.5, HIGHEST).unwrap();
        assert_eq!(
            s.lots.iter().map(|l| p.retained[&l.id]).collect::<Vec<_>>(),
            vec![0., 0.5, 1.]
        );
        for l in &mut s.lots {
            l.id = LotId::new();
        }
        let p = pick(&s, 0.5, HIGHEST).unwrap();
        assert_eq!(
            s.lots.iter().map(|l| p.retained[&l.id]).collect::<Vec<_>>(),
            vec![0., 0.5, 1.]
        );
    }
    #[test]
    fn tiny_retained_positions_are_computed_directly() {
        let s = book();
        let p = pick(&s, 1e-30, HIGHEST).unwrap();
        assert!(p.retained[&s.lots[0].id] > 0.);
        assert!(p.retained[&s.lots[3].id] > 0.);
        assert_eq!(1. - 1e-30, 1.); // subtracting a rounded sale would lose these.
    }
    #[test]
    fn fragmented_security_preserves_the_requested_value_without_drift() {
        // 4096 tenths represent exactly 409.6 pricing units. Selecting a lot
        // policy must not change the requested security allocation as its
        // history becomes fragmented into many individually ordinary lots.
        let mut sleeve = book();
        sleeve.lots = (0..4096).map(|_| lot("A", 0.1, 1., 1., 1)).collect();
        sleeve.set_value(409.6);
        for fraction in [0.01, 0.1, 0.5, 0.9, 0.99] {
            let selected = pick(&sleeve, fraction, HIGHEST).unwrap();
            let mut retained = sleeve.clone();
            for lot in &mut retained.lots {
                lot.quantity = selected.retained[&lot.id];
            }
            let expected = 409.6 * fraction;
            assert!(
                (retained.pricing_units() - expected).abs() <= 409.6 * 8. * f64::EPSILON,
                "fraction {fraction}: retained {}, expected {expected}",
                retained.pricing_units()
            );
        }
    }

    #[test]
    fn malformed_inputs_do_not_produce_partial_selections() {
        let s = book();
        for f in [f64::NAN, f64::INFINITY, -0.1, 1.1] {
            assert!(pick(&s, f, HIGHEST).is_err());
        }
        for field in ["quantity", "weight", "basis", "id", "overflow"] {
            let mut bad = s.clone();
            match field {
                "quantity" => bad.lots[0].quantity = -1.,
                "weight" => bad.lots[0].price_weight = 0.,
                "basis" => bad.lots[0].basis.ca_per_unit = f64::NAN,
                "id" => bad.lots[0].id = bad.lots[1].id,
                _ => {
                    bad.lots[0].quantity = f64::MAX;
                    bad.lots[0].price_weight = 2.;
                }
            }
            assert!(pick(&bad, 0.5, HIGHEST).is_err(), "{field}");
        }
        assert_eq!(LotSelection::default(), LotSelection::Proportional);
        assert!(serde_json::from_str::<LotSelection>("\"tax_optimal\"").is_err());
    }
}
