//! Individual capital transactions in foreign currency. Eligibility and source
//! cost accounting belong to the transaction emitter. No business/income FX,
//! trusts, unrealized marks or property identity are inferred by this function.
//! Authority: ITA §39(1.1)(b),(c), annual net currency gains/losses less C$200.
//! <https://laws-lois.justice.gc.ca/eng/acts/I-3.3/section-39.html>
use crate::arithmetic::Scalar;
use rust_decimal::Decimal;

pub mod usd_cash;

/// Net all qualifying currencies and accounts for ONE individual/year before
/// applying the nominal allowance. Return signed gross capital gain/loss;
/// ordinary capital inclusion and loss carryforward are applied downstream.
/// Numeric and symbolic tax calculations share this arithmetic (ITA §39(1.1)).
pub fn annual_individual_gain<S: Scalar>(net_nominal_cad: S) -> S {
    let allowance = S::constant(Decimal::from(200));
    (net_nominal_cad.clone() - allowance.clone()).positive()
        - (S::constant(Decimal::ZERO) - net_nominal_cad - allowance).positive()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn allowance_applies_to_the_net_in_both_directions_before_inclusion() {
        for (net, result) in [
            (-1000, -800),
            (-201, -1),
            (-200, 0),
            (-199, 0),
            (0, 0),
            (199, 0),
            (200, 0),
            (201, 1),
            (1000, 800),
        ] {
            assert_eq!(
                annual_individual_gain(Decimal::from(net)),
                Decimal::from(result)
            );
        }
    }
}
