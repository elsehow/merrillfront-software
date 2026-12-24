//! Record gross pay separately from spendable income. Each currency is
//! translated at the start of the month when the person earns it.
use super::Ledger;
use serde::Deserialize;

/// Monthly real gross wages. The two fields are separate payments, not
/// translations of the same payment. A month off work has two zeros.
#[derive(Clone, Copy, Debug, Default, PartialEq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Wages {
    pub usd: f64,
    pub cad: f64,
}

impl Wages {
    pub fn valid(self) -> bool {
        [self.usd, self.cad]
            .iter()
            .all(|v| v.is_finite() && *v >= 0.)
    }
}

impl Ledger {
    /// The owners' gross pay of the month in nominal cents of each currency.
    pub(super) fn wages(&self, pay: Option<[Wages; 2]>) -> [[u64; 2]; 2] {
        pay.expect("missing wages for this month").map(|wage| {
            assert!(wage.valid(), "invalid monthly gross pay");
            [wage.usd, wage.cad].map(|real| self.cents(real))
        })
    }
}
