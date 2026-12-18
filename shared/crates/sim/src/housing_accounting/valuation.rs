//! Explicit transaction and closing units for the nominal housing ledger.
//! Both CPIs and nominal FX must come from the same sampled calendar. This
//! module converts units; it does not infer missing prices or sample returns.
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "RawPrices")]
pub struct HousingPrices {
    usd_price_level: f64,
    cad_price_level: f64,
    cad_to_usd: f64,
}

#[derive(Deserialize)]
struct RawPrices {
    usd_price_level: f64,
    cad_price_level: f64,
    cad_to_usd: f64,
}
impl TryFrom<RawPrices> for HousingPrices {
    type Error = &'static str;
    fn try_from(raw: RawPrices) -> Result<Self, Self::Error> {
        Self::new(raw.usd_price_level, raw.cad_price_level, raw.cad_to_usd)
            .ok_or("housing price levels and nominal FX must be finite and positive")
    }
}
impl HousingPrices {
    pub fn new(usd_price_level: f64, cad_price_level: f64, cad_to_usd: f64) -> Option<Self> {
        [usd_price_level, cad_price_level, cad_to_usd]
            .iter()
            .all(|v| v.is_finite() && *v > 0.)
            .then_some(Self {
                usd_price_level,
                cad_price_level,
                cad_to_usd,
            })
    }
    pub fn usd_price_level(self) -> f64 {
        self.usd_price_level
    }
    pub fn cad_price_level(self) -> f64 {
        self.cad_price_level
    }
    pub fn cad_to_usd(self) -> f64 {
        self.cad_to_usd
    }
    pub fn accounting(self) -> cashflow::accounting::AccountingValuation {
        cashflow::accounting::AccountingValuation::new(
            rust_decimal::Decimal::from_f64_retain(self.usd_price_level).unwrap(),
            rust_decimal::Decimal::from_f64_retain(self.cad_to_usd).unwrap(),
        )
        .expect("housing prices are valid")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "RawValuation")]
pub struct HousingValuation {
    pub opening: HousingPrices,
    pub closing: HousingPrices,
}
#[derive(Deserialize)]
struct RawValuation {
    opening: HousingPrices,
    closing: HousingPrices,
}
impl TryFrom<RawValuation> for HousingValuation {
    type Error = &'static str;
    fn try_from(raw: RawValuation) -> Result<Self, Self::Error> {
        let value = Self {
            opening: raw.opening,
            closing: raw.closing,
        };
        value
            .valid()
            .then_some(value)
            .ok_or("one monthly housing observation must use one nominal FX")
    }
}
impl HousingValuation {
    pub fn valid(self) -> bool {
        self.opening.cad_to_usd == self.closing.cad_to_usd
    }
}

#[cfg(test)]
mod tests {}
