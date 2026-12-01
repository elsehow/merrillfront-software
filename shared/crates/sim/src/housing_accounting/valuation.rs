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
    /// One conversion boundary for the housing controller and funded ledger.
    /// Decimal::to_f64 can double-round; parse the exact decimal representation
    /// so retained binary64 price clocks and quoted FX agree bit for bit.
    pub fn from_cashflow(value: cashflow::accounting::CashflowValuation) -> Self {
        let binary64 = |value: rust_decimal::Decimal| value.to_string().parse::<f64>().unwrap();
        Self::new(
            binary64(value.usd_price_level()),
            binary64(
                value
                    .cad_price_level()
                    .expect("nominal housing needs local CAD prices"),
            ),
            binary64(value.cad_to_usd()),
        )
        .unwrap()
    }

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
    /// The next month's opening price is this month's closing price. Both
    /// entries come from the runner's current observed/declared forecast map.
    pub fn from_cashflows(
        opening: cashflow::accounting::CashflowValuation,
        closing: cashflow::accounting::CashflowValuation,
    ) -> Self {
        let value = Self {
            opening: HousingPrices::from_cashflow(opening),
            closing: HousingPrices::from_cashflow(closing),
        };
        assert!(
            value.valid(),
            "housing closing forecast must retain current nominal FX"
        );
        value
    }

    pub fn valid(self) -> bool {
        self.opening.cad_to_usd == self.closing.cad_to_usd
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn retained_accounting_price_levels_round_trip_without_clock_drift() {
        use cashflow::accounting::{AccountingValuation, CashflowValuation};
        use rust_decimal::Decimal;
        let source = 1.244_987_635_322_906_3;
        let level = Decimal::from_f64_retain(source).unwrap();
        let accounting = AccountingValuation::new(level, Decimal::new(73, 2)).unwrap();
        let v = CashflowValuation::local_cad(accounting, level).unwrap();
        let result = HousingValuation::from_cashflows(v, v);
        assert_eq!(result.opening.usd_price_level(), source);
        assert_eq!(result.opening.cad_price_level(), source);
        assert_eq!(result.opening, result.closing);
    }

    #[test]
    fn quoted_and_accounted_fx_share_the_exact_decimal_conversion() {
        use super::super::{Book, World};
        use cashflow::accounting::{AccountingValuation, CashflowValuation};
        use rust_decimal::Decimal;
        for source in [0.711, 0.8625, 0.8693, 0.9982] {
            let fx = Decimal::from_f64_retain(source).unwrap();
            let accounting = AccountingValuation::new(Decimal::ONE, fx).unwrap();
            let occurrence = CashflowValuation::local_cad(accounting, Decimal::ONE).unwrap();
            let quoted = HousingPrices::from_cashflow(occurrence);
            let valuation = HousingValuation::from_cashflows(occurrence, occurrence);
            assert_eq!(quoted.cad_to_usd(), source);
            let month = Book::default().prepare_nominal(
                0,
                World {
                    cad_to_usd: quoted.cad_to_usd(),
                    house_return: 0.,
                    government_annual_rate: 0.,
                },
                None,
                valuation,
            );
            assert_eq!(month.valuation().unwrap().opening, quoted);
        }
    }
}
