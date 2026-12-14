//! One assessment-to-payment calculation for the live and reporting adapters.
//! Every field shares its input ledger's units; real projections require an
//! explicit payment price. Tax assessment formulas live in settle/threader.
use domain::currency::{CAD, Currency, ExchangeRate, USD};
use rust_decimal::Decimal;
use tax::{AnnualReturn, lines, numeraire::PriceLevel};

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Assessment {
    pub settlement: crate::YearSettlement,
    pub prepaid: Currency<USD>,
    pub earned_since_opening: Decimal,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compatibility_reason: Option<String>,
}
impl Assessment {
    pub fn from_nominal(
        settlement: &crate::threader::NominalSettlement,
        us: &AnnualReturn<USD>,
        ca: impl Iterator<Item = AnnualReturn<CAD>>,
        fx: ExchangeRate<CAD, USD>,
    ) -> Self {
        let mut assessment = Self::new(settlement.as_nominal().clone(), us, ca, fx);
        assessment.compatibility_reason = settlement.compatibility_reason().map(str::to_owned);
        assessment
    }

    pub fn new(
        settlement: crate::YearSettlement,
        us: &AnnualReturn<USD>,
        ca: impl Iterator<Item = AnnualReturn<CAD>>,
        fx: ExchangeRate<CAD, USD>,
    ) -> Self {
        Self {
            settlement,
            prepaid: us.opening_tax_paid
                + ca.map(|r| tax::fx::cad_to_usd_at(r.opening_tax_paid, fx))
                    .fold(Currency::zero(), |a, b| a + b),
            earned_since_opening: (us.line(lines::US_1040_LINE_1A).amount()
                + us.line(lines::US_1040_SCH_C_NET_PROFIT).amount()
                - us.opening_earned_income.amount())
            .max(Decimal::ZERO),
            compatibility_reason: None,
        }
    }
    pub fn withheld(&self, rate: Option<f64>) -> Currency<USD> {
        Currency::new(
            rate.and_then(|r| Decimal::try_from(r).ok())
                .unwrap_or_default()
                * self.earned_since_opening,
        )
    }
    pub fn net_due(&self, rate: Option<f64>) -> Currency<USD> {
        self.settlement.total() - self.prepaid - self.withheld(rate)
    }
    pub fn projection(
        &self,
        year: i32,
        rate: Option<f64>,
        price: PriceLevel,
    ) -> sim::tax_state::TaxYearProjection {
        sim::tax_state::TaxYearProjection {
            year,
            assessed: price.real(self.settlement.total()),
            prepaid: price.real(self.prepaid),
            withheld: price.real(self.withheld(rate)),
        }
    }
}
