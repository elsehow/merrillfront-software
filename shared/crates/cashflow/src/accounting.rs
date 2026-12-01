//! Source-state valuation of an accounting observation. This records units and
//! exchange rates, not tax rules. It must come from the state that priced the
//! transaction; a calendar-month lookup cannot distinguish pre/post growth.
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "RawValuation")]
pub struct AccountingValuation {
    #[serde(with = "domain::decimal_serde")]
    usd_price_level: Decimal,
    #[serde(with = "domain::decimal_serde")]
    cad_to_usd: Decimal,
}

#[derive(Deserialize)]
struct RawValuation {
    #[serde(with = "domain::decimal_serde")]
    usd_price_level: Decimal,
    #[serde(with = "domain::decimal_serde")]
    cad_to_usd: Decimal,
}

impl TryFrom<RawValuation> for AccountingValuation {
    type Error = &'static str;
    fn try_from(raw: RawValuation) -> Result<Self, Self::Error> {
        Self::new(raw.usd_price_level, raw.cad_to_usd)
            .ok_or("accounting price and exchange rate must be positive")
    }
}

impl AccountingValuation {
    pub fn new(usd_price_level: Decimal, cad_to_usd: Decimal) -> Option<Self> {
        (usd_price_level > Decimal::ZERO && cad_to_usd > Decimal::ZERO).then_some(Self {
            usd_price_level,
            cad_to_usd,
        })
    }
    pub fn usd_price_level(self) -> Decimal {
        self.usd_price_level
    }
    pub fn cad_to_usd(self) -> Decimal {
        self.cad_to_usd
    }
}

/// Valuation of authored cashflows at their occurrence date. Unlike a recorded
/// accounting fact, a today's-CAD budget may preserve Canadian purchasing power.
/// Source-priced tax facts always retain their own USD-numeraire price level.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "StoredCashflowValuation")]
pub struct CashflowValuation {
    accounting: AccountingValuation,
    cad_price_level: Option<Decimal>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredCashflowValuation {
    accounting: AccountingValuation,
    cad_price_level: Option<Decimal>,
}
impl TryFrom<StoredCashflowValuation> for CashflowValuation {
    type Error = &'static str;
    fn try_from(stored: StoredCashflowValuation) -> Result<Self, Self::Error> {
        match stored.cad_price_level {
            None => Ok(Self::common_usd(stored.accounting)),
            Some(price) => Self::local_cad(stored.accounting, price)
                .ok_or("invalid archived local CAD price level"),
        }
    }
}
impl CashflowValuation {
    /// Explicit compatibility contract: all real cashflows use US inflation.
    pub fn common_usd(accounting: AccountingValuation) -> Self {
        Self {
            accounting,
            cad_price_level: None,
        }
    }
    /// Today's CAD is indexed by Canadian CPI; totals remain today's USD.
    pub fn local_cad(accounting: AccountingValuation, cad_price_level: Decimal) -> Option<Self> {
        (cad_price_level > Decimal::ZERO).then_some(Self {
            accounting,
            cad_price_level: Some(cad_price_level),
        })
    }
    pub fn accounting(self) -> AccountingValuation {
        self.accounting
    }
    pub fn usd_price_level(self) -> Decimal {
        self.accounting.usd_price_level()
    }
    pub fn cad_to_usd(self) -> Decimal {
        self.accounting.cad_to_usd()
    }
    pub fn cad_price_level(self) -> Option<Decimal> {
        self.cad_price_level
    }

    /// Index used ONLY for an unpriced occurrence. Recorded source-valued facts
    /// bypass this policy in the annual assembler. Tax-only real observations
    /// are expressed in the existing USD reporting numeraire, including CAD gains.
    pub fn index(self, facets: &crate::FacetBag) -> Decimal {
        if facets.currency == crate::CurrencyFacet::Cad
            && facets.category != crate::CategoryFacet::TaxObservation
        {
            self.cad_price_level.unwrap_or(self.usd_price_level())
        } else {
            self.usd_price_level()
        }
    }
    pub fn nominal_amount(self, amount: Decimal, facets: &crate::FacetBag) -> Decimal {
        if facets.path_dependence == crate::PathDependenceFacet::Nominal {
            amount
        } else {
            amount * self.index(facets)
        }
    }
    pub fn real_usd(self, amount: Decimal, facets: &crate::FacetBag) -> Decimal {
        let nominal = self.nominal_amount(amount, facets);
        let fx = if facets.currency == crate::CurrencyFacet::Cad {
            self.cad_to_usd()
        } else {
            Decimal::ONE
        };
        nominal * fx / self.usd_price_level()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
    };
    fn facets(currency: CurrencyFacet, nominal: bool) -> FacetBag {
        FacetBag {
            category: CategoryFacet::Income,
            currency,
            path_dependence: if nominal {
                PathDependenceFacet::Nominal
            } else {
                PathDependenceFacet::Independent
            },
            tax: TaxFacet::EmploymentSalary,
            social_insurance: SocialInsuranceFacet::None,
        }
    }
    #[test]
    fn local_purchasing_power_and_fixed_nominal_contracts_have_distinct_units() {
        let a = AccountingValuation::new(Decimal::from(2), Decimal::new(5, 1)).unwrap();
        let p = CashflowValuation::local_cad(a, Decimal::from(3)).unwrap();
        for (currency, nominal, expected_nominal, expected_real) in [
            (CurrencyFacet::Cad, false, 300, 75),
            (CurrencyFacet::Cad, true, 100, 25),
            (CurrencyFacet::Usd, false, 200, 100),
            (CurrencyFacet::Usd, true, 100, 50),
        ] {
            let f = facets(currency, nominal);
            assert_eq!(
                p.nominal_amount(Decimal::from(100), &f),
                Decimal::from(expected_nominal)
            );
            assert_eq!(
                p.real_usd(Decimal::from(100), &f),
                Decimal::from(expected_real)
            );
        }
        let mut observed = facets(CurrencyFacet::Cad, false);
        observed.category = CategoryFacet::TaxObservation;
        assert_eq!(
            p.nominal_amount(Decimal::from(100), &observed),
            Decimal::from(200)
        );
        assert!(CashflowValuation::local_cad(a, Decimal::ZERO).is_none());
        assert!(CashflowValuation::local_cad(a, Decimal::NEGATIVE_ONE).is_none());
    }
}
