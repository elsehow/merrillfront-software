//! Explicit monetary units at the simulation/tax boundary. Tax records and
//! carryforwards are nominal; the portfolio uses purchasing-power dollars.
//! A price level is a conversion, not an instruction to index a tax rule.

use domain::currency::{Currency, CurrencyTag};
use rust_decimal::Decimal;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PriceLevel(Decimal);

impl PriceLevel {
    pub const BASE: Self = Self(Decimal::ONE);

    pub fn new(value: Decimal) -> Option<Self> {
        (value > Decimal::ZERO).then_some(Self(value))
    }

    pub fn value(self) -> Decimal {
        self.0
    }

    pub fn nominal<C: CurrencyTag>(self, real: Currency<C>) -> Currency<C> {
        Currency::new(real.amount() * self.0)
    }

    pub fn real<C: CurrencyTag>(self, nominal: Currency<C>) -> Currency<C> {
        Currency::new(nominal.amount() / self.0)
    }
}

impl serde::Serialize for PriceLevel {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        domain::decimal_serde::serialize(&self.0, s)
    }
}
impl<'de> serde::Deserialize<'de> for PriceLevel {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let value = domain::decimal_serde::deserialize(d)?;
        Self::new(value).ok_or_else(|| serde::de::Error::custom("price level must be positive"))
    }
}

/// Declared indices for each jurisdiction's indexed tables. These are not
/// payment prices; the policy supplies each country's indexing assumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TableIndices {
    pub us: PriceLevel,
    pub ca: PriceLevel,
    /// None preserves the historical explicitly shared federal/provincial policy.
    /// New separate-table policies record the provincial index here.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bc: Option<PriceLevel>,
}
impl TableIndices {
    pub fn bc_index(self) -> PriceLevel {
        self.bc.unwrap_or(self.ca)
    }
    pub const BASE: Self = Self {
        bc: None,
        us: PriceLevel::BASE,
        ca: PriceLevel::BASE,
    };
}
impl From<PriceLevel> for TableIndices {
    fn from(shared: PriceLevel) -> Self {
        Self {
            bc: None,
            us: shared,
            ca: shared,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{Currency, USD};

    #[test]
    fn table_policy_roundtrips_and_rejects_nonpositive_indices() {
        let policy = AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2026,
            opening_index: TableIndices {
                bc: None,
                us: PriceLevel::BASE,
                ca: PriceLevel::new(Decimal::new(125, 2)).unwrap(),
            },
        };
        let encoded = serde_json::to_value(policy).unwrap();
        assert_eq!(encoded["opening_index"]["ca"], "1.25");
        assert_eq!(
            serde_json::from_value::<AnnualOpeningTableIndex>(encoded.clone()).unwrap(),
            policy
        );
        for invalid in ["0", "-1"] {
            let mut value = encoded.clone();
            value["opening_index"]["ca"] = serde_json::json!(invalid);
            assert!(serde_json::from_value::<AnnualOpeningTableIndex>(value).is_err());
        }
    }

    #[test]
    fn table_policy_preserves_legacy_archive_and_binds_new_schedule() {
        let legacy = serde_json::json!({"opening_year":2026,
            "opening_index":{"us":"1", "ca":"1"}});
        let mut policy: AnnualOpeningTableIndex = serde_json::from_value(legacy.clone()).unwrap();
        assert_eq!(serde_json::to_value(policy).unwrap(), legacy);
        policy.bc_indexation = BcTableIndexation::Freeze2027Through2030;
        let explicit = serde_json::to_value(policy).unwrap();
        assert_ne!(explicit, legacy);
        assert_eq!(explicit["bc_indexation"], "freeze2027_through2030");
        assert_eq!(
            serde_json::from_value::<AnnualOpeningTableIndex>(explicit).unwrap(),
            policy
        );
        let mut separate = TableIndices::BASE;
        separate.bc = Some(PriceLevel::new(Decimal::new(125, 2)).unwrap());
        let encoded = serde_json::to_value(separate).unwrap();
        assert_eq!(encoded["bc"], "1.25");
        assert_eq!(
            serde_json::from_value::<TableIndices>(encoded).unwrap(),
            separate
        );
    }

    #[test]
    fn inflation_and_deflation_roundtrip_and_invalid_levels_fail() {
        assert!(PriceLevel::new(Decimal::ZERO).is_none());
        assert!(PriceLevel::new(-Decimal::ONE).is_none());
        for value in [Decimal::new(5, 1), Decimal::ONE, Decimal::from(2)] {
            let p = PriceLevel::new(value).unwrap();
            let amount = Currency::<USD>::new(Decimal::from(12345));
            assert_eq!(p.real(p.nominal(amount)), amount);
        }
    }

    #[test]
    fn bc_freeze_resumes_without_catchup_and_keeps_local_currency() {
        use cashflow::accounting::{AccountingValuation, CashflowValuation};
        let policy = AnnualOpeningTableIndex {
            opening_year: 2026,
            opening_index: TableIndices::BASE,
            bc_indexation: BcTableIndexation::Freeze2027Through2030,
        };
        // No January 2026: this is a supported midyear opening. Canadian
        // inflation is deliberately different from the US price level.
        let prices = [
            (2027, 110),
            (2028, 120),
            (2029, 140),
            (2030, 160),
            (2031, 200),
            (2032, 190),
            (2033, 209),
        ]
        .into_iter()
        .map(|(year, ca)| {
            (
                cashflow::YearMonth::new(year, 1).unwrap(),
                CashflowValuation::local_cad(
                    AccountingValuation::new(Decimal::from(3), Decimal::ONE).unwrap(),
                    Decimal::new(ca, 2),
                )
                .unwrap(),
            )
        })
        .collect();
        assert_eq!(policy.index(2026, &prices), TableIndices::BASE);
        for year in 2027..=2030 {
            let index = policy.index(year, &prices);
            assert_eq!(index.us.value(), Decimal::from(3));
            assert_eq!(index.bc_index(), PriceLevel::BASE);
            assert!(index.ca.value() > Decimal::ONE);
        }
        assert_eq!(
            policy.index(2031, &prices).bc_index().value(),
            Decimal::new(125, 2)
        );
        // Deflation does not lower tax tables; next year's 10% is applied once.
        assert_eq!(
            policy.index(2032, &prices).bc_index().value(),
            Decimal::new(125, 2)
        );
        assert_eq!(
            policy.index(2033, &prices).bc_index().value(),
            Decimal::new(1375, 3)
        );
        let mut invalid = policy;
        invalid.opening_year = 2028;
        assert!(!invalid.valid());
        invalid = policy;
        invalid.opening_index.bc = Some(PriceLevel::new(Decimal::from(2)).unwrap());
        assert!(!invalid.valid());
    }
}

/// Explicit future-table assumption: indexed tables follow the tax year's
/// opening local price level. The starting year's indices must be supplied (a
/// mid-year opening does not reconstruct January CPI). This is a model policy,
/// not statutory CPI lags or a forecast of wage-indexed contribution ceilings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnnualOpeningTableIndex {
    #[serde(default, skip_serializing_if = "BcTableIndexation::is_shared")]
    pub bc_indexation: BcTableIndexation,
    pub opening_year: i32,
    pub opening_index: TableIndices,
}

/// Historical archives retain their original shared-index assumption. Current
/// 2026 native exports select the legislated BC freeze explicitly, binding it
/// into the policy identity before any worlds are generated.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BcTableIndexation {
    #[default]
    SharedCanadianIndex,
    Freeze2027Through2030,
}
impl BcTableIndexation {
    pub fn is_shared(&self) -> bool {
        *self == Self::SharedCanadianIndex
    }
}

impl AnnualOpeningTableIndex {
    pub fn valid(self) -> bool {
        self.bc_indexation.is_shared()
            || (self.opening_year == 2026 && self.opening_index.bc_index() == PriceLevel::BASE)
    }

    pub fn index(
        self,
        year: i32,
        prices: &std::collections::BTreeMap<
            cashflow::YearMonth,
            cashflow::accounting::CashflowValuation,
        >,
    ) -> TableIndices {
        assert!(
            self.valid(),
            "BC freeze requires explicit 2026 opening tables"
        );
        if year <= self.opening_year {
            assert!(
                year >= self.opening_year - 1,
                "tax year predates opening policy"
            );
            return self.opening_index;
        }
        let january = cashflow::YearMonth::new(year, 1).expect("valid January tax year");
        let occurrence = prices.get(&january).expect("missing January table index");
        let bc = match self.bc_indexation {
            BcTableIndexation::SharedCanadianIndex => None,
            BcTableIndexation::Freeze2027Through2030 => {
                // BC ITA s.4.52(4.25): 2026 levels through 2030. Afterwards use
                // the declared January CAD inflation approximation, WITHOUT
                // catch-up inflation from the frozen years. As with statutory
                // indexation, a year of deflation never reduces the tables.
                // This does not claim to reproduce statutory CPI lag/rounding.
                let cad_price = |year| {
                    let january = cashflow::YearMonth::new(year, 1).unwrap();
                    let p = prices
                        .get(&january)
                        .expect("missing January BC table index");
                    p.cad_price_level().unwrap_or(p.usd_price_level())
                };
                let mut value = Decimal::ONE;
                for next in 2031..=year {
                    value *= (cad_price(next) / cad_price(next - 1)).max(Decimal::ONE);
                }
                Some(PriceLevel::new(value).unwrap())
            }
        };
        TableIndices {
            bc,
            us: PriceLevel::new(occurrence.usd_price_level()).unwrap(),
            // Common-USD callers explicitly choose shared indexing; local-CAD
            // callers always carry their own observed/forecast Canadian price.
            ca: PriceLevel::new(
                occurrence
                    .cad_price_level()
                    .unwrap_or(occurrence.usd_price_level()),
            )
            .unwrap(),
        }
    }
}
