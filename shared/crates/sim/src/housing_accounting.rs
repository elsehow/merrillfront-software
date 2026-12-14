//! Cash and service receipts for the shared housing continuation. Housing
//! costs use the ordinary account/lot withdrawal fold; the receipt classifies
//! that funded cash without debiting it again. Sale proceeds are capital,
//! never an earned-income or taxable-income stream.
use crate::{
    PortfolioState,
    action::{AllocationDecision, WithdrawalDecision},
};
use domain::time::Timestamp;
use serde::{Deserialize, Serialize};

mod book;
mod v1;
mod valuation;
pub use book::archive;
pub use book::{Book, HomeChoice, Month, World};
pub use valuation::{HousingPrices, HousingValuation};

/// The discrete home actually occupied this month. A purchase is not evidence
/// that this home will still be occupied in a later month or calendar year.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Occupancy {
    pub phase: String,
    pub rung: u8,
    pub owned: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HousingObservation {
    /// Full essential budget after replacing authored rent with the selected
    /// home's cash requirements. Includes capital required this month.
    pub essential_demand_usd: f64,
    /// The selected housing forecast's flexible target, after removing housing
    /// premiums now funded through essential cash costs. Missing in schemas 1/2.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flexible_demand_usd: Option<f64>,
    /// None before/after the discrete housing phases; never inferred from an
    /// earlier purchase. A rent choice is recorded explicitly with owned=false.
    pub occupancy: Option<Occupancy>,
}

impl HousingObservation {
    pub fn valid(&self) -> bool {
        self.essential_demand_usd.is_finite()
            && self.essential_demand_usd >= 0.
            && self
                .flexible_demand_usd
                .is_none_or(|x| x.is_finite() && x >= 0.)
            && self.occupancy.as_ref().is_none_or(|o| !o.phase.is_empty())
    }
}

/// Asset disposition facts in the transaction's USD frame. Mortgage payoff is
/// deliberately absent: repaying borrowed principal does not reduce asset gain.
/// Tax eligibility/exclusions belong to the shared tax engine, not this book.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HomeSale {
    pub key: String,
    pub months_owned: usize,
    pub amount_realized_usd: f64,
    pub purchase_price_usd: f64,
    pub purchase_costs_usd: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HomeAcquisition {
    pub key: String,
    pub purchase_price_usd: f64,
    pub purchase_costs_usd: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HomeSaleTax {
    pub key: String,
    pub member: domain::id::MemberId,
    pub adjusted_basis_usd: f64,
    pub exclusion_used_usd: f64,
    pub us_short_term_usd: f64,
    pub us_long_term_usd: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HousingReceipt {
    /// None means historical real-CAD accounting with unknown source prices.
    /// Some means nominal CAD positions and nominal USD sale/basis/tax facts;
    /// cash and services are still in today's USD, priced at opening.
    pub valuation: Option<HousingValuation>,
    /// Cash included in the month's funded essential withdrawal: down payment,
    /// closing/carrying costs, mortgage payments and any funded sale deficiency.
    pub cash_cost_usd: f64,
    /// Capital received from selling the house, net of selling cost and debt.
    pub sale_proceeds_usd: f64,
    /// Comparable rent for the shelter actually delivered, in real USD.
    pub service_usd: f64,
    pub home_value_cad: f64,
    /// Includes the remaining liability after an underwater sale.
    pub mortgage_balance_cad: f64,
    /// Unfunded carrying bills, retained without modeled interest or late fees.
    pub unpaid_costs_cad: f64,
    pub observation: Option<HousingObservation>,
    pub sales: Vec<HomeSale>,
    pub acquisitions: Vec<HomeAcquisition>,
    pub sale_tax: Vec<HomeSaleTax>,
}

impl HousingReceipt {
    /// PortfolioState's legacy CAD slots are USD-deflated CAD amounts so its
    /// spot-FX multiplication remains today's USD, including negative equity.
    fn position_deflator(&self) -> f64 {
        self.valuation.map_or(1., |v| v.closing.usd_price_level())
    }

    pub fn valid(&self) -> bool {
        self.valuation.is_none_or(|v| v.valid())
            && [
                self.cash_cost_usd,
                self.sale_proceeds_usd,
                self.service_usd,
                self.home_value_cad,
                self.mortgage_balance_cad,
                self.unpaid_costs_cad,
            ]
            .iter()
            .all(|x| x.is_finite() && *x >= 0.0)
            && self
                .observation
                .as_ref()
                .is_none_or(HousingObservation::valid)
            && self.sales.iter().all(|s| {
                !s.key.is_empty()
                    && [
                        s.amount_realized_usd,
                        s.purchase_price_usd,
                        s.purchase_costs_usd,
                    ]
                    .iter()
                    .all(|n| n.is_finite() && *n >= 0.)
            })
            && self.acquisitions.iter().all(|a| {
                !a.key.is_empty()
                    && [a.purchase_price_usd, a.purchase_costs_usd]
                        .iter()
                        .all(|n| n.is_finite() && *n >= 0.)
            })
            && self
                .sale_tax
                .iter()
                .map(|a| &a.key)
                .collect::<std::collections::BTreeSet<_>>()
                .len()
                == self.sale_tax.len()
            && self.sale_tax.iter().all(|a| {
                self.sales.iter().any(|s| s.key == a.key)
                    && [
                        a.adjusted_basis_usd,
                        a.exclusion_used_usd,
                        a.us_short_term_usd,
                        a.us_long_term_usd,
                    ]
                    .iter()
                    .all(|n| n.is_finite() && *n >= 0.)
            })
    }

    /// Replace funded ownership cash costs with delivered shelter. Principal
    /// and down payment already remain in home equity and must not be rewarded
    /// again as consumption. Fees/interest reduce wealth; they are not services.
    ///
    /// `paid` is what the month's spending paid, which scoring reads. The cash
    /// costs are counted against it: when the accounts could not pay all the
    /// essential spending they were counted out of, the cash costs take what
    /// was paid, nothing else was consumed, and the rest is an essential
    /// shortfall, as other unpaid spending is. `None` only for an invalid
    /// receipt.
    pub fn consumption_usd(&self, paid: &WithdrawalDecision) -> Option<f64> {
        self.valid()
            .then(|| (paid.total().to_f64_lossy() - self.cash_cost_usd).max(0.0) + self.service_usd)
    }

    /// Whether the essential spending decided covers the cash costs this
    /// receipt counts out of it.
    fn funded_by(&self, decided: &WithdrawalDecision) -> bool {
        self.valid() && self.cash_cost_usd <= decided.essential.to_f64_lossy() + 0.01
    }
}

/// Atomic native account debit plus housing receipt. The policy supplies the
/// actual loan ledger's closing position, not a scheduled amortization balance.
/// The tax sequencer previews the same cash fold using `income_offset`, which
/// includes these sale proceeds. No second exogenous sale credit is permitted.
pub(crate) fn fold(
    prior: PortfolioState,
    withdrawal: &WithdrawalDecision,
    allocation: &AllocationDecision,
    t: Timestamp,
    cash_income_usd: f64,
    receipt: HousingReceipt,
) -> PortfolioState {
    assert!(receipt.funded_by(withdrawal), "unfunded housing receipt");
    assert!(cash_income_usd.is_finite() && cash_income_usd >= 0.0);
    let cash_in = cash_income_usd + receipt.sale_proceeds_usd;
    assert!(
        (withdrawal.income_offset.to_f64_lossy() - cash_in).abs() < 0.01,
        "housing sale cash must match the tax sequencer's funding view"
    );
    let mut next =
        crate::portfolio_state::consumption::fold(prior, withdrawal, allocation, t, cash_in);
    assert!(
        next.housing_receipt.is_none(),
        "multiple housing settlements in one turn"
    );
    next.set_housing_position(crate::portfolio_state::HousingPosition {
        home_value_cad: receipt.home_value_cad / receipt.position_deflator(),
        // Legacy net-worth storage has one liability slot; the receipt
        // preserves the loan/bill distinction for accounting and audit.
        mortgage_balance_cad: (receipt.mortgage_balance_cad + receipt.unpaid_costs_cad)
            / receipt.position_deflator(),
    });
    next.housing_receipt = Some(receipt);
    next
}

pub const VARIANT: &str = "HousingAccounting::Settled";
pub fn decode(env: &events::EventEnvelope) -> Result<HousingReceipt, events::CodecError> {
    if env.variant != VARIANT {
        return Err(events::CodecError::UnknownVariant(env.variant.clone()));
    }
    let mut receipt: HousingReceipt = match env.schema_version {
        1 => events::decode_payload::<v1::HousingReceiptV1>(env, VARIANT, 1).map(Into::into),
        2 => events::decode_payload(env, VARIANT, 2),
        3 => events::decode_payload(env, VARIANT, 3),
        version => Err(events::CodecError::UnsupportedSchemaVersion {
            variant: env.variant.clone(),
            version,
        }),
    }?;
    if env.schema_version < 3
        && let Some(observation) = &mut receipt.observation
    {
        // Older schemas did not establish this target. Never infer it from
        // an unknown field or from the authored pre-housing budget.
        observation.flexible_demand_usd = None;
    }
    Ok(receipt)
}

/// Preserve old receipt bytes: nominal positions use schema 2; explicit
/// post-housing flexible targets use schema 3.
pub fn encode(
    receipt: &HousingReceipt,
    id: domain::id::EventId,
    at: Timestamp,
    actor: events::Actor,
) -> events::EventEnvelope {
    assert!(receipt.valid(), "invalid housing receipt");
    if receipt
        .observation
        .as_ref()
        .is_some_and(|o| o.flexible_demand_usd.is_some())
    {
        events::encode_payload(receipt, VARIANT.into(), 3, id, at, at, actor)
    } else if receipt.valuation.is_some() {
        events::encode_payload(receipt, VARIANT.into(), 2, id, at, at, actor)
    } else {
        events::encode_payload(
            &v1::HousingReceiptV1::from(receipt),
            VARIANT.into(),
            1,
            id,
            at,
            at,
            actor,
        )
    }
}

/// The native FX/inflation-valued housing expense streams, grouped by the
/// compiler's stable category names. Source forecasts and current observations
/// use this same join; neither reconstructs rent from an initial dollar amount.
pub fn scheduled_expenses(
    log: &events::EventLog,
    view: &cashflow::CashflowView<'_>,
    window: cashflow::MfnWindow,
) -> std::collections::BTreeMap<String, Vec<f64>> {
    use std::collections::{BTreeMap, HashSet};
    let mut sources = BTreeMap::<String, HashSet<domain::id::EventId>>::new();
    for env in log
        .iter()
        .filter(|env| env.variant == "CashflowEvent::RecurringExpenseStarted")
    {
        if let Ok(cashflow::CashflowEvent::RecurringExpenseStarted { category, .. }) =
            cashflow::codec::decode(env)
            && category.starts_with("housing_")
        {
            sources
                .entry(category.to_string())
                .or_default()
                .insert(env.id);
        }
    }
    sources
        .into_iter()
        .map(|(name, ids)| {
            let values = view.sum_by_mfn(window, |f| {
                (f.is_essential() || f.is_flex()) && ids.contains(&f.source_event)
            });
            (name, values)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mortgage::{HousingLedger, Mortgage, MortgageLedger, RateConvention};
    use domain::{
        currency::{CAD, Currency, USD},
        time::Date,
    };
    use std::collections::BTreeMap;

    fn at() -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap())
    }
    fn home() -> HousingLedger {
        HousingLedger::purchased(
            100_000.,
            MortgageLedger::new(
                Mortgage::new(
                    Currency::<CAD>::from_f64(80_000.),
                    300,
                    60,
                    RateConvention::Monthly,
                    at().date(),
                ),
                0.06,
            ),
            20_000.,
        )
    }
    fn receipt(home: &HousingLedger, cash: f64, proceeds: f64) -> HousingReceipt {
        HousingReceipt {
            valuation: None,
            cash_cost_usd: cash,
            sale_proceeds_usd: proceeds,
            service_usd: 1000.,
            home_value_cad: home.value(),
            mortgage_balance_cad: home.debt(),
            unpaid_costs_cad: 0.,
            observation: None,
            sales: vec![],
            acquisitions: vec![],
            sale_tax: vec![],
        }
    }
    fn pay(book: PortfolioState, essential: f64, income: f64, h: HousingReceipt) -> PortfolioState {
        let w = WithdrawalDecision::single_account_default(
            Currency::<USD>::from_f64(essential),
            Currency::zero(),
            Currency::zero(),
        )
        .with_income_offset(Currency::from_f64(income + h.sale_proceeds_usd));
        fold(
            book,
            &w,
            &AllocationDecision {
                stock_fraction: 0.6,
                per_account: BTreeMap::new(),
            },
            at(),
            income,
            h,
        )
    }
    #[test]
    fn funded_down_payment_is_equity_not_consumption() {
        let home = home();
        let h = receipt(&home, 22_000., 0.); // down + closing costs
        let w = WithdrawalDecision::single_account_default(
            Currency::from_f64(22_500.),
            Currency::zero(),
            Currency::zero(),
        );
        assert_eq!(h.consumption_usd(&w), Some(1500.)); // shelter + other essentials
        let book = pay(PortfolioState::new(50_000., 0.6), 22_500., 0., h);
        assert!((book.total_balance() - 27_500.).abs() < 1e-6);
        assert!((book.net_worth_f64() - 47_500.).abs() < 1e-6);
        assert_eq!(
            book.housing_receipt.as_ref().unwrap().cash_cost_usd,
            22_000.
        );
    }
    #[test]
    fn only_funded_mortgage_cash_reduces_debt_and_cash_leaves_accounts_once() {
        let mut home = home();
        let paid = home.pay_month(200.); // interest 400; debt rises by 200
        assert_eq!(paid.closing_balance, 80_200.);
        let book = pay(
            PortfolioState::new(500., 0.6),
            350.,
            0.,
            receipt(&home, paid.cash_paid, 0.),
        );
        assert!((book.total_balance() - 150.).abs() < 1e-6);
        assert!((book.net_worth_f64() - 19_950.).abs() < 1e-6);
    }
    #[test]
    fn sale_proceeds_are_spendable_capital_not_duplicated_income() {
        let mut home = home();
        let sale = home.sell(0.05);
        let mut h = receipt(&home, 0., sale.cash_to_owner);
        h.service_usd = 0.;
        let book = pay(PortfolioState::new(500., 0.6), 1000., 200., h);
        assert!((book.total_balance() - 14_700.).abs() < 1e-6);
        assert!((book.net_worth_f64() - 14_700.).abs() < 1e-6);
        assert_eq!(book.housing().unwrap().home_value_cad, 0.);
    }
    #[test]
    fn sale_deficiency_survives_in_native_net_worth() {
        let mut home = home();
        home.mark(-0.5);
        let sale = home.sell(0.05);
        let paid = home.repay_deficiency(1000.);
        let mut h = receipt(&home, paid, sale.cash_to_owner);
        h.service_usd = 0.;
        let book = pay(PortfolioState::new(1500., 0.6), 1000., 0., h);
        assert!((book.total_balance() - 500.).abs() < 1e-6);
        assert!((book.net_worth_f64() + 31_000.).abs() < 1e-6);
    }
    #[test]
    #[should_panic(expected = "unfunded housing receipt")]
    fn claimed_cost_cannot_exceed_funded_essential_cash() {
        pay(
            PortfolioState::new(1000., 0.6),
            100.,
            0.,
            receipt(&home(), 200., 0.),
        );
    }
    proptest::proptest! {
        #[test]
        fn housing_receipt_schemas_roundtrip_without_inventing_source_prices(
            cash in 0f64..1_000_000., us in 0.1f64..10., ca in 0.1f64..10., fx in 0.1f64..2.
        ) {
            let actor = events::Actor::System(events::SystemActor::InitialPlanIngest);
            let id = domain::id::EventId::new();
            let old = receipt(&home(), cash, 0.);
            let frozen = events::encode_payload(&v1::HousingReceiptV1::from(&old), VARIANT.into(), 1, id, at(), at(), actor.clone());
            let decoded = decode(&frozen).unwrap();
            proptest::prop_assert_eq!(&decoded, &old);
            proptest::prop_assert!(decoded.valuation.is_none());
            proptest::prop_assert_eq!(encode(&old, id, at(), actor.clone()).payload, frozen.payload);
            let prices = HousingPrices::new(us, ca, fx).unwrap();
            let mut nominal = old;
            nominal.valuation = Some(HousingValuation { opening: prices, closing: prices });
            let encoded = encode(&nominal, id, at(), actor.clone());
            proptest::prop_assert_eq!(encoded.schema_version, 2);
            proptest::prop_assert_eq!(decode(&encoded).unwrap(), nominal.clone());
            nominal.observation = Some(HousingObservation {
                essential_demand_usd: cash,
                flexible_demand_usd: Some(cash / 2.),
                occupancy: None,
            });
            let encoded = encode(&nominal, id, at(), actor);
            proptest::prop_assert_eq!(encoded.schema_version, 3);
            proptest::prop_assert_eq!(decode(&encoded).unwrap(), nominal);
            let legacy = events::EventEnvelope { schema_version: 2, ..encoded };
            proptest::prop_assert_eq!(decode(&legacy).unwrap().observation.unwrap().flexible_demand_usd, None);
        }
    }
}
