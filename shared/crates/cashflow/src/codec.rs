//! Codec for `CashflowEvent` ↔ `EventEnvelope`.
//!
//! Mirrors `crates/market/src/codec.rs`: namespaced
//! `"CashflowEvent::<Variant>"` strings and bincode payloads. Original events
//! remain schema 1. Accounting observations may use schema 2, preserving the
//! original event together with its source-state valuation. Ordinary decode
//! returns that same event; nominal accounting explicitly requests valuation.

use crate::CodecError;
use crate::event::CashflowEvent;
use domain::id::EventId;
use domain::time::Timestamp;
use events::{Actor, EventEnvelope};

const SCHEMA_VERSION: u32 = 1;
const ACCOUNTED_VERSION: u32 = 2;
// New variant, frozen version-1 payload. Existing enum discriminants and
// schema-1/2 records remain unchanged.
#[derive(serde::Serialize, serde::Deserialize)]
struct TaxRefundedV1 {
    year: crate::TaxYear,
    amount: domain::currency::Currency<domain::currency::USD>,
    refunded_at: domain::time::Date,
    valuation: crate::accounting::AccountingValuation,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct AccountedCashflow {
    event: CashflowEvent,
    valuation: crate::accounting::AccountingValuation,
}

fn can_carry_valuation(event: &CashflowEvent) -> bool {
    matches!(event, CashflowEvent::IncomeObserved { facets, .. }
        if facets.category == crate::CategoryFacet::TaxObservation)
        || matches!(
            event,
            CashflowEvent::TaxPaid { .. } | CashflowEvent::TaxRefunded { .. }
        )
}

/// One accounting fact, retaining its original real/nominal units and source
/// valuation. No extra income event is emitted and no cash movement is added.
pub fn encode_accounted(
    event: &CashflowEvent,
    valuation: crate::accounting::AccountingValuation,
    id: EventId,
    occurred_at: Timestamp,
    recorded_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    assert!(can_carry_valuation(event), "not an accounting observation");
    if let CashflowEvent::TaxRefunded {
        year,
        amount,
        refunded_at,
    } = event
    {
        return events::encode_payload(
            &TaxRefundedV1 {
                year: *year,
                amount: *amount,
                refunded_at: *refunded_at,
                valuation,
            },
            variant_string(event),
            1,
            id,
            occurred_at,
            recorded_at,
            actor,
        );
    }
    events::encode_payload(
        &AccountedCashflow {
            event: event.clone(),
            valuation,
        },
        variant_string(event),
        ACCOUNTED_VERSION,
        id,
        occurred_at,
        recorded_at,
        actor,
    )
}

pub fn encode(
    event: &CashflowEvent,
    id: EventId,
    occurred_at: Timestamp,
    recorded_at: Timestamp,
    actor: Actor,
) -> EventEnvelope {
    assert!(
        !matches!(event, CashflowEvent::TaxRefunded { .. }),
        "tax refunds require their actual credit valuation"
    );
    events::encode_payload(
        event,
        variant_string(event),
        SCHEMA_VERSION,
        id,
        occurred_at,
        recorded_at,
        actor,
    )
}

fn variant_string(event: &CashflowEvent) -> String {
    match event {
        CashflowEvent::TaxYearOpening { .. } => "CashflowEvent::TaxYearOpening",
        CashflowEvent::IncomeObserved { .. } => "CashflowEvent::IncomeObserved",
        CashflowEvent::ExpenseObserved { .. } => "CashflowEvent::ExpenseObserved",
        CashflowEvent::IncomePlanned { .. } => "CashflowEvent::IncomePlanned",
        CashflowEvent::ExpensePlanned { .. } => "CashflowEvent::ExpensePlanned",
        CashflowEvent::RecurringIncomeStarted { .. } => "CashflowEvent::RecurringIncomeStarted",
        CashflowEvent::RecurringIncomeModified { .. } => "CashflowEvent::RecurringIncomeModified",
        CashflowEvent::RecurringIncomeStopped { .. } => "CashflowEvent::RecurringIncomeStopped",
        CashflowEvent::RecurringExpenseStarted { .. } => "CashflowEvent::RecurringExpenseStarted",
        CashflowEvent::RecurringExpenseModified { .. } => "CashflowEvent::RecurringExpenseModified",
        CashflowEvent::RecurringExpenseStopped { .. } => "CashflowEvent::RecurringExpenseStopped",
        CashflowEvent::DisabilityInsuranceConfigured { .. } => {
            "CashflowEvent::DisabilityInsuranceConfigured"
        }
        CashflowEvent::HousingPurchaseConfigured { .. } => {
            "CashflowEvent::HousingPurchaseConfigured"
        }
        CashflowEvent::TaxPaid { .. } => "CashflowEvent::TaxPaid",
        CashflowEvent::TaxRefunded { .. } => "CashflowEvent::TaxRefunded",
    }
    .to_string()
}

pub fn decode(env: &EventEnvelope) -> Result<CashflowEvent, CodecError> {
    decode_with_valuation(env).map(|(event, _)| event)
}

/// Legacy observations have unknown valuation, never an invented unit price.
pub fn decode_with_valuation(
    env: &EventEnvelope,
) -> Result<
    (
        CashflowEvent,
        Option<crate::accounting::AccountingValuation>,
    ),
    CodecError,
> {
    if env.variant == "CashflowEvent::TaxRefunded" {
        let record: TaxRefundedV1 = events::decode_payload(env, "CashflowEvent::", 1)?;
        return Ok((
            CashflowEvent::TaxRefunded {
                year: record.year,
                amount: record.amount,
                refunded_at: record.refunded_at,
            },
            Some(record.valuation),
        ));
    }
    if env.schema_version != ACCOUNTED_VERSION {
        return events::decode_payload(env, "CashflowEvent::", SCHEMA_VERSION)
            .map(|event| (event, None));
    }
    let record: AccountedCashflow =
        events::decode_payload(env, "CashflowEvent::", ACCOUNTED_VERSION)?;
    if matches!(record.event, CashflowEvent::TaxRefunded { .. }) {
        return Err(CodecError::UnknownVariant(env.variant.clone()));
    }
    if !can_carry_valuation(&record.event) || variant_string(&record.event) != env.variant {
        return Err(CodecError::UnknownVariant(env.variant.clone()));
    }
    Ok((record.event, Some(record.valuation)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::event::{CashflowEvent, Period, RecurringChange, StopReason};
    use crate::facet::{
        CategoryFacet, CurrencyFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
    };
    use domain::currency::{Currency, USD};
    use domain::id::{EventId, MemberId, RecurringId};
    use domain::time::{Date, Timestamp};
    use events::{Actor, SamplerId, SystemActor};
    use proptest::prelude::*;
    use rust_decimal::Decimal;
    use smol_str::SmolStr;

    #[test]
    fn priced_refund_roundtrips_without_becoming_spendable_income_twice() {
        let date = Date::from_ymd(2028, 1, 1).unwrap();
        let event = CashflowEvent::TaxRefunded {
            year: crate::TaxYear(2027),
            amount: Currency::from_f64(80.),
            refunded_at: date,
        };
        let value =
            crate::accounting::AccountingValuation::new(Decimal::new(125, 2), Decimal::new(73, 2))
                .unwrap();
        let env = encode_accounted(&event, value, EventId::new(), ts(date), ts(date), actor());
        assert_eq!(env.schema_version, 1);
        assert_eq!(decode_with_valuation(&env).unwrap(), (event, Some(value)));
        let mut state = crate::CashflowState::empty();
        state.fold(&env);
        assert_eq!(
            crate::CashflowView::new(&state).net_income_at_mfn(crate::MfnWindow::from_origin(
                crate::YearMonth::from_date(date),
                1
            )),
            vec![0.]
        );
        let mut wrong = env;
        wrong.schema_version = 2;
        assert!(decode(&wrong).is_err());
    }

    proptest! {
        #[test]
        fn accounted_payment_roundtrips_without_changing_the_underlying_cashflow(
            amount in -1000000i64..1000000,
            price in 1i64..10000,
            fx in 1i64..10000,
        ) {
            let date = Date::from_ymd(2026, 10, 1).unwrap();
            let event = CashflowEvent::TaxPaid {
                jurisdiction: crate::TaxJurisdiction::Us,
                year: crate::TaxYear(2026),
                amount: Currency::new(Decimal::from(amount)),
                paid_at: date,
            };
            let valuation = crate::accounting::AccountingValuation::new(
                Decimal::new(price, 3), Decimal::new(fx, 3),
            ).unwrap();
            let original = encode(&event, EventId::new(), ts(date), ts(date), actor());
            prop_assert_eq!(decode_with_valuation(&original).unwrap(), (event.clone(), None));
            let accounted = encode_accounted(&event, valuation, original.id, ts(date), ts(date), actor());
            prop_assert_eq!(decode(&accounted).unwrap(), event.clone());
            prop_assert_eq!(decode_with_valuation(&accounted).unwrap(), (event, Some(valuation)));
            prop_assert_eq!(accounted.variant, original.variant);
            prop_assert_eq!(accounted.id, original.id);
        }
    }

    #[test]
    fn accounted_observation_rejects_invalid_prices_and_mismatched_variant() {
        let date = Date::from_ymd(2026, 10, 1).unwrap();
        let event = CashflowEvent::TaxPaid {
            jurisdiction: crate::TaxJurisdiction::Us,
            year: crate::TaxYear(2026),
            amount: Currency::from_f64(100.),
            paid_at: date,
        };
        // Same bincode field layout as AccountedCashflow; deliberately bypass
        // the validated constructor to exercise malformed persisted input.
        for (price, fx) in [(Decimal::ZERO, Decimal::ONE), (Decimal::ONE, -Decimal::ONE)] {
            let bad = events::encode_payload(
                &(
                    &event,
                    (
                        (price.mantissa(), price.scale()),
                        (fx.mantissa(), fx.scale()),
                    ),
                ),
                variant_string(&event),
                ACCOUNTED_VERSION,
                EventId::new(),
                ts(date),
                ts(date),
                actor(),
            );
            assert!(decode_with_valuation(&bad).is_err());
        }
        let valuation =
            crate::accounting::AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap();
        let mut bad = encode_accounted(
            &event,
            valuation,
            EventId::new(),
            ts(date),
            ts(date),
            actor(),
        );
        bad.variant = "CashflowEvent::IncomeObserved".into();
        assert!(decode_with_valuation(&bad).is_err());
    }

    fn ts(d: Date) -> Timestamp {
        Timestamp::from_date(d)
    }
    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    fn arb_currency() -> impl Strategy<Value = Currency<USD>> {
        (0i64..1_000_000_000).prop_map(|cents| Currency::<USD>::new(Decimal::new(cents, 2)))
    }
    fn arb_date() -> impl Strategy<Value = Date> {
        (2020i32..2120, 1u32..=12, 1u32..=28).prop_map(|(y, m, d)| Date::from_ymd(y, m, d).unwrap())
    }
    fn arb_category() -> impl Strategy<Value = CategoryFacet> {
        prop_oneof![
            Just(CategoryFacet::Income),
            Just(CategoryFacet::Essential),
            Just(CategoryFacet::Discretionary),
            Just(CategoryFacet::FutureSavings),
            Just(CategoryFacet::TaxObservation),
        ]
    }
    /// Phase 2a population: `PathDependenceFacet::Independent` only.
    /// `TaxFacet` exercises the full 17-variant matrix to cover serde
    /// round-trips through the codec.
    fn arb_tax_facet() -> impl Strategy<Value = TaxFacet> {
        prop_oneof![
            Just(TaxFacet::OrdinaryInterest),
            Just(TaxFacet::OrdinaryDividendUS),
            Just(TaxFacet::CapitalGainDistributionUS),
            Just(TaxFacet::CurrencyCapitalGainCA),
            Just(TaxFacet::CurrencyInvestmentGainUS),
            Just(TaxFacet::QualifiedDividendUS),
            Just(TaxFacet::EligibleDividendCanadian),
            Just(TaxFacet::NonEligibleDividendCA),
            Just(TaxFacet::ForeignDividendWithheld),
            Just(TaxFacet::ForeignDividendQualified),
            Just(TaxFacet::ForeignWithholdingPaid),
            Just(TaxFacet::SelfEmploymentNet),
            Just(TaxFacet::EmploymentSalary),
            Just(TaxFacet::UcrpPension),
            Just(TaxFacet::Plan457bDistribution),
            Just(TaxFacet::RothIraDistribution),
            Just(TaxFacet::RrspDistribution),
            Just(TaxFacet::TfsaGrowth),
            Just(TaxFacet::LTCG),
            Just(TaxFacet::STCG),
            Just(TaxFacet::RealizedLTCGUS),
            Just(TaxFacet::RealizedSTCGUS),
            Just(TaxFacet::RealizedGainCA),
            Just(TaxFacet::DeemedDispositionGain),
            Just(TaxFacet::PrincipalResidenceGainUS),
            Just(TaxFacet::ROCDistribution),
            Just(TaxFacet::OIDAccrual),
            Just(TaxFacet::TaxFree),
            Just(TaxFacet::InvestmentIncomeUS(
                crate::facet::InvestmentIncome::OrdinaryInterest
            )),
            Just(TaxFacet::InvestmentIncomeCA(
                crate::facet::InvestmentIncome::EligibleDividendCanadian
            )),
        ]
    }
    fn arb_social_insurance() -> impl Strategy<Value = SocialInsuranceFacet> {
        prop_oneof![
            Just(SocialInsuranceFacet::None),
            Just(SocialInsuranceFacet::CaCppSelfEmployed),
            Just(SocialInsuranceFacet::CaCppEiEmployee),
            Just(SocialInsuranceFacet::UsSelfEmployment),
            Just(SocialInsuranceFacet::UsFica),
        ]
    }
    fn arb_currency_facet() -> impl Strategy<Value = CurrencyFacet> {
        // bead 1th: both settlement currencies, so the codec roundtrip
        // exercises the CAD encoding (not just the USD default).
        prop_oneof![Just(CurrencyFacet::Usd), Just(CurrencyFacet::Cad)]
    }
    fn arb_facet_bag() -> impl Strategy<Value = FacetBag> {
        (
            arb_category(),
            arb_tax_facet(),
            arb_social_insurance(),
            arb_currency_facet(),
        )
            .prop_map(|(category, tax, social_insurance, currency)| FacetBag {
                category,
                path_dependence: PathDependenceFacet::Independent,
                tax,
                social_insurance,
                currency,
            })
    }
    fn arb_period() -> impl Strategy<Value = Period> {
        Just(Period::Monthly)
    }
    fn arb_condition() -> impl Strategy<Value = crate::condition::Condition> {
        use crate::condition::Condition;
        prop_oneof![
            Just(Condition::Always),
            (0u8..1).prop_map(|_| Condition::MemberAlive(MemberId::new())),
            (1usize..3)
                .prop_map(|n| Condition::AnyMemberAlive((0..n).map(|_| MemberId::new()).collect())),
            (1usize..3).prop_map(|n| Condition::AllMembersAlive(
                (0..n).map(|_| MemberId::new()).collect()
            )),
        ]
    }
    fn arb_change() -> impl Strategy<Value = RecurringChange> {
        prop_oneof![
            arb_currency().prop_map(RecurringChange::AmountSet),
            (-0.5f64..0.5).prop_map(RecurringChange::PercentIncrease),
            arb_currency().prop_map(RecurringChange::AmountIncrease),
        ]
    }
    fn arb_stop_reason() -> impl Strategy<Value = StopReason> {
        prop_oneof![
            Just(StopReason::UserDirected),
            Just(StopReason::EmploymentEnded)
        ]
    }
    fn arb_smolstr() -> impl Strategy<Value = SmolStr> {
        "[a-z][a-z0-9_]{0,15}".prop_map(SmolStr::from)
    }

    fn arb_event() -> impl Strategy<Value = CashflowEvent> {
        let observed_income = (
            arb_smolstr(),
            arb_smolstr(),
            arb_currency(),
            arb_date(),
            arb_facet_bag(),
        )
            .prop_map(
                |(id, category, amount, at, facets)| CashflowEvent::IncomeObserved {
                    id,
                    category,
                    member: MemberId::new(),
                    amount,
                    at,
                    facets,
                },
            );
        let observed_expense = (
            arb_smolstr(),
            arb_smolstr(),
            arb_currency(),
            arb_date(),
            arb_facet_bag(),
        )
            .prop_map(|(id, category, amount, at, facets)| {
                CashflowEvent::ExpenseObserved {
                    id,
                    category,
                    payer: MemberId::new(),
                    amount,
                    at,
                    facets,
                }
            });
        let planned_income = (
            arb_smolstr(),
            arb_smolstr(),
            arb_currency(),
            arb_date(),
            arb_facet_bag(),
        )
            .prop_map(
                |(id, category, amount, at, facets)| CashflowEvent::IncomePlanned {
                    id,
                    category,
                    member: MemberId::new(),
                    amount,
                    planned_for: at,
                    facets,
                },
            );
        let planned_expense = (
            arb_smolstr(),
            arb_smolstr(),
            arb_currency(),
            arb_date(),
            arb_facet_bag(),
        )
            .prop_map(
                |(id, category, amount, at, facets)| CashflowEvent::ExpensePlanned {
                    id,
                    category,
                    payer: MemberId::new(),
                    amount,
                    planned_for: at,
                    facets,
                },
            );
        let rec_inc_started = (
            arb_smolstr(),
            arb_currency(),
            arb_period(),
            arb_date(),
            prop::option::of(arb_date()),
            arb_facet_bag(),
        )
            .prop_map(|(category, amount, period, start, end, facets)| {
                CashflowEvent::RecurringIncomeStarted {
                    id: RecurringId::new(),
                    category,
                    member: MemberId::new(),
                    amount_per_period: amount,
                    period,
                    start,
                    end,
                    facets,
                }
            });
        let rec_inc_modified = (arb_change(), arb_date()).prop_map(|(change, at)| {
            CashflowEvent::RecurringIncomeModified {
                id: RecurringId::new(),
                change,
                at,
            }
        });
        let rec_inc_stopped = (arb_date(), arb_stop_reason()).prop_map(|(at, reason)| {
            CashflowEvent::RecurringIncomeStopped {
                id: RecurringId::new(),
                at,
                reason,
            }
        });
        let rec_exp_started = (
            arb_smolstr(),
            arb_currency(),
            arb_period(),
            arb_date(),
            prop::option::of(arb_date()),
            arb_facet_bag(),
            arb_condition(),
        )
            .prop_map(
                |(category, amount, period, start, end, facets, condition)| {
                    CashflowEvent::RecurringExpenseStarted {
                        id: RecurringId::new(),
                        category,
                        payer: MemberId::new(),
                        amount_per_period: amount,
                        period,
                        start,
                        end,
                        facets,
                        condition,
                    }
                },
            );
        let rec_exp_modified = (arb_change(), arb_date()).prop_map(|(change, at)| {
            CashflowEvent::RecurringExpenseModified {
                id: RecurringId::new(),
                change,
                at,
            }
        });
        let rec_exp_stopped = (arb_date(), arb_stop_reason()).prop_map(|(at, reason)| {
            CashflowEvent::RecurringExpenseStopped {
                id: RecurringId::new(),
                at,
                reason,
            }
        });
        prop_oneof![
            observed_income,
            observed_expense,
            planned_income,
            planned_expense,
            rec_inc_started,
            rec_inc_modified,
            rec_inc_stopped,
            rec_exp_started,
            rec_exp_modified,
            rec_exp_stopped,
        ]
    }

    proptest! {
        #[test]
        fn codec_roundtrip(ev in arb_event(), date in arb_date()) {
            let env = encode(&ev, EventId::new(), ts(date), ts(date), actor());
            let decoded = decode(&env).unwrap();
            prop_assert_eq!(decoded, ev);
        }

        #[test]
        fn variant_string_is_namespaced(ev in arb_event(), date in arb_date()) {
            let env = encode(&ev, EventId::new(), ts(date), ts(date), actor());
            prop_assert!(env.variant.starts_with("CashflowEvent::"));
        }
    }

    #[test]
    fn tax_paid_codec_roundtrip() {
        use crate::event::{TaxJurisdiction, TaxYear};
        let date = Date::from_ymd(2027, 12, 1).unwrap();
        for jur in [
            TaxJurisdiction::Us,
            TaxJurisdiction::Ca,
            TaxJurisdiction::Bc,
        ] {
            let ev = CashflowEvent::TaxPaid {
                jurisdiction: jur,
                year: TaxYear(2027),
                amount: Currency::<USD>::new(Decimal::new(123_456, 2)),
                paid_at: date,
            };
            let env = encode(&ev, EventId::new(), ts(date), ts(date), actor());
            assert_eq!(env.variant, "CashflowEvent::TaxPaid");
            let decoded = decode(&env).unwrap();
            assert_eq!(decoded, ev);
        }
    }

    #[test]
    fn disability_insurance_configured_codec_roundtrip() {
        use crate::facet::CurrencyFacet;
        let date = Date::from_ymd(2026, 5, 8).unwrap();
        for (taxable, own_occ, currency, premium_cents) in [
            (false, true, CurrencyFacet::Cad, 8_000), // primary member: own-occ, tax-free, CAD $80/mo
            (true, false, CurrencyFacet::Cad, 0),     // partner: group LTD, taxable, $0
        ] {
            let ev = CashflowEvent::DisabilityInsuranceConfigured {
                member: MemberId::new(),
                monthly_premium: Currency::<USD>::new(Decimal::new(premium_cents, 2)),
                monthly_benefit: Currency::<USD>::new(Decimal::new(675_000, 2)),
                elimination_months: 3,
                benefit_to_age: 65,
                own_occ,
                benefit_taxable: taxable,
                currency,
            };
            let env = encode(&ev, EventId::new(), ts(date), ts(date), actor());
            assert_eq!(env.variant, "CashflowEvent::DisabilityInsuranceConfigured");
            let decoded = decode(&env).unwrap();
            assert_eq!(decoded, ev);
        }
    }

    #[test]
    fn housing_purchase_configured_codec_roundtrip() {
        use crate::event::HousingTier;
        use domain::currency::CAD;
        let date = Date::from_ymd(2029, 6, 1).unwrap();
        for (tier, world_b, pct) in [
            (HousingTier::Floor, false, 75u16),
            (HousingTier::Upgrade, true, 90u16),
        ] {
            let ev = CashflowEvent::HousingPurchaseConfigured {
                phase: SmolStr::new("family"),
                rung: 2,
                tier,
                niceness_percentile: pct,
                world_b,
                purchase_month_offset: 36,
                sale_month_offset: Some(300),
                selling_cost_fraction: 0.05,
                price: Currency::<CAD>::new(Decimal::new(270_000_000, 2)),
                imputed_rent_monthly: Currency::<CAD>::new(Decimal::new(700_000, 2)),
                carrying_cost_monthly: Currency::<CAD>::new(Decimal::new(210_000, 2)),
                down_payment_fraction: 0.20,
                amortization_months: 300,
                term_months: 60,
                rate_spread_annual: 0.015,
                transaction_cost_fraction: 0.05,
                flex_buy_window: None,
            };
            let env = encode(&ev, EventId::new(), ts(date), ts(date), actor());
            assert_eq!(env.variant, "CashflowEvent::HousingPurchaseConfigured");
            let decoded = decode(&env).unwrap();
            assert_eq!(decoded, ev);
        }
    }

    #[test]
    fn decode_unknown_variant_is_error() {
        let t = ts(Date::from_ymd(2026, 1, 1).unwrap());
        let env = EventEnvelope {
            id: EventId::new(),
            occurred_at: t,
            recorded_at: t,
            actor: actor(),
            variant: "OtherEvent::Whatever".into(),
            schema_version: 1,
            payload: vec![],
        };
        assert!(matches!(
            decode(&env).unwrap_err(),
            CodecError::UnknownVariant(_)
        ));
    }

    #[test]
    fn decode_unsupported_schema_version_is_error() {
        let date = Date::from_ymd(2026, 1, 1).unwrap();
        let ev = CashflowEvent::IncomeObserved {
            id: "salary".into(),
            category: "wages".into(),
            member: MemberId::new(),
            amount: Currency::<USD>::new(Decimal::new(100_000, 2)),
            at: date,
            facets: FacetBag {
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                tax: TaxFacet::EmploymentSalary,
                social_insurance: SocialInsuranceFacet::None,
                currency: crate::facet::CurrencyFacet::Usd,
            },
        };
        let env = encode(&ev, EventId::new(), ts(date), ts(date), actor());
        let bumped = EventEnvelope {
            schema_version: 999,
            ..env
        };
        assert!(matches!(
            decode(&bumped).unwrap_err(),
            CodecError::UnsupportedSchemaVersion { .. }
        ));
    }
}
