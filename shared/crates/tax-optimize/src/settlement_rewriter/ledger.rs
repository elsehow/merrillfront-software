//! Unit boundary around the existing annual assembler and assessment engine.
//! Legacy and nominal paths share settlement timing, funding, and withholding.
use super::*;
use crate::nominal_cache::{IncomeValuations, NominalSettlementCache};
use crate::threader::NominalYearThreader;
use cashflow::{
    YearMonth,
    accounting::{AccountingValuation, CashflowValuation},
};
use domain::currency::{CAD, ExchangeRate};
use domain::time::Date;
use events::EventLog;
use tax::numeraire::{PriceLevel, TableIndices};
use tax::us::federal::FilingStatus;

pub use tax::numeraire::AnnualOpeningTableIndex;
pub(super) mod archive;

#[derive(Clone)]
pub(super) enum Ledger {
    Legacy {
        cache: crate::settlement_cache::SettlementProjectionCache,
        threader: YearThreader,
    },
    Nominal {
        cache: NominalSettlementCache,
        threader: NominalYearThreader,
        prices: IncomeValuations,
        index: AnnualOpeningTableIndex,
        history: super::reassessment::History,
    },
}

pub(super) use crate::settlement_payments::Assessment;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct TaxYearContext {
    pub year: i32,
    pub cutoff: Date,
    pub terminal_members: BTreeSet<MemberId>,
    pub filing: FilingStatus,
    pub fx: ExchangeRate<CAD, USD>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub native_evidence: Option<tax::engine::native::TaxEvidence>,
}

impl TaxYearContext {
    pub fn native_payment<'a>(
        &'a self,
        cache: &'a NominalSettlementCache,
    ) -> Result<Option<crate::threader::NativePayment<'a>>, crate::nominal_cache::NominalCacheError>
    {
        if !cache.records_native_observations() && self.native_evidence.is_none() {
            return Ok(None);
        }
        Ok(Some(crate::threader::NativePayment {
            date: self.cutoff,
            observations: cache.native_observations(self.year)?,
            evidence: self.native_evidence.as_ref(),
        }))
    }
}

impl Ledger {
    pub fn new(
        banks: BTreeMap<MemberId, CaLossCarryforward>,
        carry: UsCapitalLossCarryover,
        nominal: Option<AnnualOpeningTableIndex>,
    ) -> Self {
        let members = banks.keys().copied().collect();
        match nominal {
            Some(index) => Self::Nominal {
                cache: NominalSettlementCache::new(members),
                threader: NominalYearThreader::new(banks, carry),
                prices: BTreeMap::new(),
                index,
                history: super::reassessment::History::default(),
            },
            None => Self::Legacy {
                cache: crate::settlement_cache::SettlementProjectionCache::new(members),
                threader: YearThreader::new(banks, carry),
            },
        }
    }

    pub fn nominal(&self) -> bool {
        matches!(self, Self::Nominal { .. })
    }

    #[cfg(test)]
    pub fn matches_native_tax_evidence(
        &self,
        evidence: Option<&BTreeMap<i32, tax::engine::native::TaxEvidence>>,
    ) -> bool {
        self.matches_native_tax_policy(evidence, false)
    }

    pub fn matches_native_tax_policy(
        &self,
        evidence: Option<&BTreeMap<i32, tax::engine::native::TaxEvidence>>,
        modeled: bool,
    ) -> bool {
        matches!(self, Self::Nominal { history, cache, .. }
            if cache.records_native_observations() == (modeled || evidence.is_some())
                && history.matches_native_tax_evidence(evidence))
    }

    /// [`Self::capture`], unless this month's opening is already captured: a
    /// month is settled after its fold, which moves the books' price level
    /// to its close, so its opening is the one its decision captured.
    pub fn capture_opening(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
        fx: ExchangeRate<CAD, USD>,
    ) {
        if let Self::Nominal { prices, .. } = self
            && prices.contains_key(&YearMonth::from_date(now.date()))
        {
            return;
        }
        self.capture(view, now, fx);
    }

    /// Called on EVERY turn, before the no-settlement early return. A forecast
    /// records the same current observation but can only extend a clone.
    pub fn capture(&mut self, view: &SimView<'_>, now: Timestamp, fx: ExchangeRate<CAD, USD>) {
        if let Self::Nominal { prices, index, .. } = self {
            assert_eq!(
                view.horizon().start_at.year(),
                index.opening_year,
                "nominal tax policy does not match horizon"
            );
            assert!(
                view.portfolio().state().accounts().all(|(id, a)| a.currency
                    == domain::currency::CurrencyFacet::Usd
                    || (a.account_type == domain::AccountType::Cash
                        && a.currency == domain::currency::CurrencyFacet::Cad
                        && view
                            .portfolio()
                            .state()
                            .cad_cash_book()
                            .is_some_and(|cash| cash.book().custody(*id).is_ok()))),
                "nominal native settlement requires USD investments or admitted CAD cash"
            );
            let month = YearMonth::from_date(now.date());
            let valuation = AccountingValuation::new(
                view.portfolio()
                    .state()
                    .accounting_valuation()
                    .usd_price_level(),
                fx.rate(),
            )
            .expect("positive income valuation");
            assert_eq!(
                view.cashflow_price_level(month),
                Some(valuation.usd_price_level()),
                "nominal accounting and cashflow opening prices disagree"
            );
            let occurrence = view
                .cashflow_valuation(month)
                .unwrap_or_else(|| CashflowValuation::common_usd(valuation));
            assert_eq!(
                occurrence.accounting(),
                valuation,
                "cash and tax occurrence prices differ"
            );
            if let Some(prior) = prices.insert(month, occurrence) {
                assert_eq!(prior, occurrence, "cashflow phase changed during same turn");
            }
        }
    }

    pub fn extend_forecast(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
        fx: ExchangeRate<CAD, USD>,
    ) {
        if let Self::Nominal {
            cache, threader, ..
        } = self
        {
            cache.discard_archive();
            threader.discard_archive();
        }
        if view.household().n_alive_members() == 0 {
            return;
        }
        if let Self::Nominal { prices, .. } = self {
            let start = YearMonth::from_date(view.horizon().start_at.date());
            let end = start.add_months(view.horizon().len_months as usize);
            let mut month = YearMonth::from_date(now.date()).add_months(1);
            while month <= end {
                let price = view.cashflow_price_level(month).expect(
                    "nominal forecast requires the runner's complete cashflow price series",
                );
                prices.insert(
                    month,
                    view.cashflow_valuation(month).unwrap_or_else(|| {
                        CashflowValuation::common_usd(
                            AccountingValuation::new(price, fx.rate())
                                .expect("positive forecast valuation"),
                        )
                    }),
                );
                month = month.add_months(1);
            }
        }
    }

    pub fn payment_price(&self, year: i32, cutoff: Date, terminal: bool) -> PriceLevel {
        match self {
            Self::Legacy { .. } => PriceLevel::BASE,
            Self::Nominal { prices, .. } => {
                let january = YearMonth::from_date(Date::from_ymd(year + 1, 1, 1).unwrap());
                let payment = january.min(YearMonth::from_date(cutoff));
                // Normal payments follow growth. The next month's opening
                // price is this month's closing price. Last-death settlement
                // suppresses growth and pays at the current opening valuation.
                let price_month = if terminal {
                    payment
                } else {
                    payment.add_months(1)
                };
                PriceLevel::new(
                    prices
                        .get(&price_month)
                        .expect("missing forecast payment price")
                        .usd_price_level(),
                )
                .unwrap()
            }
        }
    }

    pub fn forecast_fx(
        &self,
        year: i32,
        cutoff: Date,
        terminal: bool,
        current: ExchangeRate<CAD, USD>,
    ) -> ExchangeRate<CAD, USD> {
        if let Self::Nominal { prices, cache, .. } = self
            && cache.records_native_observations()
            && !terminal
        {
            let next_january = YearMonth::from_date(Date::from_ymd(year + 1, 1, 1).unwrap());
            let payment = next_january.min(YearMonth::from_date(cutoff));
            let date = Date::from_ymd(payment.year(), payment.month(), 1).unwrap();
            return ExchangeRate::new(
                prices[&payment].accounting().cad_to_usd(),
                Timestamp::from_date(date),
            );
        }
        current
    }

    /// Reads what the log adds; a nominal ledger reassesses the years it
    /// revises. A reassessment the engine refuses is refused here: a prior
    /// liability is never retained in its place.
    pub fn advance(
        &mut self,
        log: &EventLog,
        fx: ExchangeRate<CAD, USD>,
        amended: &BTreeMap<i32, TableIndices>,
    ) -> Result<(), crate::settle::SettleError> {
        match self {
            Self::Legacy { cache, .. } => {
                cache.set_fx_rate(fx);
                cache.advance(log);
            }
            Self::Nominal {
                cache,
                prices,
                history,
                threader,
                ..
            } => {
                cache.advance(log, prices)?;
                history.replay(cache.revised_years(), amended, cache, threader)?;
                cache.take_revised_years();
            }
        }
        Ok(())
    }

    pub fn has_revisions(&self) -> bool {
        matches!(self, Self::Nominal { history, .. } if history.has_revisions())
    }

    pub fn take_revisions(&mut self) -> BTreeMap<i32, super::reassessment::Revision> {
        match self {
            Self::Legacy { .. } => BTreeMap::new(),
            Self::Nominal { history, .. } => history.take_revisions(),
        }
    }

    pub fn latest_death(&self) -> Option<(Timestamp, MemberId)> {
        match self {
            Self::Legacy { cache, .. } => cache.latest_death(),
            Self::Nominal { cache, .. } => cache.latest_death(),
        }
    }

    pub fn replace_forecast_streams(&mut self, actual: &EventLog, source: &EventLog, now: Date) {
        match self {
            Self::Legacy { cache, .. } => cache.replace_forecast_streams(actual, source, now),
            Self::Nominal { cache, .. } => cache
                .replace_forecast_streams(actual, source, now)
                .expect("invalid nominal forecast schedule"),
        }
    }

    /// The year's assessment. A year the engine refuses to assess (a member
    /// it is given no date of birth for, say) is refused here, with the
    /// reason: a liability is never treated as zero.
    pub fn assess(
        &mut self,
        log: &EventLog,
        context: TaxYearContext,
        amended: Option<TableIndices>,
    ) -> Result<Assessment, crate::settle::SettleError> {
        let original_context = context.clone();
        let TaxYearContext {
            year,
            cutoff,
            terminal_members,
            filing,
            fx,
            native_evidence: _,
        } = context;
        // The household's facts reach the threader before its first year.
        match self {
            Self::Legacy { threader, .. } if !threader.knows_household() => {
                *threader = threader
                    .clone()
                    .with_household(crate::household_from_log(log)?);
            }
            Self::Nominal { threader, .. } if !threader.knows_household() => {
                *threader = threader
                    .clone()
                    .with_household(crate::household_from_log(log)?);
            }
            _ => {}
        }
        match self {
            Self::Legacy { cache, threader } => {
                let (us, ca) = cache.settle_year(log, year, cutoff);
                let settlement = threader.settle_at_fx(&us, &ca, terminal_members, filing, fx)?;
                Ok(Assessment::new(settlement, &us, ca.into_values(), fx))
            }
            Self::Nominal {
                cache,
                threader,
                prices,
                index,
                history,
            } => {
                let (us, ca) = cache.settle_year(log, year, cutoff, prices)?;
                let before = threader.clone();
                let indices = amended.unwrap_or_else(|| index.index(year, prices));
                let settlement = threader.settle_with_payment(
                    &us,
                    &ca,
                    &terminal_members,
                    filing,
                    fx,
                    indices,
                    original_context.native_payment(cache)?,
                )?;
                let assessment = Assessment::from_nominal(
                    &settlement,
                    us.as_nominal(),
                    ca.into_values().map(|r| r.as_nominal().clone()),
                    fx,
                );
                history.record(before, original_context, indices, assessment.clone());
                Ok(assessment)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn annual_index_uses_january_not_payment_price_or_later_inflation() {
        let policy = AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2027,
            opening_index: TableIndices::BASE,
        };
        let prices = [(2028, 1, 2), (2028, 12, 3), (2029, 1, 4)]
            .into_iter()
            .map(|(year, month, p)| {
                (
                    YearMonth::from_date(Date::from_ymd(year, month, 1).unwrap()),
                    CashflowValuation::common_usd(
                        AccountingValuation::new(Decimal::from(p), Decimal::ONE).unwrap(),
                    ),
                )
            })
            .collect();
        assert_eq!(policy.index(2027, &prices), TableIndices::BASE);
        assert_eq!(policy.index(2028, &prices).us.value(), Decimal::from(2));
        assert_eq!(policy.index(2029, &prices).us.value(), Decimal::from(4));
    }
    #[test]
    fn local_table_indices_keep_each_countrys_january_price() {
        let policy = AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2027,
            opening_index: TableIndices {
                bc: None,
                us: PriceLevel::BASE,
                ca: PriceLevel::new(Decimal::from(2)).unwrap(),
            },
        };
        let prices = [(1, 3, 4), (12, 5, 6)]
            .into_iter()
            .map(|(month, us, ca)| {
                (
                    YearMonth::new(2028, month).unwrap(),
                    CashflowValuation::local_cad(
                        AccountingValuation::new(Decimal::from(us), Decimal::ONE).unwrap(),
                        Decimal::from(ca),
                    )
                    .unwrap(),
                )
            })
            .collect();
        assert_eq!(policy.index(2027, &prices), policy.opening_index);
        let next = policy.index(2028, &prices);
        assert_eq!(next.us.value(), Decimal::from(3));
        assert_eq!(next.ca.value(), Decimal::from(4));
    }
    #[test]
    #[should_panic(expected = "missing January table index")]
    fn missing_index_does_not_fall_back_to_unit_prices() {
        AnnualOpeningTableIndex {
            bc_indexation: Default::default(),
            opening_year: 2027,
            opening_index: TableIndices::BASE,
        }
        .index(2028, &BTreeMap::new());
    }
}
