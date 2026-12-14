//! Nominal access to the shared incremental annual-return assembler. Actual
//! accounting facts retain source prices; scheduled cashflows require explicit
//! occurrence-month valuations. A forecast uses a clone, never the live cache.
use cashflow::{YearMonth, accounting::CashflowValuation};
use domain::{
    currency::{CAD, USD},
    id::MemberId,
    time::Date,
};
use events::EventLog;
use std::collections::{BTreeMap, BTreeSet};
use tax::numeraire::NominalAnnualReturn;

pub mod archive;

/// Prices for the cashflow phase of each month. These are provided by the
/// actual ledger or an explicitly declared forecast, never guessed by tax.
pub type IncomeValuations = BTreeMap<YearMonth, CashflowValuation>;
pub type NominalYearReturns = (
    NominalAnnualReturn<USD>,
    BTreeMap<MemberId, NominalAnnualReturn<CAD>>,
);

#[derive(Debug, thiserror::Error)]
pub enum NominalCacheError {
    #[error("missing source valuation for accounting observation {0}")]
    MissingSourceValuation(String),
    #[error("missing cashflow-phase valuation for income at {0:?}")]
    MissingIncomeValuation(Date),
    #[error("annual assembly requires increasing years and an unchanged cutoff on re-entry")]
    InvalidAssemblyOrder,
    #[error("income schedule changed in an already assembled year; rebuild from the source log")]
    HistoricalScheduleChanged,
    #[error("forecast streams cannot be replaced after the forecast year was assembled")]
    AssembledForecast,
    #[error("invalid cashflow observation: {0}")]
    InvalidObservation(String),
    #[error("missing dated observations for the native tax year")]
    MissingNativeObservations,
}

#[derive(Clone)]
pub struct NominalSettlementCache {
    inner: crate::settlement_cache::SettlementProjectionCache,
    archive: Option<archive::Recorder>,
}

impl NominalSettlementCache {
    pub(crate) fn revised_years(&self) -> &BTreeSet<i32> {
        self.inner.revised_years()
    }

    pub(crate) fn take_revised_years(&mut self) -> BTreeSet<i32> {
        if let Some(record) = &mut self.archive {
            record.drain();
        }
        self.inner.take_revised_years()
    }
    pub(crate) fn latest_death(&self) -> Option<(domain::time::Timestamp, MemberId)> {
        self.inner.latest_death()
    }

    pub fn new(bank_members: BTreeSet<MemberId>) -> Self {
        Self {
            inner: crate::settlement_cache::SettlementProjectionCache::new_nominal(bank_members),
            archive: None,
        }
    }

    /// Append recorded facts. Planned income is retained but not prematurely
    /// posted into annual totals; it is valued when its year is assembled.
    pub fn advance(
        &mut self,
        log: &EventLog,
        prices: &IncomeValuations,
    ) -> Result<(), NominalCacheError> {
        if let Err(error) = self.inner.advance_with_prices(log, Some(prices)) {
            self.discard_archive();
            return Err(error);
        }
        if let Some(record) = &mut self.archive {
            record.advance(log, prices, None);
        }
        Ok(())
    }

    /// Annual tax-input assembly, not tax assessment or a payment. Call only
    /// after the year's actual cutoff is known, or on a disposable forecast clone.
    pub fn settle_year(
        &mut self,
        log: &EventLog,
        year: i32,
        cutoff: Date,
        prices: &IncomeValuations,
    ) -> Result<NominalYearReturns, NominalCacheError> {
        let (us, ca) = match self.inner.assemble_year(log, year, cutoff, Some(prices)) {
            Ok(returns) => returns,
            Err(error) => {
                // Assembly may already have consumed new source facts before a
                // missing scheduled-income price is discovered. Do not archive
                // that partial operation as though the prior cursor survived.
                self.discard_archive();
                return Err(error);
            }
        };
        if let Some(record) = &mut self.archive {
            record.advance(log, prices, Some((year, cutoff)));
        }
        Ok((
            NominalAnnualReturn::from_nominal(us),
            ca.into_iter()
                .map(|(member, ret)| (member, NominalAnnualReturn::from_nominal(ret)))
                .collect(),
        ))
    }

    /// On a forecast clone, replace future declared streams without undoing or
    /// retranslating recorded facts. Past planned rows retain their own dates.
    pub fn replace_forecast_streams(
        &mut self,
        actual: &EventLog,
        source: &EventLog,
        now: Date,
    ) -> Result<(), NominalCacheError> {
        self.discard_archive();
        self.inner.validate_nominal_forecast(source, now)?;
        self.inner.replace_forecast_streams(actual, source, now);
        Ok(())
    }

    /// Recorded totals only; includes scheduled income only for years already
    /// assembled with settle_year. Useful before projecting a remaining year.
    pub fn recorded_year(&self, year: i32) -> NominalYearReturns {
        let (us, ca) = self.inner.extract_year(year);
        (
            NominalAnnualReturn::from_nominal(us),
            ca.into_iter()
                .map(|(member, ret)| (member, NominalAnnualReturn::from_nominal(ret)))
                .collect(),
        )
    }

    /// Occurrence-dated nominal tax facts, after the year's schedules have
    /// been materialized with `settle_year`.
    pub(crate) fn native_observations(
        &self,
        year: i32,
    ) -> Result<&[tax::engine::native::Observation], NominalCacheError> {
        self.inner.native_observations(year)
    }

    pub(crate) fn record_native_observations(&mut self) -> Result<(), &'static str> {
        self.inner.record_native_observations()
    }

    pub(crate) fn records_native_observations(&self) -> bool {
        self.inner.records_native_observations()
    }
}
