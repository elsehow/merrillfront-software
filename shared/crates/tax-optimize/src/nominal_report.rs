//! Completed-path replay of nominal assessments and actual cash settlement.
//! No live rewriter state is read. Reuses the shared return assembler, tax
//! threader, table-index policy, cashflow valuation and payment arithmetic.
use crate::{
    nominal_cache::{IncomeValuations, NominalSettlementCache},
    settlement_payments::Assessment,
    settlement_rewriter::AnnualOpeningTableIndex,
    threader::{NominalSettlement, NominalYearThreader},
};
use cashflow::{
    CashflowEvent, CashflowState, CashflowView, MfnWindow, YearMonth,
    accounting::AccountingValuation,
};
use domain::{
    currency::{Currency, USD},
    id::MemberId,
    time::{Date, Timestamp},
};
use rust_decimal::Decimal;
use sim::runner::PathResult;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};
use tax::{
    ca::CaLossCarryforward, numeraire::TableIndices, us::loss_carryover::UsCapitalLossCarryover,
};

pub struct NominalReportPolicy {
    pub table_index: AnnualOpeningTableIndex,
    pub withholding_rates: BTreeMap<i32, f64>,
    pub initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
    pub initial_us_carryover: UsCapitalLossCarryover,
    pub tax_fx_pinned: bool,
}
#[derive(Debug, thiserror::Error)]
pub enum NominalReportError {
    #[error(
        "nominal report requires a consecutive completed monthly price history matching the opening policy"
    )]
    InvalidHistory,
    #[error("completed accounting price differs from the realized payment phase")]
    AccountingClockMismatch,
    #[error("invalid nominal report input: {0}")]
    InvalidInput(String),
    #[error(transparent)]
    Cache(#[from] crate::nominal_cache::NominalCacheError),
    #[error(transparent)]
    Assessment(#[from] crate::settle::SettleError),
    #[error("nominal cash reconciliation failed: {0}")]
    Reconciliation(String),
}

/// Nominal amounts are retained by tax year. They are not summed across dates
/// as a real-dollar cost. Paid/refunded cash is valued at its actual receipt.
#[derive(Debug)]
pub struct NominalYearReport {
    pub year: i32,
    pub assessed_at: Timestamp,
    /// Price/FX at the actual assessment cash phase, not the annual table index.
    pub assessment_valuation: AccountingValuation,
    pub table_index: TableIndices,
    pub settlement_cad_to_usd: Decimal,
    pub assessed: NominalSettlement,
    pub opening_prepaid_nominal_usd: Currency<USD>,
    pub withheld_nominal_usd: Currency<USD>,
    pub net_due_nominal_usd: Currency<USD>,
    pub cash_paid_nominal_usd: Currency<USD>,
    pub cash_refunded_nominal_usd: Currency<USD>,
    pub unpaid_nominal_usd: Currency<USD>,
    pub us_loss_carryover_nominal: UsCapitalLossCarryover,
    pub ca_loss_banks_nominal: BTreeMap<MemberId, CaLossCarryforward>,
}
#[derive(Debug)]
pub struct NominalPathReport {
    pub years: Vec<NominalYearReport>,
    pub withholding_real_usd: Currency<USD>,
    pub payments_real_usd: Currency<USD>,
    pub refunds_real_usd: Currency<USD>,
    /// A balance at the end of the path, not a sum of nominal dated cashflows.
    pub unpaid_nominal_usd: Currency<USD>,
    /// A non-terminal final year can have withholding but no annual settlement.
    pub unsettled_withholding_years: BTreeSet<i32>,
}
impl NominalYearReport {
    /// An assessed liability in today's USD at assessment time. Actual paid
    /// cash remains separate (opening prepayments, withholding and arrears).
    pub fn assessed_real_usd(&self) -> crate::settle::YearSettlement {
        self.assessed.at_payment_price(
            tax::numeraire::PriceLevel::new(self.assessment_valuation.usd_price_level()).unwrap(),
        )
    }
}
impl NominalPathReport {
    pub fn cash_tax_real_usd(&self) -> Currency<USD> {
        self.withholding_real_usd + self.payments_real_usd - self.refunds_real_usd
    }
}

struct Frame {
    income: IncomeValuations,
    payment: BTreeMap<YearMonth, AccountingValuation>,
    fx_levels: BTreeMap<YearMonth, Decimal>,
    terminal: Option<Timestamp>,
}
impl Frame {
    fn from_path(
        path: &PathResult,
        policy: &NominalReportPolicy,
    ) -> Result<Self, NominalReportError> {
        let prices = &path.realized_price_level_by_month;
        let Some((first, _)) = prices.first_key_value() else {
            return Err(NominalReportError::InvalidHistory);
        };
        if first.year() != policy.table_index.opening_year {
            return Err(NominalReportError::InvalidHistory);
        }
        let terminal = crate::last_death(&path.log)
            .filter(|_| crate::household_empty(&path.log))
            .map(|(at, _)| at);
        if terminal.is_some_and(|t| {
            Some(&YearMonth::from_date(t.date())) != prices.last_key_value().map(|(m, _)| m)
        }) {
            return Err(NominalReportError::InvalidHistory);
        }
        let mut fx_levels = BTreeMap::new();
        for env in path
            .log
            .iter()
            .filter(|e| e.variant == "MarketEvent::ReturnsObserved")
        {
            let market::MarketEvent::ReturnsObserved { symbol, return_ } =
                market::codec::decode(env)
                    .map_err(|e| NominalReportError::InvalidInput(e.to_string()))?;
            if symbol.as_str() == "SYNTH_CADUSD" {
                if return_.value() <= Decimal::ZERO {
                    return Err(NominalReportError::InvalidInput(
                        "nonpositive FX level".into(),
                    ));
                }
                fx_levels.insert(
                    YearMonth::from_date(env.occurred_at.date()),
                    return_.value(),
                );
            }
        }
        let currency = path
            .currency
            .as_ref()
            .map(|saved| {
                if policy.tax_fx_pinned {
                    return Err(NominalReportError::InvalidInput(
                        "local currency accounting requires actual transaction FX".into(),
                    ));
                }
                let rebuilt =
                    sim::currency_accounting::CurrencyPath::replay(&path.log, prices, saved.policy)
                        .map_err(|e| NominalReportError::InvalidInput(e.into()))?;
                if &rebuilt != saved {
                    return Err(NominalReportError::InvalidInput(
                        "currency occurrence history differs from source observations".into(),
                    ));
                }
                Ok(rebuilt)
            })
            .transpose()?;
        let mut income = BTreeMap::new();
        let mut payment = BTreeMap::new();
        let mut next = *first;
        let mut opening = Decimal::ONE;
        for (&month, &closing) in prices {
            if month != next || closing <= Decimal::ZERO {
                return Err(NominalReportError::InvalidHistory);
            }
            let fx = if policy.tax_fx_pinned {
                tax::fx::pinned_cad_usd()
            } else {
                crate::fx_rate_from_level(
                    fx_levels
                        .range(..=month)
                        .next_back()
                        .map(|(_, v)| domain::rate::ReturnRate::new(*v)),
                )
            };
            let entry = AccountingValuation::new(opening, fx.rate()).unwrap();
            let paid_price = if terminal.is_some_and(|t| YearMonth::from_date(t.date()) == month) {
                opening
            } else {
                closing
            };
            let occurrence = currency.as_ref().map_or_else(
                || cashflow::accounting::CashflowValuation::common_usd(entry),
                |c| c.observed[&month],
            );
            if occurrence.accounting() != entry {
                return Err(NominalReportError::InvalidInput(
                    "cash and report prices differ".into(),
                ));
            }
            income.insert(month, occurrence);
            payment.insert(
                month,
                AccountingValuation::new(paid_price, fx.rate()).unwrap(),
            );
            opening = closing;
            next = month.add_months(1);
        }
        if path
            .portfolio_state
            .accounting_valuation()
            .usd_price_level()
            != payment.last_key_value().unwrap().1.usd_price_level()
        {
            return Err(NominalReportError::AccountingClockMismatch);
        }
        Ok(Self {
            income,
            payment,
            fx_levels,
            terminal,
        })
    }
    fn settlement_turns(&self) -> BTreeMap<i32, Timestamp> {
        let mut turns = BTreeMap::new();
        for month in self.income.keys().filter(|m| m.month() == 1) {
            turns.insert(
                month.year() - 1,
                Timestamp::from_date(Date::from_ymd(month.year(), 1, 1).unwrap()),
            );
        }
        if let Some(t) = self.terminal {
            turns.insert(t.year(), t);
        }
        turns
    }
}

#[derive(Default)]
struct Cash {
    paid_nominal: BTreeMap<i32, Decimal>,
    refunded_nominal: BTreeMap<i32, Decimal>,
    paid_real: Decimal,
    refunded_real: Decimal,
}
fn cash_receipts(path: &PathResult, frame: &Frame) -> Result<Cash, NominalReportError> {
    let mut result = Cash::default();
    for env in path.log.iter() {
        if env.variant == "Action::ExogenousDebit" || env.variant == "Action::ExogenousCredit" {
            let action = sim::action::codec::decode(env)
                .map_err(|e| NominalReportError::InvalidInput(e.to_string()))?;
            if matches!(
                action,
                sim::Action::ExogenousDebit {
                    kind: sim::action::ExogenousDebitKind::Tax { .. },
                    ..
                } | sim::Action::ExogenousCredit {
                    kind: sim::action::ExogenousCreditKind::TaxRefund { .. },
                    ..
                }
            ) {
                return Err(NominalReportError::InvalidInput(
                    "legacy real-dollar settlement action in nominal report".into(),
                ));
            }
        }
        if env.variant != "CashflowEvent::TaxPaid" && env.variant != "CashflowEvent::TaxRefunded" {
            continue;
        }
        let (event, source) = cashflow::codec::decode_with_valuation(env)
            .map_err(|e| NominalReportError::InvalidInput(e.to_string()))?;
        let Some(source) = source else {
            return Err(NominalReportError::InvalidInput(
                "unpriced tax cash receipt".into(),
            ));
        };
        let (year, amount, date, refund) = match event {
            CashflowEvent::TaxPaid {
                year,
                amount,
                paid_at,
                ..
            } => (year.0, amount.amount(), paid_at, false),
            CashflowEvent::TaxRefunded {
                year,
                amount,
                refunded_at,
            } => (year.0, amount.amount(), refunded_at, true),
            _ => {
                return Err(NominalReportError::InvalidInput(
                    "cash receipt variant mismatch".into(),
                ));
            }
        };
        let month = YearMonth::from_date(date);
        if date != env.occurred_at.date()
            || amount < Decimal::ZERO
            || frame
                .payment
                .get(&month)
                .is_none_or(|v| v.usd_price_level() != source.usd_price_level())
        {
            return Err(NominalReportError::InvalidInput(
                "tax cash receipt has an inconsistent payment valuation".into(),
            ));
        }
        let nominal = amount * source.usd_price_level();
        if refund {
            result.refunded_real += amount;
            *result.refunded_nominal.entry(year).or_default() += nominal
        } else {
            result.paid_real += amount;
            *result.paid_nominal.entry(year).or_default() += nominal
        }
    }
    Ok(result)
}

fn withholding(
    path: &PathResult,
    frame: &Frame,
    policy: &NominalReportPolicy,
) -> Result<(BTreeMap<i32, Decimal>, Decimal), NominalReportError> {
    if policy
        .withholding_rates
        .values()
        .any(|r| !r.is_finite() || !(0.0..=1.0).contains(r))
    {
        return Err(NominalReportError::InvalidInput(
            "invalid withholding rate".into(),
        ));
    }
    let mut state = CashflowState::empty();
    for env in path.log.iter() {
        state.fold(env);
    }
    let prices = frame
        .income
        .iter()
        .map(|(m, v)| (*m, v.usd_price_level()))
        .collect();
    let (&last, last_value) = frame.income.last_key_value().unwrap();
    let view = if frame.fx_levels.is_empty() {
        CashflowView::with_price_level_per_month(
            &state,
            Cow::Borrowed(&prices),
            last_value.usd_price_level(),
        )
    } else {
        CashflowView::with_fx_and_price_level_per_month(
            &state,
            &frame.fx_levels,
            *frame.fx_levels.last_key_value().unwrap().1,
            Timestamp::from_date(Date::from_ymd(last.year(), last.month(), 1).unwrap()),
            Cow::Borrowed(&prices),
            last_value.usd_price_level(),
        )
    };
    let view = if path.currency.is_some() {
        view.with_valuations(Cow::Borrowed(&frame.income))
    } else {
        view
    };
    let mut by_year = BTreeMap::new();
    let mut real_total = Decimal::ZERO;
    for (&month, value) in &frame.income {
        let rate = policy
            .withholding_rates
            .get(&month.year())
            .copied()
            .unwrap_or(0.);
        let earned = view.sum_by_mfn(MfnWindow::from_origin(month, 1), |f| f.is_earned_income())[0];
        let real = Decimal::from_f64_retain(earned * rate)
            .ok_or_else(|| NominalReportError::InvalidInput("nonfinite earned cashflow".into()))?;
        if real != Decimal::ZERO {
            *by_year.entry(month.year()).or_default() += real * value.usd_price_level();
        }
        real_total += real;
    }
    Ok((by_year, real_total))
}

/// Reconcile a supported nominal-accounting path. Missing source values, mixed
/// accounting modes and unpaid/refund discrepancies return errors, never zero.
/// The tolerance covers f64 account/cashflow execution versus Decimal tax math;
/// it is half a cent, not a decision/materiality threshold.
pub fn replay(
    path: &PathResult,
    policy: &NominalReportPolicy,
) -> Result<NominalPathReport, NominalReportError> {
    let frame = Frame::from_path(path, policy)?;
    let cash = cash_receipts(path, &frame)?;
    let (withheld, withholding_real) = withholding(path, &frame, policy)?;
    let turns = frame.settlement_turns();
    if cash
        .paid_nominal
        .keys()
        .chain(cash.refunded_nominal.keys())
        .any(|y| !turns.contains_key(y))
    {
        return Err(NominalReportError::Reconciliation(
            "cash for a year with no assessment boundary".into(),
        ));
    }
    let mut cache =
        NominalSettlementCache::new(policy.initial_ca_loss_banks.keys().copied().collect());
    let mut threader = NominalYearThreader::new(
        policy.initial_ca_loss_banks.clone(),
        policy.initial_us_carryover,
    );
    let deaths = crate::all_deaths(&path.log);
    let filing_history = crate::terminal::FilingHistory::from_log(&path.log);
    let mut years = Vec::new();
    let mut unpaid_total = Decimal::ZERO;
    let tolerance = Decimal::new(5, 3);
    for (&year, &turn) in &turns {
        let (us, ca) = cache.settle_year(&path.log, year, turn.date(), &frame.income)?;
        let month = YearMonth::from_date(turn.date());
        let value = frame.income[&month];
        let fx = domain::currency::ExchangeRate::new(value.cad_to_usd(), turn);
        let filing = filing_history.for_year(year, false);
        let table_index = policy.table_index.index(year, &frame.income);
        let assessed = threader.settle(
            &us,
            &ca,
            &crate::terminal::members_in_year(&deaths, year),
            filing,
            fx,
            table_index,
        )?;
        let amounts = Assessment::new(
            assessed.as_nominal().clone(),
            us.as_nominal(),
            ca.into_values().map(|r| r.as_nominal().clone()),
            fx,
        );
        let rate = policy.withholding_rates.get(&year).copied();
        let withheld_nominal = withheld.get(&year).copied().unwrap_or_default();
        if (withheld_nominal - amounts.withheld(rate).amount()).abs() > tolerance {
            return Err(NominalReportError::Reconciliation(format!(
                "{year} source withholding differs from annual settlement credit"
            )));
        }
        let due = amounts.net_due(rate).amount();
        let paid = cash.paid_nominal.get(&year).copied().unwrap_or_default();
        let refunded = cash
            .refunded_nominal
            .get(&year)
            .copied()
            .unwrap_or_default();
        // A revised positive bill may refund part of an earlier payment.
        // Reconcile actual net cash with the final bill and this year's debt,
        // rather than assuming refunds exist only when the final bill is < 0.
        let unpaid = due - paid + refunded;
        let carried = path
            .portfolio_state
            .unpaid_nominal_tax_for_year(cashflow::TaxYear(year))
            .amount();
        if unpaid < -tolerance || (unpaid - carried).abs() > tolerance {
            return Err(NominalReportError::Reconciliation(format!(
                "{year} payment/refund does not match assessed liability: unpaid assessments differ from carried debt"
            )));
        }
        let unpaid = unpaid.max(Decimal::ZERO);
        unpaid_total += unpaid;
        let (banks, carry) = threader.loss_state();
        years.push(NominalYearReport {
            year,
            assessed_at: turn,
            assessment_valuation: frame.payment[&month],
            table_index,
            settlement_cad_to_usd: value.cad_to_usd(),
            assessed,
            opening_prepaid_nominal_usd: amounts.prepaid,
            withheld_nominal_usd: Currency::new(withheld_nominal),
            net_due_nominal_usd: Currency::new(due),
            cash_paid_nominal_usd: Currency::new(paid),
            cash_refunded_nominal_usd: Currency::new(refunded),
            unpaid_nominal_usd: Currency::new(unpaid),
            us_loss_carryover_nominal: carry,
            ca_loss_banks_nominal: banks.clone(),
        });
    }
    let book_unpaid = Decimal::from_f64_retain(path.portfolio_state.unpaid_tax_usd())
        .ok_or(NominalReportError::AccountingClockMismatch)?
        * path
            .portfolio_state
            .accounting_valuation()
            .usd_price_level();
    if (unpaid_total - book_unpaid).abs() > tolerance {
        return Err(NominalReportError::Reconciliation(format!(
            "unpaid assessments differ from final account debt: assessed unpaid {unpaid_total}; account debt {book_unpaid}"
        )));
    }
    Ok(NominalPathReport {
        years,
        withholding_real_usd: Currency::new(withholding_real),
        payments_real_usd: Currency::new(cash.paid_real),
        refunds_real_usd: Currency::new(cash.refunded_real),
        unpaid_nominal_usd: Currency::new(unpaid_total),
        unsettled_withholding_years: withheld
            .keys()
            .filter(|year| !turns.contains_key(year))
            .copied()
            .collect(),
    })
}
