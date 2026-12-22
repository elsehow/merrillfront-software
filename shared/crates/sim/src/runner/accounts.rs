//! Run a scheduled account path through the same turn phases as an event path.
//!
//! The policy owns its observations and choices. It reads the opening book to
//! set a target and then, before any of the month's trades, to set spending;
//! the month's trades are given that spending. Neither decision takes the
//! month's realized returns. Only this module advances the ledger.
//! The account model in [`crate::account_ledger`]
//! does not infer owners, account transfers at death or missing tax facts.

use super::monthly::scheduled::{self, Policy, settlement};
use crate::account_ledger::{Ledger, Paid, Wages};
use std::ops::{ControlFlow, Range};

pub use scheduled::Allocation;

pub struct Spending {
    /// Gross benefits and external prepayments.
    pub income_tax: Option<[crate::account_ledger::IncomeTax; 2]>,
    /// Gross tax wages in filer order.
    /// The separate income field already includes spendable pay.
    pub wages: Option<[Wages; 2]>,
    pub income: f64,
    /// The income the plan expects this month, known before the month's
    /// trades: the month's order keeps cash for the spending less it.
    pub expected_income: f64,
    pub essential: f64,
    pub flexible: f64,
    pub extra: f64,
}

pub struct Market {
    /// Real total returns on stocks and bonds.
    pub returns: [f64; 2],
    pub closing_level: f64,
}

/// Intermediate marks follow growth, before the next bill is assessed.
/// At the horizon resources are net of the last bill and any newly
/// uncovered liability is included in the reported shortfall.
pub struct Receipt {
    pub paid: Paid,
    pub stock: f64,
    pub resources: f64,
    pub estate: Option<f64>,
}

/// A failed path has no receipt. Discard its state, including any
/// postings made before the failing phase.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum RunError<E> {
    #[error("accounting: {0}")]
    Accounting(String),
    #[error("{0}")]
    Policy(E),
}

/// Review a target without advancing time, including on an opening-only quote:
/// the rule's order as a review, with no cash needed beyond its reserve.
pub fn review(book: &mut Ledger, month: usize, level: f64, target: f64) -> Result<(), String> {
    book.order(month, level, target, rust_decimal::Decimal::ZERO, true)
}

/// Run to the horizon, or stop after a complete month at the observer's request.
/// A projection may start from a copy of the opening ledger and policy state at
/// any month. Indices stay absolute so calendar reviews and tax years don't
/// restart. The range ends at the plan horizon, never at an intermediate mark.
///
/// The policy can carry a decision from allocation to budgeting and a record
/// from budgeting to reporting. Neither needs mutable access to the ledger.
pub fn run<S, D, R, E>(
    book: &mut Ledger,
    state: &mut S,
    months: Range<usize>,
    decide: impl FnMut(&mut S, &Ledger, usize) -> Result<Allocation<D>, E>,
    budget: impl FnMut(&mut S, &Ledger, usize, &D) -> (Spending, R),
    market: impl FnMut(&mut S, usize) -> Market,
    observe: impl FnMut(&mut S, usize, Receipt, R) -> Result<ControlFlow<()>, E>,
) -> Result<usize, RunError<E>> {
    scheduled::run(
        book,
        Callbacks {
            state,
            decide,
            budget,
            market,
            observe,
        },
        months,
    )
}

struct Callbacks<'a, S, A, B, M, O> {
    state: &'a mut S,
    decide: A,
    budget: B,
    market: M,
    observe: O,
}

impl<S, D, R, E, A, B, M, O> Policy<&mut Ledger, f64, Spending, Market, Receipt, String>
    for Callbacks<'_, S, A, B, M, O>
where
    A: FnMut(&mut S, &Ledger, usize) -> Result<Allocation<D>, E>,
    B: FnMut(&mut S, &Ledger, usize, &D) -> (Spending, R),
    M: FnMut(&mut S, usize) -> Market,
    O: FnMut(&mut S, usize, Receipt, R) -> Result<ControlFlow<()>, E>,
{
    type Choice = D;
    type Record = R;
    type Error = RunError<E>;

    fn accounting(reason: String) -> Self::Error {
        RunError::Accounting(reason)
    }

    fn closing_level(market: &Market) -> f64 {
        market.closing_level
    }

    fn decide(&mut self, book: &&mut Ledger, month: usize) -> Result<Allocation<D>, Self::Error> {
        (self.decide)(self.state, book, month).map_err(RunError::Policy)
    }

    fn budget(&mut self, book: &&mut Ledger, month: usize, choice: &D) -> (Spending, R) {
        (self.budget)(self.state, book, month, choice)
    }

    fn market(&mut self, month: usize) -> Market {
        (self.market)(self.state, month)
    }

    fn observe(
        &mut self,
        month: usize,
        receipt: Receipt,
        record: R,
    ) -> Result<ControlFlow<()>, Self::Error> {
        (self.observe)(self.state, month, receipt, record).map_err(RunError::Policy)
    }
}

impl settlement::Book for &mut Ledger {
    type Level = f64;
    type Spending = Spending;
    type Market = Market;
    type Paid = Paid;
    type Receipt = Receipt;
    type Error = String;

    fn trade(
        &mut self,
        month: usize,
        level: &f64,
        target: &f64,
        spending: &Spending,
    ) -> Result<(), String> {
        let asked = [spending.essential, spending.flexible, spending.extra];
        Ledger::trade(
            self,
            month,
            *level,
            *target,
            asked,
            spending.expected_income,
        )
    }

    fn record_wages(&mut self, month: usize, level: &f64, spending: &Spending) {
        Ledger::record_wages(self, month, *level, spending.wages);
    }

    fn record_income(&mut self, level: &f64, spending: &Spending) {
        Ledger::record_income(self, *level, spending.income_tax);
    }

    fn pay(&mut self, month: usize, spending: &Spending) -> Result<Paid, String> {
        Ledger::pay(
            self,
            month,
            spending.income,
            spending.essential,
            spending.flexible,
            spending.extra,
        )
    }

    fn grow(&mut self, _: &Spending, market: &Market) {
        Ledger::grow(self, market.returns);
        self.end_month(market.closing_level);
    }

    fn mark(&self, paid: Paid) -> Receipt {
        Receipt {
            paid,
            stock: self.stock_share(),
            resources: self.resources(),
            estate: None,
        }
    }

    fn pass_at_death(&mut self, month: usize, level: &f64) {
        Ledger::pass_at_death(self, month, *level);
    }

    fn closes_tax_year(&self, month: usize) -> bool {
        Ledger::closes_tax_year(self, month)
    }

    fn assess(&mut self, month: usize, level: &f64, last: bool, receipt: &mut Receipt) {
        receipt.estate = Some(self.close_tax_year(month, *level, last));
    }

    fn mark_terminal(&self, receipt: &mut Receipt) {
        receipt.paid.unfunded += self.terminal_shortfall();
        receipt.resources = self.resources();
    }
}
