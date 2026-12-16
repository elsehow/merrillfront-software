//! Run a scheduled account path through the same turn phases as an event path.
//!
//! The policy owns its observations and choices. It can read the opening book
//! to set a target, then the reviewed book to set spending. Neither decision
//! takes the month's realized returns. Only this module advances the ledger.
//! The account model in [`crate::account_ledger`]
//! does not infer owners, account transfers at death or missing tax facts.

use super::monthly;
use crate::account_ledger::{Ledger, Paid, Wages};
use std::ops::{ControlFlow, Range};

/// An opening target and the policy's own record of its decision.
pub struct Allocation<D> {
    pub target: f64,
    /// Real value of local currency relative to the start of the path.
    pub level: f64,
    pub decision: D,
}

pub struct Spending {
    /// Gross benefits and external prepayments if reconciling all income.
    pub income_tax: Option<[crate::account_ledger::IncomeTax; 2]>,
    /// Gross tax wages in filer order when using [Ledger::use_monthly_wages].
    /// The separate income field already includes spendable pay.
    pub wages: Option<[Wages; 2]>,
    pub income: f64,
    pub essential: f64,
    pub flexible: f64,
    pub extra: f64,
    pub payout_rate: f64,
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

/// Review a target without advancing time, including on an opening-only quote.
pub fn review(book: &mut Ledger, month: usize, level: f64, target: f64) -> Result<(), String> {
    if book.reviews(month) {
        book.rebalance(target, level, month)?;
    }
    Ok(())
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
    mut decide: impl FnMut(&mut S, &Ledger, usize) -> Result<Allocation<D>, E>,
    mut budget: impl FnMut(&mut S, &Ledger, usize, &D) -> (Spending, R),
    mut market: impl FnMut(&mut S, usize) -> Market,
    mut observe: impl FnMut(&mut S, usize, Receipt, R) -> Result<ControlFlow<()>, E>,
) -> Result<usize, RunError<E>> {
    let end = months.end;
    monthly::advance(months, |month| {
        monthly::step_turn(AccountTurn {
            month,
            last: month + 1 == end,
            book,
            state,
            decide: &mut decide,
            budget: &mut budget,
            market: &mut market,
            observe: &mut observe,
        })
    })
}

struct AccountTurn<'a, S, A, B, M, O> {
    month: usize,
    last: bool,
    book: &'a mut Ledger,
    state: &'a mut S,
    decide: &'a mut A,
    budget: &'a mut B,
    market: &'a mut M,
    observe: &'a mut O,
}

impl<S, D, R, E, A, B, M, O> monthly::Turn for AccountTurn<'_, S, A, B, M, O>
where
    A: FnMut(&mut S, &Ledger, usize) -> Result<Allocation<D>, E>,
    B: FnMut(&mut S, &Ledger, usize, &D) -> (Spending, R),
    M: FnMut(&mut S, usize) -> Market,
    O: FnMut(&mut S, usize, Receipt, R) -> Result<ControlFlow<()>, E>,
{
    type Decision = Allocation<D>;
    type Draw = (Spending, R, Market);
    type Settlement = (Receipt, R, f64);
    type Error = RunError<E>;

    fn decide(&mut self) -> Result<Self::Decision, Self::Error> {
        (self.decide)(self.state, self.book, self.month).map_err(RunError::Policy)
    }

    fn trade(&mut self, d: &Self::Decision) -> Result<(), Self::Error> {
        review(self.book, self.month, d.level, d.target).map_err(RunError::Accounting)
    }

    fn draw(&mut self, d: &Self::Decision) -> Result<Self::Draw, Self::Error> {
        let (spending, record) = (self.budget)(self.state, self.book, self.month, &d.decision);
        let market = (self.market)(self.state, self.month);
        Ok((spending, record, market))
    }

    fn settle(
        &mut self,
        d: Self::Decision,
        draw: Self::Draw,
    ) -> Result<Self::Settlement, Self::Error> {
        let (spending, record, market) = draw;
        self.book.record_wages(self.month, d.level, spending.wages);
        self.book.record_income(d.level, spending.income_tax);
        let paid = self
            .book
            .pay(
                self.month,
                d.level,
                spending.income,
                spending.essential,
                spending.flexible,
                spending.extra,
            )
            .map_err(RunError::Accounting)?;
        self.book.grow(market.returns, spending.payout_rate);
        let receipt = Receipt {
            paid,
            stock: self.book.stock_share(),
            resources: self.book.resources(),
            estate: None,
        };
        Ok((receipt, record, market.closing_level))
    }

    fn close(&mut self, settlement: Self::Settlement) -> Result<ControlFlow<()>, Self::Error> {
        let (mut receipt, record, level) = settlement;
        self.book.pass_at_death(self.month, level);
        if self.last || self.book.closes_tax_year(self.month) {
            receipt.estate = Some(self.book.close_tax_year(self.month, level, self.last));
        }
        if self.last {
            receipt.paid.unfunded += self.book.terminal_shortfall();
            receipt.resources = self.book.resources();
        }
        (self.observe)(self.state, self.month, receipt, record).map_err(RunError::Policy)
    }
}
