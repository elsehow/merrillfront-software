//! The scheduled policy and book wired into the shared monthly driver.

use super::{MonthStep, Turn, advance_in_place, step_turn_in_place};
use std::ops::{ControlFlow, Range};

/// The ledger a run moves month by month.
pub(crate) trait Book {
    type Level;
    type Spending;
    type Market;
    type Receipt;
    type Error;

    /// The whole of a month, once its spending is chosen: its trades, its
    /// payment, its growth and what closes it, the run's `last` or not.
    fn run_month(
        &mut self,
        month: usize,
        level: &Self::Level,
        target: &Self::Level,
        spending: &Self::Spending,
        market: &Self::Market,
        last: bool,
    ) -> Result<Self::Receipt, Self::Error>;
}

/// An opening target and the policy's own record of its decision.
pub struct Allocation<D, L = f64> {
    pub target: L,
    /// Real value of local currency relative to the start of the path.
    pub level: L,
    pub decision: D,
}

pub(crate) trait Policy<B, L, Sp, M, Rc, Ac> {
    type Choice;
    type Record;
    type Error;

    fn accounting(reason: Ac) -> Self::Error;
    fn decide(
        &mut self,
        book: &B,
        month: usize,
    ) -> Result<Allocation<Self::Choice, L>, Self::Error>;
    fn budget(&mut self, book: &B, month: usize, choice: &Self::Choice) -> (Sp, Self::Record);
    fn market(&mut self, month: usize) -> M;
    fn observe(
        &mut self,
        book: &B,
        month: usize,
        receipt: Rc,
        record: Self::Record,
    ) -> Result<ControlFlow<()>, Self::Error>;
}

pub(crate) fn run<B: Book, P: Policy<B, B::Level, B::Spending, B::Market, B::Receipt, B::Error>>(
    book: B,
    policy: P,
    months: Range<usize>,
) -> Result<usize, P::Error> {
    let mut turn = AccountTurn {
        month: months.start,
        end: months.end,
        last: false,
        book,
        policy,
    };
    advance_in_place(months, &mut turn)
}

struct AccountTurn<B, P> {
    month: usize,
    end: usize,
    last: bool,
    book: B,
    policy: P,
}

impl<B: Book, P: Policy<B, B::Level, B::Spending, B::Market, B::Receipt, B::Error>>
    MonthStep<P::Error> for AccountTurn<B, P>
{
    fn step(&mut self, month: usize) -> Result<ControlFlow<()>, P::Error> {
        self.month = month;
        self.last = month + 1 == self.end;
        step_turn_in_place(self)
    }
}

impl<B: Book, P: Policy<B, B::Level, B::Spending, B::Market, B::Receipt, B::Error>> Turn
    for AccountTurn<B, P>
{
    type Decision = Allocation<P::Choice, B::Level>;
    type Draw = (B::Spending, P::Record, B::Market);
    type Settlement = (B::Receipt, P::Record);
    type Error = P::Error;

    fn decide(&mut self) -> Result<Self::Decision, Self::Error> {
        self.policy.decide(&self.book, self.month)
    }

    fn draw(&mut self, d: &Self::Decision) -> Result<Self::Draw, Self::Error> {
        let (spending, record) = self.policy.budget(&self.book, self.month, &d.decision);
        let market = self.policy.market(self.month);
        Ok((spending, record, market))
    }

    fn settle(
        &mut self,
        d: Self::Decision,
        draw: Self::Draw,
    ) -> Result<Self::Settlement, Self::Error> {
        let (spending, record, market) = draw;
        let run = self.book.run_month(
            self.month, &d.level, &d.target, &spending, &market, self.last,
        );
        match run {
            Ok(receipt) => Ok((receipt, record)),
            Err(reason) => Err(P::accounting(reason)),
        }
    }

    fn close(&mut self, settlement: Self::Settlement) -> Result<ControlFlow<()>, Self::Error> {
        let (receipt, record) = settlement;
        self.policy.observe(&self.book, self.month, receipt, record)
    }
}
