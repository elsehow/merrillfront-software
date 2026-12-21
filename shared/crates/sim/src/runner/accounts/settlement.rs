//! The scheduled account settlement and close, over the ledger operations they call.

pub(crate) trait Book {
    type Level;
    type Spending;
    type Market;
    type Paid;
    type Receipt;
    type Error;

    fn reviews(&self, month: usize) -> bool;
    fn rebalance(
        &mut self,
        month: usize,
        level: &Self::Level,
        target: &Self::Level,
        spending: &Self::Spending,
    ) -> Result<(), Self::Error>;
    fn record_wages(&mut self, month: usize, level: &Self::Level, spending: &Self::Spending);
    fn record_income(&mut self, level: &Self::Level, spending: &Self::Spending);
    fn pay(
        &mut self,
        month: usize,
        level: &Self::Level,
        spending: &Self::Spending,
    ) -> Result<Self::Paid, Self::Error>;
    fn grow(&mut self, spending: &Self::Spending, market: &Self::Market);
    fn mark(&self, paid: Self::Paid) -> Self::Receipt;
    fn pass_at_death(&mut self, month: usize, level: &Self::Level);
    fn closes_tax_year(&self, month: usize) -> bool;
    fn assess(
        &mut self,
        month: usize,
        level: &Self::Level,
        last: bool,
        receipt: &mut Self::Receipt,
    );
    fn mark_terminal(&self, receipt: &mut Self::Receipt);
}

pub(crate) fn review<B: Book>(
    book: &mut B,
    month: usize,
    level: &B::Level,
    target: &B::Level,
    spending: &B::Spending,
) -> Result<(), B::Error> {
    if book.reviews(month) {
        book.rebalance(month, level, target, spending)?;
    }
    Ok(())
}

pub(crate) fn settle<B: Book>(
    book: &mut B,
    month: usize,
    level: &B::Level,
    spending: &B::Spending,
    market: &B::Market,
) -> Result<B::Receipt, B::Error> {
    book.record_wages(month, level, spending);
    book.record_income(level, spending);
    let paid = book.pay(month, level, spending)?;
    book.grow(spending, market);
    Ok(book.mark(paid))
}

pub(crate) fn close<B: Book>(
    book: &mut B,
    month: usize,
    level: &B::Level,
    last: bool,
    mut receipt: B::Receipt,
) -> B::Receipt {
    book.pass_at_death(month, level);
    if last || book.closes_tax_year(month) {
        book.assess(month, level, last, &mut receipt);
    }
    if last {
        book.mark_terminal(&mut receipt);
    }
    receipt
}
