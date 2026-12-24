//! A month's phases one at a time, for tests that look between them: each
//! states its part as `run_month` does and calls the proved function
//! `ledger::finish_month` calls for it.
use super::*;
use books::ledger::{Facts, Told};

impl Ledger {
    /// The ledger at `month`, the months before it closed.
    pub(super) fn at(&mut self, month: usize) -> &mut Self {
        self.ledger.state.who.last_closed = month.checked_sub(1);
        self
    }

    /// The month's order for the real dollars `spending` (essential, flexible,
    /// extra) less the `expected_income`, a review in a review month.
    pub(crate) fn trade(
        &mut self,
        month: usize,
        level: f64,
        target: f64,
        spending: [f64; 3],
        expected_income: f64,
    ) -> Result<(), String> {
        let asked = spending.map(|real| self.cents(real));
        let needed = self.at(month).begin_month(asked, expected_income)?;
        self.order(month, level, target, needed, self.reviews(month))
    }

    /// The dollars of cash the month's order is asked for, on a copy.
    pub(super) fn cash_needed(
        &self,
        month: usize,
        spending: [f64; 3],
        expected_income: f64,
    ) -> Decimal {
        let mut copy = self.clone();
        let asked = spending.map(|real| self.cents(real));
        let needed = (copy.at(month))
            .begin_month(asked, expected_income)
            .unwrap();
        Decimal::new(needed as i64, 2)
    }

    /// The month's order for `needed` cents of cash, a review when `review`.
    pub(crate) fn order(
        &mut self,
        month: usize,
        level: f64,
        target: f64,
        needed: u64,
        review: bool,
    ) -> Result<(), String> {
        let Some(chosen) = self.choose(month, level, target, needed, review)? else {
            return Ok(());
        };
        let (before, quote) = (self.cash(), self.quotes());
        let fx = rate_of(self.usd_per_cad * level);
        let (run, terms) = (&mut self.ledger, &self.terms);
        let executed = (chosen.order.as_ref())
            .map(|order| {
                ledger::carry_out(run, &terms.calendar, terms.taxable, month, quote, fx, order)
            })
            .transpose()
            .map_err(refused)?;
        let after = self.cash();
        let state = &mut self.ledger.state;
        let withheld =
            ledger::withdraw_each(state, &self.terms, &chosen.withdrawals).map_err(Self::failed)?;
        self.carried_out(&chosen, executed.as_ref(), [&before, &after], &withheld)
    }

    /// Spend `net_need` real dollars as a month outside a review does: the
    /// rule raises what the taxable account's cash lacks (its lots closest to
    /// their cost, then the accounts of the cash order) and the cash leaves the
    /// taxable account. Returns what could not be raised.
    pub(super) fn spend(&mut self, net_need: f64, level: f64, month: usize) -> Result<f64, String> {
        let needed = self.cents(net_need);
        self.order(month, level, self.stock_share(), needed, false)?;
        if let Some(reason) = self.rule_month.refusal.clone() {
            return Err(reason);
        }
        let cash = &mut self.ledger.state.cash.accounts[self.terms.taxable].cash;
        let taken = (*cash).min(needed);
        *cash -= taken;
        Ok(self.real(needed - taken))
    }

    pub(crate) fn record_wages(&mut self, level: f64, pay: Option<[Wages; 2]>) {
        let (cents, fx) = (self.wages(pay), rate_of(self.usd_per_cad * level));
        ledger::record_pay(&mut self.ledger.state.pay, cents, fx).expect("the year's pay fits");
    }

    pub(crate) fn record_income(&mut self, level: f64, payments: Option<[IncomeTax; 2]>) {
        let facts: [Facts; 2] = self.facts(payments);
        let fx = rate_of(self.usd_per_cad * level);
        let credits = ledger::record_income(&mut self.ledger.state.annual, facts, fx)
            .expect("the year's amounts fit");
        self.report_credits(credits);
    }

    pub(crate) fn pay(
        &mut self,
        month: usize,
        income: f64,
        essential: f64,
        flexible: f64,
        extra: f64,
    ) -> Result<Paid, String> {
        let spending = quiet_spending(income, essential, flexible, extra);
        let told = Told {
            income: self.nominal(income),
            asked: [essential, flexible, extra].map(|real| self.cents(real)),
            ..self.nothing_told(1.)
        };
        let (state, fx) = (&mut self.ledger.state, self.ledger.held.fx);
        let (_, paid) =
            ledger::receive_and_pay(state, &self.terms, month, fx, &told).map_err(refused)?;
        Ok(self.report_paid(&paid, told.asked, &spending))
    }

    pub(crate) fn grow(&mut self, returns: [f64; 2]) {
        let quote = self.quotes();
        ledger::grow_held(&mut self.ledger, &self.terms, quote).expect("a month's growth fits");
        (self.price, self.price_level) = self.grown(returns);
    }

    /// A month at the prices as they stand in which nothing happens.
    fn nothing_told(&self, level: f64) -> Told {
        Told {
            order: None,
            withdrawals: vec![],
            closing_quote: self.quotes(),
            closing_fx: rate_of(self.usd_per_cad * level),
            level: self.level(),
            wages: [[0; 2]; 2],
            facts: [Facts::default(); 2],
            income: 0,
            asked: [0; 3],
        }
    }

    pub(crate) fn pass_at_death(&mut self, month: usize, level: f64) {
        let events = ledger::events_of(&self.ledger.schedule, month);
        let (quote, fx) = (self.quotes(), rate_of(self.usd_per_cad * level));
        ledger::pass_deaths(
            &mut self.ledger,
            &self.terms.calendar,
            month,
            events,
            quote,
            fx,
        )
        .expect("supported inheritance calendar");
    }

    /// The close of the tax year that ends in `month`, or with `last` of the
    /// run. Gives the estate with `last`.
    pub(crate) fn close_tax_year(&mut self, month: usize, level: f64, last: bool) -> f64 {
        let told = self.nothing_told(level);
        let pending = i128::from(self.closed_pending());
        let tables = &*self.owners.tables;
        let closed = ledger::close_year(&mut self.ledger, &self.terms, tables, month, last, &told)
            .expect("the bill fits")
            .expect("the month closes a year");
        self.report_close(&closed, pending, last)
    }
}
