//! A month of the ledger: the shell states it in whole numbers, asks the rule
//! for its order, and the proved ledger runs it (`ledger::begin_month`,
//! `ledger::finish_month`).
use super::{Ledger, Paid, rate_of, refused};
use crate::runner::accounts::{Market, Receipt, Spending};
use books::ledger::{self, Closed, Done, Rest, Spent, Told};

impl Ledger {
    /// Run `month`, the run's `last` or not. `level` is the Canadian dollar's
    /// real value against the opening rate, `target` the month's stock share.
    pub(crate) fn run_month(
        &mut self,
        month: usize,
        level: f64,
        target: f64,
        spending: &Spending,
        market: &Market,
        last: bool,
    ) -> Result<Receipt, String> {
        let mut told = self.told(month, level, spending, market, last);
        let needed = self.begin_month(month, told.asked, spending.expected_income)?;
        let chosen = self.choose(month, level, target, needed, self.reviews(month))?;
        let cash_before = self.cash();
        if let Some(chosen) = &chosen {
            told.order = chosen.order.clone();
            told.withdrawals = chosen.withdrawals.clone();
        }
        let tables = self.owners.tables.clone();
        let table = tables.of(self.year_of(month));
        let done = ledger::finish_month(&mut self.ledger, &self.terms, table, month, &told)
            .map_err(Self::failed)?;
        if let Some(chosen) = &chosen {
            self.carried_out(
                chosen,
                done.executed.as_ref(),
                [&cash_before, &done.cash],
                &done.withheld,
            )?;
        }
        Ok(self.report(&done, &told, spending, market))
    }

    /// The start of a month: the open year's estimate, and the cents of cash
    /// the month needs for the cents `asked` (essential, flexible, extra) less
    /// the real dollars of income expected (`ledger::begin_month`).
    pub(super) fn begin_month(
        &mut self,
        month: usize,
        asked: [u64; 3],
        expected_income: f64,
    ) -> Result<u64, String> {
        let expected = self.nominal(expected_income);
        let tables = self.owners.tables.clone();
        let table = tables.of(self.year_of(month));
        ledger::begin_month(&mut self.ledger, &self.terms, table, month, asked, expected)
            .map_err(refused)
    }

    /// What the proved ledger is told of a month, but its order.
    pub(super) fn told(
        &mut self,
        month: usize,
        level: f64,
        spending: &Spending,
        market: &Market,
        last: bool,
    ) -> Told {
        let (price, price_level) = self.grown(market.returns);
        Told {
            order: None,
            withdrawals: vec![],
            quote: self.quotes(),
            fx: rate_of(self.usd_per_cad * level),
            closing_quote: price.map(super::quote_of),
            closing_fx: rate_of(self.usd_per_cad * market.closing_level),
            level: rate_of(price_level),
            wages: self.wages(month, level, spending.wages),
            facts: self.facts(spending.income_tax),
            income: self.nominal(spending.income),
            asked: [spending.essential, spending.flexible, spending.extra]
                .map(|real| self.cents(real)),
            first_death: self.first_death_in(month),
            last_death: self.owners.last_death == Some(month),
            last,
        }
    }

    /// Real dollars as nominal cents, never negative.
    pub(super) fn cents(&self, real: f64) -> u64 {
        self.nominal(real).max(0) as u64
    }

    /// Each sleeve's price and the price level after a month of real total
    /// `returns` on stocks and bonds, their yields paid out as cash.
    pub(super) fn grown(&self, returns: [f64; 2]) -> ([f64; 2], f64) {
        let inflation = self.monthly_inflation;
        let yields = [self.rules.stock_payout_yield, self.rules.bond_payout_yield];
        let price =
            [0, 1].map(|k| self.price[k] * ((1. + returns[k] - yields[k] / 12.) * inflation));
        (price, self.price_level * inflation)
    }

    /// What a month that failed reports, or a failure that is not recovered.
    pub(super) fn failed(failure: ledger::Failure) -> String {
        match failure {
            ledger::Failure::Refused(fault) => refused(fault),
            ledger::Failure::Short(account) => {
                format!("account {account} holds less than the rule withdrew")
            }
            ledger::Failure::Unfit => panic!("a pretax withdrawal fits the year's figures"),
        }
    }

    /// The month in real dollars: its payment at the price level it was paid
    /// at, and the rest at the level the month closes at, which the prices
    /// move to.
    fn report(
        &mut self,
        done: &Done,
        told: &Told,
        spending: &Spending,
        market: &Market,
    ) -> Receipt {
        let Rest {
            credits,
            spent,
            pending,
            closed,
        } = &done.rest;
        self.report_credits(*credits);
        let paid = self.report_paid(spent, told.asked, spending);
        (self.price, self.price_level) = self.grown(market.returns);
        let mut receipt = Receipt {
            paid,
            stock: self.stock_share(),
            estate: None,
        };
        if let Some(closed) = closed {
            receipt.estate = Some(self.report_close(closed, *pending, told.last));
        }
        if told.last {
            receipt.paid.unfunded += self.terminal_shortfall();
        }
        receipt
    }

    pub(super) fn report_credits(&mut self, credits: [u64; 2]) {
        for credit in credits {
            self.income_withheld += self.real(credit as i64);
        }
    }

    /// What was paid of the spending `asked`.
    pub(super) fn report_paid(
        &mut self,
        paid: &Spent,
        asked: [u64; 3],
        spending: &Spending,
    ) -> Paid {
        self.rule_month.unpaid =
            (asked[0] - paid.essential) + (asked[1] - paid.flexible) + (asked[2] - paid.extra);
        let real = |cents: u64| self.real(cents as i64);
        // A payment made in full is reported as the amount asked, not as its
        // cents converted back, which can lie half a cent either side of it and
        // would leave a caller who sums the shortfalls with a one-sided dust.
        let report = |paid: u64, asked: u64, amount: f64| {
            if paid == asked {
                amount.max(0.)
            } else {
                real(paid)
            }
        };
        Paid {
            essential: report(paid.essential, asked[0], spending.essential),
            flexible: report(paid.flexible, asked[1], spending.flexible),
            extra: report(paid.extra, asked[2], spending.extra),
            unfunded: real(paid.unfunded),
        }
    }

    /// Record a year's close, the closed years' balances and the bill being
    /// `pending` cents before it. With `last`, the end of the horizon, gives
    /// the estate: after a stated last death the death has made its
    /// disposition and the year's return is the survivor's last, so the estate
    /// is what is available less the bill; otherwise what is available less
    /// what was pending and the return of every survivor dying in the month,
    /// a Canadian deemed disposition of the taxable lots.
    pub(super) fn report_close(&mut self, closed: &Closed, pending: i128, last: bool) -> f64 {
        self.assessed_tax += self.real(closed.liability);
        self.tax_settlements += self.real(closed.due);
        self.realized_gain_tax += self.real(closed.gains);
        if let Some(death) = closed.death {
            (self.available() - self.real(pending) - self.real(death)).max(0.)
        } else if last {
            (self.available() - self.real(self.closed_pending())).max(0.)
        } else {
            0.
        }
    }
}
