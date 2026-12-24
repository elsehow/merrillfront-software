//! A month of the ledger: the shell states it in whole numbers, the proved
//! ledger asks the household's rule and runs it (`books::month::month`), and the
//! shell reports it in real dollars.
use super::{Ledger, Paid, RATE, UNITS_PER_TICK, rate_of, refused};
use crate::runner::accounts::{Market, Receipt, Spending};
use books::ledger::{self, Closed, Done, Failure, Rest, Spent, Told};
use books::month::{self, Stopped};
use books::postings::worth;

/// What one month's order did. Cents are the month's nominal cents.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleMonth {
    /// Whether the rule traded nothing because its charges come to more than
    /// there is beyond the cash to keep.
    pub refused: bool,
    /// The cash to keep the rule could not raise.
    pub cash_short: u64,
    /// The fees paid: the charges the trades bore and the fee from cash.
    pub fee: u64,
    /// Spending asked this month and not paid.
    pub unpaid: u64,
}

impl Ledger {
    /// Run the next month, `target` its stock share.
    pub(crate) fn run_month(
        &mut self,
        target: f64,
        spending: &Spending,
        market: &Market,
    ) -> Result<Receipt, String> {
        let month = self.month();
        let last = ledger::events_of(&self.ledger.schedule, month).last;
        let told = self.told(spending, market);
        let (asked, target) = (told.asked, millionths(target));
        let expected = self.nominal(spending.expected_income);
        let (terms, rule, tables) = (&self.terms, &self.rule, &*self.owners.tables);
        let ran = month::month(
            &mut self.ledger,
            terms,
            rule,
            tables,
            told,
            target,
            expected,
        )
        .map_err(|why| self.stopped(month, why))?;
        self.rule_month = RuleMonth {
            refused: ran.refused,
            cash_short: ran.short,
            fee: ran.fees,
            unpaid: 0,
        };
        self.trading_costs += self.real(ran.fees);
        for withheld in &ran.done.withheld {
            self.pretax_withdrawal_tax += self.real(*withheld);
        }
        Ok(self.report(&ran.done, asked, spending, market, last))
    }

    /// What the proved ledger is told of a month, but its order.
    pub(super) fn told(&self, spending: &Spending, market: &Market) -> Told {
        let closing_fx = self.usd_per_cad * market.closing_level;
        assert!(closing_fx.is_finite() && rate_of(closing_fx) > 0);
        let (price, price_level) = self.grown(market.returns);
        Told {
            order: None,
            withdrawals: vec![],
            closing_quote: price.map(super::quote_of),
            closing_fx: rate_of(closing_fx),
            level: rate_of(price_level),
            wages: self.wages(spending.wages),
            facts: self.facts(spending.income_tax),
            income: self.nominal(spending.income),
            asked: [spending.essential, spending.flexible, spending.extra]
                .map(|real| self.cents(real)),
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

    /// What a month that gave out reports, or a failure that is not recovered.
    pub(super) fn stopped(&self, month: usize, why: Stopped) -> String {
        let date = self.date(month);
        let why = match why {
            Stopped::Failed(Failure::Refused(fault)) => refused(fault),
            Stopped::Failed(Failure::Short(account)) => {
                format!("account {account} holds less than the rule withdrew")
            }
            Stopped::Failed(Failure::Unfit) => {
                panic!("a pretax withdrawal fits the year's figures")
            }
            Stopped::Unfit => "the rebalancing rule refuses its settings".into(),
            Stopped::Loss {
                sleeve,
                place,
                pool,
                units,
            } => {
                let (name, ticks) = &self.pools[pool];
                let cents = worth(units, self.quotes()[sleeve]).unwrap_or(u64::MAX);
                format!(
                    "the books recorded a loss that the wash-sale rules bar on the sale of \
                     {} shares of {name}, worth {} dollars, from lot {place}",
                    units as f64 / (ticks * UNITS_PER_TICK) as f64,
                    cents as f64 / 100.,
                )
            }
        };
        format!(
            "the month {}-{:02} failed: {why}",
            date.year(),
            date.month()
        )
    }

    /// The month in real dollars: its payment at the price level it was paid
    /// at, and the rest at the level the month closes at, which the prices
    /// move to.
    fn report(
        &mut self,
        done: &Done,
        asked: [u64; 3],
        spending: &Spending,
        market: &Market,
        last: bool,
    ) -> Receipt {
        let Rest {
            credits,
            spent,
            closed,
        } = &done.rest;
        self.report_credits(*credits);
        let paid = self.report_paid(spent, asked, spending);
        (self.price, self.price_level) = self.grown(market.returns);
        let mut receipt = Receipt {
            paid,
            stock: self.stock_share(),
            estate: None,
        };
        if let Some(closed) = closed {
            self.report_close(closed);
            if last {
                receipt.estate = Some(self.estate(closed));
                receipt.paid.unfunded += self.terminal_shortfall();
            }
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

    pub(super) fn report_close(&mut self, closed: &Closed) {
        self.assessed_tax += self.real(closed.liability);
        self.tax_settlements += self.real(closed.due);
        self.realized_gain_tax += self.real(closed.gains);
    }

    /// What the heirs keep at the end of a run, `closed` its last close: what
    /// is available less the bill, and less what the deaths of any owners
    /// still living would add to it, a Canadian deemed disposition of the
    /// taxable lots.
    pub(super) fn estate(&self, closed: &Closed) -> f64 {
        let bill = i128::from(self.ledger.state.cash.bill) + i128::from(closed.death);
        (self.available() - self.real(bill)).max(0.)
    }

    /// What the accounts cannot pay of the bill at the end of a run, less what
    /// earlier months already reported, which they pay first
    /// (`Simulator/Step/Spec.lean`, `ending`): each plan counts less what its
    /// payer withholds.
    pub(super) fn terminal_shortfall(&self) -> f64 {
        let cash = &self.ledger.state.cash;
        let held = self.less(|a| self.terms.withheld[a].0 as f64 / RATE as f64);
        (self.real(cash.bill) - held.max(self.real(cash.overdue))).max(0.)
    }
}

/// A share in whole millionths.
pub(super) fn millionths(share: f64) -> u32 {
    (share * 1e6).round() as u32
}
