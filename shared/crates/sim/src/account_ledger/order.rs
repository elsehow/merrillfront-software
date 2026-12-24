//! The month's order: the household's one rebalancing rule decides what to
//! sell, buy, exchange and withdraw, and the proved ledger carries it out.
//!
//! - The rule is asked once a month, with the book as it stands before any of
//!   the month's trades: a review in the section's review months, else a run
//!   that only raises the cash to keep and, when the section says so, invests
//!   spare cash. It is not asked when `rule::idle` says nothing would trade.
//! - The cash needed beyond the section's reserve is the bill due, overdue
//!   included, and the month's essential, flexible and extra spending, less
//!   the income expected, never below zero, in the month's nominal cents.
//! - The month's target is given to the rule in whole millionths, and the
//!   section's dollar settings at the month's price level.
//! - A month the rule gives a reason not to trade in (`rule::NoTrade`) trades
//!   nothing, and records the reason. Any other failure of the rule is a fault:
//!   it ends the path with an error that names the month.
//! - Otherwise the basket becomes one [`ledger::Order`]: each sale a pick of
//!   its lot's units, with its pool's order and the charge on it, each
//!   sheltered account's exchange a row of the plan in cents, each purchase
//!   its whole shares in units and its charge, and the fee in cents: what the
//!   trades do not bear of the rule's estimated fees. A
//!   share of a pool is its opening price in ticks times `UNITS_PER_TICK`
//!   units.
//!   [`ledger::execute`] carries it out, then [`ledger::withdraw`] each
//!   withdrawal, in the rule's order. An order that trades nothing is not
//!   executed.
//! - An order's charge (the broker's commission and the spread, a worse fill
//!   than the mark) is part of its trade: a sale is paid its worth at the mark
//!   less the charge, and a purchase costs its worth and the charge, in the
//!   books of both countries. Only a sale's charge larger than its worth is
//!   paid from the cash, with the fee: the rule sells lots worth less than
//!   their charge when the band or the cash to keep calls for them.
//! - The ledger's cents must be the rule's: every pool's sale proceeds, its
//!   lots valued once as one order, less its charge, every purchase's cost at
//!   the mark with its charge, every
//!   sheltered account's change of cash, and every withdrawal's withholding
//!   and net. A difference is an error
//!   that ends the path, not a month without trade.
use super::holdings::Holdings;
use super::rule_facts::place_of;
use super::{BOND, Ledger, STOCK, Taxable, UNITS_PER_TICK, rate_of, refused};
use books::ledger::{self, Executed, Order};
use books::lots::Pick;
use books::postings::worth;
use rebalance::policy::RebalancingRule;
use rebalance::rule::{self, Basket, Withdrawal};
use rust_decimal::{Decimal, RoundingStrategy};
use std::collections::BTreeMap;
use std::sync::Arc;

/// What one month's order did. Cents are the month's nominal cents.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleMonth {
    /// Whether the rule was asked; when not, the household held nothing or
    /// `rule::idle` held.
    pub called: bool,
    /// The rule's reason not to trade, when it had one; nothing traded.
    pub refusal: Option<String>,
    /// Requests the rule decided, windows of lots it was asked again with
    /// because a window did not stand, whether a request offered every lot
    /// of a household holding more than a first window of them, and whether
    /// a window the rule had a reason not to trade on was asked again with
    /// every lot.
    pub requests: u32,
    pub widened: u32,
    pub fallback: bool,
    pub retried: bool,
    /// The cash to keep the rule could not raise.
    pub cash_short: u64,
    /// The fees paid: the charges the trades bore and the fee from cash.
    pub fee: u64,
    /// Stocks whose gain lots all wait for the long-term rate.
    pub held_back: u32,
    /// Funds a recent loss barred from purchase: the rule bought none of them.
    pub barred: u32,
    /// Spending asked this month and not paid.
    pub unpaid: u64,
}

/// The months' records added up since the opening. Cents are each month's
/// nominal cents.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleTally {
    pub months: u32,
    pub calls: u32,
    pub idle: u32,
    /// Refusals by calendar month (1 to 12) and reason.
    pub refusals: BTreeMap<(u32, String), u32>,
    pub requests: u32,
    pub widened: u32,
    pub fallbacks: u32,
    pub retries: u32,
    pub cash_short: u64,
    pub fees: u64,
    pub held_back: u32,
    pub barred: u32,
    pub unpaid: u64,
}

impl RuleTally {
    fn add(&mut self, calendar_month: u32, month: &RuleMonth) {
        self.months += 1;
        if month.called {
            self.calls += 1;
        } else {
            self.idle += 1;
        }
        if let Some(reason) = &month.refusal {
            *self
                .refusals
                .entry((calendar_month, reason.clone()))
                .or_default() += 1;
        }
        self.requests += month.requests;
        self.widened += month.widened;
        self.fallbacks += u32::from(month.fallback);
        self.retries += u32::from(month.retried);
        self.cash_short = self.cash_short.saturating_add(month.cash_short);
        self.fees = self.fees.saturating_add(month.fee);
        self.held_back += month.held_back;
        self.barred += month.barred;
    }
}

fn dollars(cents: i128) -> Decimal {
    Decimal::from_i128_with_scale(cents, 2)
}

/// Dollars the rule states in whole cents, as cents.
fn whole_cents(usd: Decimal) -> Result<i64, String> {
    let cents = usd * Decimal::ONE_HUNDRED;
    if cents.fract() != Decimal::ZERO {
        return Err(format!("the rule's {usd} dollars are not whole cents"));
    }
    i64::try_from(cents).map_err(|_| format!("the rule's {usd} dollars are out of range"))
}

/// An exact dollar amount to the nearest cent, ties to even, as the proved
/// postings round a worth.
fn nearest_cents(usd: Decimal) -> Result<i64, String> {
    whole_cents(usd.round_dp_with_strategy(2, RoundingStrategy::MidpointNearestEven))
}

impl Ledger {
    /// The cash needed beyond the section's reserve in `month`, in dollars:
    /// the bill, the month's fresh dues (`ledger::fall_due`) as the
    /// withholding recorded before the month leaves them, so never less than
    /// what falls due, the month's own withholding being recorded after the
    /// order, and the real dollars `spending` (essential, flexible, extra)
    /// less the real dollars `expected_income`, at today's price level,
    /// never negative.
    pub(super) fn cash_needed(
        &self,
        month: usize,
        spending: [f64; 3],
        expected_income: f64,
    ) -> Decimal {
        let asked: i128 = spending
            .iter()
            .map(|&real| i128::from(self.nominal(real).max(0)))
            .sum();
        let mut owing = self.state.owing;
        let falling = ledger::fall_due(
            &mut owing,
            &self.state.annual,
            self.calendar_month(month),
            self.estimate,
        )
        .expect("the tax falling due fits");
        let need = i128::from(self.state.cash.bill) + i128::from(falling) + asked
            - i128::from(self.nominal(expected_income));
        dollars(need.max(0))
    }

    /// The month's order, given the month's spending (essential, flexible,
    /// extra) and the income expected, in real dollars: a review in the
    /// section's review months. `level` is the Canadian dollar's real value
    /// against the opening rate, `target` the month's stock share. The
    /// month's first phase, so the month begins with it ([`Self::begin_month`]).
    pub(crate) fn trade(
        &mut self,
        month: usize,
        level: f64,
        target: f64,
        spending: [f64; 3],
        expected_income: f64,
    ) -> Result<(), String> {
        self.begin_month();
        let needed = self.cash_needed(month, spending, expected_income);
        self.order(month, level, target, needed, self.reviews(month))
    }

    /// The rule's order for `month` with `needed` dollars of cash needed
    /// beyond the reserve, a review when `review`, carried out.
    pub(crate) fn order(
        &mut self,
        month: usize,
        level: f64,
        target: f64,
        needed: Decimal,
        review: bool,
    ) -> Result<(), String> {
        let mut record = RuleMonth::default();
        let price_level = Decimal::from_i128_with_scale(i128::from(self.level()), 12);
        let section = self.rules.rebalancing_rule.clone();
        let cash = dollars(i128::from(self.state.cash.accounts[self.taxable].cash));
        let at_level = section.clone().at_price_level(price_level)?;
        if !self.holds_nothing()
            && !rule::idle(&at_level, cash, needed, self.sheltered_cash(), review)
        {
            record.called = true;
            let month_target = Decimal::from_i128_with_scale((target * 1e6).round() as i128, 6);
            // The cash the month needs from sales, beyond the taxable cash.
            let raise = f64::try_from(needed + at_level.min_cash_reserve - cash).unwrap_or(0.);
            let basket = self.propose_month(month, level, raise, |facts| {
                facts.household(section.clone(), price_level, month_target, needed, review)
            });
            let (basket, how) = basket.map_err(|fault| {
                let date = self.date(month);
                format!(
                    "the rebalancing rule failed in {}-{:02}: {fault}",
                    date.year(),
                    date.month()
                )
            })?;
            record.requests = how.calls;
            record.widened = how.widened;
            record.fallback = how.fallback;
            record.retried = how.refused;
            match basket {
                Ok(basket) => self.carry_out(month, level, &basket, &mut record)?,
                Err(reason) => record.refusal = Some(reason.to_string()),
            }
        }
        self.rule.add(self.calendar_month(month), &record);
        self.rule_month = record;
        Ok(())
    }

    /// Whether the household holds nothing: no account has cash and every
    /// holding is worth nothing at the month's quotes, the figures the rule's
    /// request states. The rule refuses such a household and would do nothing,
    /// so its month is idle.
    fn holds_nothing(&self) -> bool {
        let quotes = self.quotes();
        let worthless = |units: [u64; 2]| {
            [STOCK, BOND]
                .into_iter()
                .all(|k| worth(units[k], quotes[k]) == Some(0))
        };
        worthless(self.lots())
            && (self.state.cash.accounts.iter().enumerate()).all(|(a, account)| {
                account.cash == 0 && (a == self.taxable || worthless(account.units))
            })
    }

    /// The cash of the sheltered accounts, in all.
    pub(crate) fn sheltered_cash(&self) -> Decimal {
        (self.state.cash.accounts.iter().enumerate())
            .filter(|(a, _)| *a != self.taxable)
            .map(|(_, account)| dollars(i128::from(account.cash)))
            .sum()
    }

    /// The charge on one order of `shares` shares of a sleeve's pool at the
    /// month's quotes (the broker's commission and the spread), under the
    /// section at the month's price level, as the rule charges it
    /// (`rule::sale_charge`).
    fn charge(
        &self,
    ) -> Result<impl Fn(usize, usize, Decimal) -> Result<u64, String> + use<>, String> {
        let section = self.section_at_level()?;
        let (quotes, share_ticks) = (self.quotes(), self.share_ticks.clone());
        Ok(move |sleeve: usize, pool: usize, shares: Decimal| {
            let price = super::rule_facts::pool_price(&share_ticks, quotes[sleeve], pool);
            rule::sale_charge(&section, shares, price * shares)
        })
    }

    /// The section at the month's price level, as the rule reads it.
    fn section_at_level(&self) -> Result<RebalancingRule, String> {
        let price_level = Decimal::from_i128_with_scale(i128::from(self.level()), 12);
        self.rules
            .rebalancing_rule
            .clone()
            .at_price_level(price_level)
    }

    /// The ledger's order for a basket. Each pool's sales bear the charge on
    /// its order and each purchase its own (the broker's commission and the
    /// spread); the fee paid from the taxable cash is the rest of the rule's
    /// estimated fees: the part of a charge larger than its order is worth.
    fn order_of(&self, basket: &Basket) -> Result<Order, String> {
        let section = &self.rules.rebalancing_rule;
        let units = |shares: Decimal, pool: usize| units_of(&self.share_ticks, shares, pool);
        let sold: Vec<(usize, Decimal)> = (basket.sells.iter())
            .map(|sale| (sale.lot, sale.shares))
            .collect();
        let charge = self.charge()?;
        let sales = picks_of(&self.books, &self.share_ticks, &sold, &charge)?.map(|picks| {
            picks
                .into_iter()
                .map(|(_, pick)| pick)
                .collect::<Vec<Pick>>()
        });
        let quotes = self.quotes();
        let mut borne = 0u64;
        for (sleeve, picks) in sales.iter().enumerate() {
            let mut orders = BTreeMap::new();
            for pick in picks {
                let pool = self.books[sleeve].index.lots[pick.place].pool;
                orders.insert(pool, (pick.charge, pick.order));
            }
            for (charge, order) in orders.into_values() {
                let worth =
                    worth(order, quotes[sleeve]).ok_or("the rule's sales are out of range")?;
                borne += charge.min(worth);
            }
        }
        let mut buys = [0u64; 2];
        let mut charges = [0u64; 2];
        for purchase in &basket.buys {
            let sleeve = if purchase.symbol == section.stock_fund {
                STOCK
            } else if purchase.symbol == section.bond_fund {
                BOND
            } else {
                return Err(format!(
                    "the rule bought {}, not a fund it buys",
                    purchase.symbol
                ));
            };
            let pool = self.books[sleeve].purchase_pool();
            buys[sleeve] = buys[sleeve]
                .checked_add(units(purchase.shares, pool)?)
                .ok_or("the rule's purchases are out of range")?;
            let charged = u64::try_from(
                whole_cents(purchase.commission_usd)? + whole_cents(purchase.spread_usd)?,
            )
            .map_err(|_| "the rule's charge is negative")?;
            charges[sleeve] += charged;
            borne += charged;
        }
        let mut plan = vec![[0i64; 2]; self.state.cash.accounts.len()];
        for exchange in &basket.exchanges {
            let row = plan
                .get_mut(exchange.account)
                .filter(|_| exchange.account != self.taxable)
                .ok_or("the rule exchanged in an account that is not sheltered")?;
            *row = [
                whole_cents(exchange.stock_usd)?,
                whole_cents(exchange.bond_usd)?,
            ];
        }
        let fee = u64::try_from(whole_cents(basket.measures.estimated_fees_usd)?)
            .ok()
            .and_then(|fees| fees.checked_sub(borne))
            .ok_or("the rule's fee is less than the charges its trades bear")?;
        Ok(Order {
            plan,
            sales,
            fee,
            buys,
            charges,
        })
    }

    /// What the books would record of the rule's sales at `month`'s quotes and
    /// the exchange level `level`, for the rule's loss check: the sales the
    /// ledger would carry out for them ([`picks_of`]), each sleeve's on a copy
    /// of its books (`Holdings::losses`).
    pub(crate) fn booked(&self, month: usize, level: f64) -> rule::Booked {
        let books = self.books.clone();
        let share_ticks = self.share_ticks.clone();
        let quotes = self.quotes();
        let fx = rate_of(self.usd_per_cad * level);
        let date = self.date(month);
        let charge = self.charge();
        Arc::new(move |sold: &[(usize, Decimal)]| {
            let charge = charge.as_ref().map_err(Clone::clone)?;
            let mut recorded = vec![[false; 2]; sold.len()];
            for (sleeve, picks) in picks_of(&books, &share_ticks, sold, charge)?
                .into_iter()
                .enumerate()
            {
                let only: Vec<Pick> = picks.iter().map(|(_, pick)| *pick).collect();
                let flags = books[sleeve]
                    .losses(&only, quotes[sleeve], fx, date)
                    .filter(|flags| flags.len() == picks.len())
                    .ok_or("the books would not carry out the rule's sales")?;
                for ((at, _), lost) in picks.iter().zip(flags) {
                    recorded[*at] = lost;
                }
            }
            Ok(recorded)
        })
    }

    /// Carry out the rule's basket: its order, then its withdrawals.
    fn carry_out(
        &mut self,
        month: usize,
        level: f64,
        basket: &Basket,
        record: &mut RuleMonth,
    ) -> Result<(), String> {
        let order = self.order_of(basket)?;
        record.cash_short = u64::try_from(whole_cents(basket.measures.cash_short_usd)?)
            .map_err(|_| "the rule's cash short is negative")?;
        record.held_back = basket.held_back.len() as u32;
        record.barred = basket.barred.len() as u32;
        let trades = order.fee > 0
            || order.buys != [0; 2]
            || order.sales.iter().any(|picks| !picks.is_empty())
            || order.plan.iter().any(|row| *row != [0; 2]);
        if trades {
            let before = self.sheltered_units();
            let cash_before: Vec<u64> = self.state.cash.accounts.iter().map(|a| a.cash).collect();
            let quote = self.quotes();
            let mut lots = Taxable {
                fx: rate_of(self.usd_per_cad * level),
                date: self.date(month),
                books: &mut self.books,
                gains: &mut self.state.tallies.gains,
                sales: &mut self.state.tallies.rows,
            };
            let executed = ledger::execute(
                &mut self.state.cash,
                &mut self.state.who,
                &mut lots,
                self.taxable,
                month,
                quote,
                &order,
            )
            .map_err(|fault| format!("the ledger refused the rule's order: {}", refused(fault)))?;
            self.agree(basket, &executed, &cash_before)?;
            // The fees the household paid: the charges its trades bore and
            // the fee from the taxable cash.
            let fees = whole_cents(basket.measures.estimated_fees_usd)?;
            self.trading_costs += self.real(fees);
            record.fee = fees as u64;
            self.note_purchases(&before, month);
        }
        for row in &basket.withdrawals {
            self.withdraw(row)?;
        }
        Ok(())
    }

    /// Refused unless the ledger's cents are the rule's: each sleeve's sale
    /// proceeds and purchase costs at the marks, and each exchanging account's
    /// change of cash, from `cash_before` the order.
    fn agree(
        &self,
        basket: &Basket,
        executed: &Executed,
        cash_before: &[u64],
    ) -> Result<(), String> {
        let section = &self.rules.rebalancing_rule;
        let (mut sold, mut bought) = ([0i64; 2], [0i64; 2]);
        // A pool's lots are one order, valued once: its shares at its price,
        // less the charge on it, while that is less.
        let at_level = self.section_at_level()?;
        let mut orders: BTreeMap<&str, (usize, Decimal, Decimal)> = BTreeMap::new();
        for sale in &basket.sells {
            let order = orders.entry(sale.symbol.as_str()).or_insert((
                place_of(sale.lot).0,
                Decimal::ZERO,
                Decimal::ZERO,
            ));
            order.1 += sale.value_usd;
            order.2 += sale.shares;
        }
        for (sleeve, value, shares) in orders.into_values() {
            let worth = nearest_cents(value)?;
            let charge = rule::sale_charge(&at_level, shares, value)?;
            sold[sleeve] += worth - worth.min(charge as i64);
        }
        for purchase in &basket.buys {
            let sleeve = if purchase.symbol == section.stock_fund {
                STOCK
            } else {
                BOND
            };
            bought[sleeve] += whole_cents(purchase.mark_value_usd)?
                + whole_cents(purchase.commission_usd)?
                + whole_cents(purchase.spread_usd)?;
        }
        let ledger_cents = |cents: [u64; 2]| cents.map(|c| c as i64);
        if ledger_cents(executed.sold) != sold || ledger_cents(executed.bought) != bought {
            return Err(format!(
                "the ledger's sales {:?} and purchases {:?} differ from the rule's {sold:?} and \
                 {bought:?} cents",
                executed.sold, executed.bought
            ));
        }
        for exchange in &basket.exchanges {
            let a = exchange.account;
            let change = self.state.cash.accounts[a].cash as i64 - cash_before[a] as i64;
            if change != whole_cents(exchange.cash_usd)? {
                return Err(format!(
                    "account {a}'s cash changed by {change} cents, the rule's by {}",
                    exchange.cash_usd
                ));
            }
        }
        Ok(())
    }

    /// One of the rule's withdrawals, by the proved ledger; refused unless
    /// the account holds the gross and the withholding and net are the rule's.
    fn withdraw(&mut self, row: &Withdrawal) -> Result<(), String> {
        let gross = u64::try_from(whole_cents(row.gross_usd)?)
            .map_err(|_| "the rule's withdrawal is negative")?;
        let people = self.withdrawal_people();
        let (rate, toward) = self.withheld[row.account];
        let withheld = ledger::withdraw(
            &mut self.state.cash,
            &mut self.state.annual,
            self.taxable,
            row.account,
            gross,
            &self.pretax,
            rate,
            &people,
            toward,
        )
        .map_err(Self::failed)?
        .ok_or_else(|| format!("account {} holds less than the rule withdrew", row.account))?;
        let net = gross - withheld;
        if (withheld as i64, net as i64)
            != (whole_cents(row.withheld_usd)?, whole_cents(row.net_usd)?)
        {
            return Err(format!(
                "the ledger withheld {withheld} and paid {net} cents, the rule {} and {}",
                row.withheld_usd, row.net_usd
            ));
        }
        self.pretax_withdrawal_tax += self.real(withheld as i64);
        Ok(())
    }
}

/// Shares of a pool in its units: a share holds its opening price in ticks
/// times `UNITS_PER_TICK`.
fn units_of(share_ticks: &[u64], shares: Decimal, pool: usize) -> Result<u64, String> {
    let per_share = share_ticks[pool] * UNITS_PER_TICK;
    let units = shares * Decimal::from(per_share);
    if units.fract() != Decimal::ZERO || units <= Decimal::ZERO {
        return Err(format!("the rule traded {shares} shares, not whole units"));
    }
    u64::try_from(units).map_err(|_| format!("the rule's {shares} shares are out of range"))
}

/// The ledger's listed sales for the rule's sales `sold`, each (lot, shares):
/// for each sleeve, the picks in the order of their lots' places, each with
/// the index in `sold` it is for. Each pool's sales are one order: each of
/// its picks carries the order's units and the charge on it, `charge` of the
/// sleeve, the pool and the order's shares.
fn picks_of(
    books: &[Holdings; 2],
    share_ticks: &[u64],
    sold: &[(usize, Decimal)],
    charge: &dyn Fn(usize, usize, Decimal) -> Result<u64, String>,
) -> Result<[Vec<(usize, Pick)>; 2], String> {
    let mut sales: [Vec<(usize, Pick)>; 2] = [vec![], vec![]];
    let mut orders: BTreeMap<(usize, usize), (Decimal, u64)> = BTreeMap::new();
    let mut pools: [Vec<usize>; 2] = [vec![], vec![]];
    for (at, &(lot, shares)) in sold.iter().enumerate() {
        let (sleeve, place) = place_of(lot);
        let pool = books[sleeve]
            .index
            .lots
            .get(place)
            .ok_or("the rule sold a lot the ledger does not hold")?
            .pool;
        let units = units_of(share_ticks, shares, pool)?;
        let order = orders.entry((sleeve, pool)).or_default();
        order.0 += shares;
        order.1 = order
            .1
            .checked_add(units)
            .ok_or("the rule's sales are out of range")?;
        pools[sleeve].push(pool);
        sales[sleeve].push((
            at,
            Pick {
                place,
                units,
                charge: 0,
                order: 0,
            },
        ));
    }
    for (sleeve, picks) in sales.iter_mut().enumerate() {
        for ((_, pick), pool) in picks.iter_mut().zip(&pools[sleeve]) {
            let (shares, units) = orders[&(sleeve, *pool)];
            pick.charge = charge(sleeve, *pool, shares)?;
            pick.order = units;
        }
        picks.sort_by_key(|(_, pick)| pick.place);
    }
    Ok(sales)
}
