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
//! - Otherwise the basket becomes one [`Order`]: each sale a pick of
//!   its lot's units, with its pool's order and the charge on it, each
//!   sheltered account's exchange a row of the plan in cents, each purchase
//!   its whole shares in units and its charge, and the fee in cents: what the
//!   trades do not bear of the rule's estimated fees. A
//!   share of a pool is its opening price in ticks times `UNITS_PER_TICK`
//!   units.
//!   The proved month (`ledger::finish_month`) carries it out, then makes each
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
use super::holdings::{Holdings, Reads};
use super::rule_facts::{place_of, reference};
use super::{BOND, Ledger, STOCK, UNITS_PER_TICK, rate_of};
use books::ledger::{Executed, Order};
use books::lots::Pick;
use books::postings::worth;
use rebalance::policy::RebalancingRule;
use rebalance::rule::{self, Basket};
use rust_decimal::{Decimal, RoundingStrategy};
use std::collections::BTreeMap;

/// What one month's order did. Cents are the month's nominal cents.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RuleMonth {
    /// Whether the rule was asked; when not, the household held nothing or
    /// `rule::idle` held.
    pub called: bool,
    /// The rule's reason not to trade, when it had one; nothing traded.
    pub refusal: Option<String>,
    /// The cash to keep the rule could not raise.
    pub cash_short: u64,
    /// The fees paid: the charges the trades bore and the fee from cash.
    pub fee: u64,
    /// Funds a recent loss barred from purchase: the rule bought none of them.
    pub barred: u32,
    /// Spending asked this month and not paid.
    pub unpaid: u64,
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

/// A basket the rule gave, as the ledger is told it.
pub(super) struct Chosen {
    basket: Basket,
    /// Its order, none if it trades nothing.
    pub(super) order: Option<Order>,
    /// Its withdrawals in turn, each the account and the gross in cents.
    pub(super) withdrawals: Vec<(usize, u64)>,
}

impl Ledger {
    /// The rule's order for `month` with `needed` cents of cash needed
    /// beyond the reserve, a review when `review`; none when it trades nothing
    /// for a reason it gives or is not asked. `level` is the Canadian dollar's
    /// real value against the opening rate, `target` the month's stock share.
    pub(super) fn choose(
        &mut self,
        month: usize,
        level: f64,
        target: f64,
        needed: u64,
        review: bool,
    ) -> Result<Option<Chosen>, String> {
        let needed = dollars(i128::from(needed));
        let mut chosen = None;
        let mut record = RuleMonth::default();
        let price_level = Decimal::from_i128_with_scale(i128::from(self.level()), 12);
        let section = self.rules.rebalancing_rule.clone();
        let cash = dollars(i128::from(
            self.ledger.state.cash.accounts[self.terms.taxable].cash,
        ));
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
            let (basket, _) = basket.map_err(|fault| {
                let date = self.date(month);
                format!(
                    "the rebalancing rule failed in {}-{:02}: {fault}",
                    date.year(),
                    date.month()
                )
            })?;
            match basket {
                Ok(basket) => chosen = Some(self.chosen(month, level, basket, &mut record)?),
                Err(reason) => record.refusal = Some(reason.to_string()),
            }
        }
        self.rule_month = record;
        Ok(chosen)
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
            && (self.ledger.state.cash.accounts.iter().enumerate()).all(|(a, account)| {
                account.cash == 0 && (a == self.terms.taxable || worthless(account.units))
            })
    }

    /// The cash of the sheltered accounts, in all.
    pub(crate) fn sheltered_cash(&self) -> Decimal {
        (self.ledger.state.cash.accounts.iter().enumerate())
            .filter(|(a, _)| *a != self.terms.taxable)
            .map(|(_, account)| dollars(i128::from(account.cash)))
            .sum()
    }

    /// The charge on one order of `shares` shares of a sleeve's pool at the
    /// month's quotes (the broker's commission and the spread), under the
    /// section at the month's price level, as the rule charges it
    /// (`rule::sale_charge`).
    pub(super) fn charge(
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
        let sales = picks_of(&self.ledger.held.pair, &self.share_ticks, &sold, &charge)?;
        let quotes = self.quotes();
        let mut borne = 0u64;
        for (sleeve, picks) in sales.iter().enumerate() {
            let mut orders = BTreeMap::new();
            for pick in picks {
                let pool = self.ledger.held.pair[sleeve].index.lots[pick.place].pool;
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
            let pool = self.ledger.held.pair[sleeve].purchase_pool();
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
        let mut plan = vec![[0i64; 2]; self.ledger.state.cash.accounts.len()];
        for exchange in &basket.exchanges {
            let row = plan
                .get_mut(exchange.account)
                .filter(|_| exchange.account != self.terms.taxable)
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

    /// Refused when the books would record a loss, for an owner in either
    /// country, on one of `sales` of a security the rule's loss check was not
    /// told could lose (`Basket::could_lose`). Each sleeve's sales are carried
    /// out on a copy of its books.
    fn losses_foreseen(
        &self,
        month: usize,
        level: f64,
        sales: &[Vec<Pick>; 2],
        basket: &Basket,
    ) -> Result<(), String> {
        let (quotes, fx) = (self.quotes(), rate_of(self.usd_per_cad * level));
        for (k, picks) in sales.iter().enumerate().filter(|(_, p)| !p.is_empty()) {
            let book = &self.ledger.held.pair[k];
            let recorded = book
                .losses(picks, quotes[k], fx, self.date(month))
                .filter(|recorded| recorded.len() == picks.len())
                .ok_or("the books would not carry out the rule's sales")?;
            for (pick, lost) in picks.iter().zip(recorded) {
                let name = &self.pool_names[book.index.lots[pick.place].pool];
                let could = basket.could_lose.get(name).copied().unwrap_or_default();
                for (country, money) in ["US", "Canadian"].into_iter().enumerate() {
                    if lost[country] && !could[country] {
                        return Err(format!(
                            "the books would record a loss in {money} dollars on lot {} of {name}, \
                             which could not lose",
                            reference(k, pick.place),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// The rule's basket as the ledger is told it, and the month's `record` of
    /// it but its fee.
    fn chosen(
        &self,
        month: usize,
        level: f64,
        basket: Basket,
        record: &mut RuleMonth,
    ) -> Result<Chosen, String> {
        let order = self.order_of(&basket)?;
        self.losses_foreseen(month, level, &order.sales, &basket)?;
        record.cash_short = u64::try_from(whole_cents(basket.measures.cash_short_usd)?)
            .map_err(|_| "the rule's cash short is negative")?;
        record.barred = basket.barred.len() as u32;
        let trades = order.fee > 0
            || order.buys != [0; 2]
            || order.sales.iter().any(|picks| !picks.is_empty())
            || order.plan.iter().any(|row| *row != [0; 2]);
        let withdrawals = (basket.withdrawals.iter())
            .map(|row| {
                let gross = u64::try_from(whole_cents(row.gross_usd)?)
                    .map_err(|_| "the rule's withdrawal is negative")?;
                Ok((row.account, gross))
            })
            .collect::<Result<_, String>>()?;
        Ok(Chosen {
            basket,
            order: trades.then_some(order),
            withdrawals,
        })
    }

    /// Each account's cents of cash.
    pub(super) fn cash(&self) -> Vec<u64> {
        (self.ledger.state.cash.accounts.iter())
            .map(|a| a.cash)
            .collect()
    }

    /// Record what the ledger did of the basket: its order, from `cash_before`
    /// it to `cash` after it, and what each withdrawal had `withheld`.
    /// Refused unless its cents are the rule's.
    pub(super) fn carried_out(
        &mut self,
        Chosen { basket, .. }: &Chosen,
        executed: Option<&Executed>,
        [cash_before, cash]: [&[u64]; 2],
        withheld: &[u64],
    ) -> Result<(), String> {
        if let Some(executed) = executed {
            self.agree(basket, executed, cash_before, cash)?;
            // The fees the household paid: the charges its trades bore and
            // the fee from the taxable cash.
            let fees = whole_cents(basket.measures.estimated_fees_usd)?;
            self.trading_costs += self.real(fees);
            self.rule_month.fee = fees as u64;
        }
        for (row, &withheld) in basket.withdrawals.iter().zip(withheld) {
            let rule = [row.withheld_usd, row.net_usd];
            let net = whole_cents(row.gross_usd)? - withheld as i64;
            if [withheld as i64, net] != [whole_cents(rule[0])?, whole_cents(rule[1])?] {
                return Err(format!(
                    "the ledger withheld {withheld} and paid {net} cents, the rule {} and {}",
                    rule[0], rule[1]
                ));
            }
            self.pretax_withdrawal_tax += self.real(withheld as i64);
        }
        Ok(())
    }

    /// Refused unless the ledger's cents are the rule's: each sleeve's sale
    /// proceeds and purchase costs at the marks, and each exchanging account's
    /// change of cash, from `cash_before` the order to `cash` after it.
    fn agree(
        &self,
        basket: &Basket,
        executed: &Executed,
        cash_before: &[u64],
        cash: &[u64],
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
            let change = cash[a] as i64 - cash_before[a] as i64;
            if change != whole_cents(exchange.cash_usd)? {
                return Err(format!(
                    "account {a}'s cash changed by {change} cents, the rule's by {}",
                    exchange.cash_usd
                ));
            }
        }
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
/// for each sleeve, the picks in the order of their lots' places. Each pool's
/// sales are one order: each of its picks carries the order's units and the
/// charge on it, `charge` of the sleeve, the pool and the order's shares.
fn picks_of(
    books: &[Holdings; 2],
    share_ticks: &[u64],
    sold: &[(usize, Decimal)],
    charge: &dyn Fn(usize, usize, Decimal) -> Result<u64, String>,
) -> Result<[Vec<Pick>; 2], String> {
    let mut sales: [Vec<Pick>; 2] = [vec![], vec![]];
    let mut orders: BTreeMap<(usize, usize), (Decimal, u64)> = BTreeMap::new();
    let mut pools: [Vec<usize>; 2] = [vec![], vec![]];
    for &(lot, shares) in sold {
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
        sales[sleeve].push(Pick {
            place,
            units,
            charge: 0,
            order: 0,
        });
    }
    for (sleeve, picks) in sales.iter_mut().enumerate() {
        for (pick, pool) in picks.iter_mut().zip(&pools[sleeve]) {
            let (shares, units) = orders[&(sleeve, *pool)];
            pick.charge = charge(sleeve, *pool, shares)?;
            pick.order = units;
        }
        picks.sort_by_key(|pick| pick.place);
    }
    Ok(sales)
}
