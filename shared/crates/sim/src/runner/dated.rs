//! Dated decisions on the household's exact cash and security books.
//!
//! The policy receives opening holdings and past receipts. Only execution
//! sees the quotes. This is the common-unit case of Step (USD accounts,
//! parity between the two tax records). The strategy does not set prices.
//! No distribution, income, or annual assessment is inferred from a basket.

use super::{
    IdentityRewriter, MCRunner, NoStrategy, PathCtx, PortfolioState, SamplerChain, next_event_id,
};
pub use crate::account_routing::FundingMethod;
use crate::{
    Refused,
    action::{Action, WithdrawalDecision, materialize},
    unpaid_spending::UnpaidSpending,
};
use domain::{
    currency::{Currency, CurrencyFacet, USD},
    id::{AccountId, LotId, MemberId},
    quantity::Quantity,
    symbol::Symbol,
    tax_attribution::TaxAttribution,
    time::{Date, Timestamp},
};
use events::{EventEnvelope, EventLog, Projection};
use portfolio::{
    AccountEvent, Books, Holdings, HoldingsProjection, TradeEvent, build_account_event,
    build_trade_event, units,
};
use rust_decimal::Decimal;
use std::collections::{BTreeMap, BTreeSet};

/// Quantities are in hundred-millionths of a share, money in cents.
#[derive(Clone, Debug)]
pub enum Order {
    Sell {
        account: AccountId,
        lot: LotId,
        units: u64,
    },
    Transfer {
        from: AccountId,
        to: AccountId,
        cents: u64,
    },
    Buy {
        account: AccountId,
        symbol: Symbol,
        units: u64,
    },
}

/// One basket in execution order, followed by spending. The same ordered
/// list pays the fee in order. Spending uses the chosen method on what
/// remains. Both skip restricted accounts.
pub struct Decision {
    pub date: Date,
    pub orders: Vec<Order>,
    pub fee: u64,
    pub funding: Vec<AccountId>,
    pub flexible: u64,
    pub spending: FundingMethod,
}

#[derive(Default)]
pub struct Terms {
    pub essentials: BTreeMap<Date, u64>,
    pub forbidden: BTreeSet<Symbol>,
    /// Account and zero-based acquisition slot. A sold-out slot is never reused.
    pub allowed_sales: BTreeSet<(AccountId, usize)>,
    pub allowed_buys: BTreeSet<(AccountId, Symbol)>,
    pub allowed_transfers: BTreeSet<(AccountId, AccountId)>,
    pub matching: tax::wash_sale::Told,
    /// Cents per share, keyed by the date of execution or valuation.
    pub quotes: BTreeMap<(Date, Symbol), u64>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Report {
    pub month: Date,
    pub refusal: Option<String>,
    pub fee_paid: u64,
    pub essential_paid: u64,
    pub flexible_paid: u64,
    pub unpaid: u64,
    pub closing: Holdings,
}

pub struct ResultPath {
    pub log: EventLog,
    pub months: Vec<Report>,
    pub books: Books,
}

fn refused(reason: impl ToString) -> Refused {
    Refused(reason.to_string())
}

fn next(month: Date) -> Result<Date, Refused> {
    let (year, m) = if month.month() == 12 {
        (month.year() + 1, 1)
    } else {
        (month.year(), month.month() + 1)
    };
    Date::from_ymd(year, m, 1).map_err(refused)
}

fn money(amount: u64) -> Currency<USD> {
    Currency::new(units::from_cents(amount))
}

fn project(log: &EventLog) -> Result<Books, Refused> {
    events::project(log, &HoldingsProjection, None).map_err(refused)
}

impl<C: SamplerChain> MCRunner<C, NoStrategy> {
    /// Execute an ordered policy with the normal runner's opening, draws,
    /// household projection and death processing. Each turn starts on the
    /// first day of a consecutive month. Quotes are required for trades,
    /// inheritance on the day of death, and all holdings at month end.
    pub fn run_dated_path(
        mut self,
        prior: &EventLog,
        seed: u64,
        terms: &Terms,
        mut choose: impl FnMut(Date, &Holdings, &[Report]) -> Decision,
    ) -> Result<ResultPath, Refused> {
        if self.currency_policy.is_some()
            || self.cash_buffer.is_some()
            || self.security_risk.is_some()
            || self.emit_foreign_dividends
            || self.withholding_rates.is_some()
        {
            return Err(refused(
                "Dated execution requires explicit cash and quotes without sleeve overlays",
            ));
        }
        if prior.iter().any(|e| {
            e.variant.starts_with("CashflowEvent::")
                || self
                    .turns
                    .first()
                    .is_some_and(|first| e.occurred_at > *first)
        }) {
            return Err(refused(
                "Expected opening facts without income streams or future events",
            ));
        }
        let accounts =
            events::project(prior, &portfolio::AccountProjection, None).map_err(refused)?;
        if accounts
            .values()
            .any(|a| a.currency != CurrencyFacet::Usd || a.closed_at.is_some())
        {
            return Err(refused("Dated execution requires open USD accounts"));
        }
        let mut books = project(prior)?;
        self.initial_portfolio_state =
            PortfolioState::from_holdings_with_accounts(&books.holdings(), &accounts);
        self.coalesce_lots = false;
        self.proved_books = crate::portfolio_state::proved::BooksChoice::Keep { realize: true };
        let mut path = self.init_path_ctx(prior, seed);
        let mut months: Vec<Report> = Vec::new();
        let mut expected = None;
        for &at in &self.turns {
            let month = at.date();
            if month.day() != 1 || expected.is_some_and(|date| month != date) {
                return Err(refused("Expected consecutive first-of-month turns"));
            }
            let until = next(month)?;
            expected = Some(until);
            let initial;
            let opening = match months.last() {
                Some(report) => &report.closing,
                None => {
                    initial = books.holdings();
                    &initial
                }
            };
            let decision = choose(month, opening, &months);
            let essential = *terms
                .essentials
                .get(&month)
                .ok_or_else(|| refused("Missing monthly essentials"))?;
            let mut turn = Turn {
                terms,
                opening,
                month,
                until,
                decision,
                essential,
                books,
                report: None,
                inheritance: None,
            };
            let stop = self.step_turn(&mut path, &mut IdentityRewriter, at, Some(&mut turn))?;
            books = turn.books;
            months.push(turn.report.expect("a completed dated turn has a receipt"));
            if stop.is_break() {
                break;
            }
        }
        Ok(ResultPath {
            log: path.log,
            months,
            books,
        })
    }
}

/// A basket is staged in a fresh projection. Its events reach the path
/// only when every leg and the fee have cleared. The old books need no
/// inverse trades, even if a sale changed a pool or a match.
struct Batch {
    books: Books,
    events: Vec<EventEnvelope>,
    counter: u64,
    seed: u64,
    at: Timestamp,
    actor: events::Actor,
}

impl Batch {
    fn push(&mut self, env: EventEnvelope) -> Result<(), Refused> {
        HoldingsProjection
            .apply(&mut self.books, &env)
            .map_err(refused)?;
        self.events.push(env);
        Ok(())
    }
    fn trade(&mut self, trade: TradeEvent) -> Result<(), Refused> {
        let id = next_event_id(self.seed, &mut self.counter);
        self.push(build_trade_event(&trade, id, self.at, self.actor.clone()))
    }
    fn account(&mut self, event: AccountEvent) -> Result<(), Refused> {
        let id = next_event_id(self.seed, &mut self.counter);
        self.push(build_account_event(&event, id, self.at, self.actor.clone()))
    }
    fn settle(&mut self, told: &tax::wash_sale::Told) -> Result<(), Refused> {
        let events = tax::wash_sale::settle(&self.books, told, self.at.date(), |sale| {
            self.books
                .sales()
                .find(|(id, _)| *id == sale)
                .map(|(_, s)| s.us_proceeds)
        });
        for event in events {
            self.trade(event)?;
        }
        Ok(())
    }
    fn execute(&mut self, decision: &Decision, terms: &Terms) -> Result<(), Refused> {
        let mut phase = 0;
        for order in &decision.orders {
            let step = match order {
                Order::Sell { .. } => 0,
                Order::Transfer { .. } => 1,
                Order::Buy { .. } => 2,
            };
            if step < phase {
                return Err(refused("Sales must precede transfers and purchases"));
            }
            if phase < 2
                && step == 2
                && self.pay(&decision.funding, decision.fee, FundingMethod::Ordered)? != 0
            {
                return Err(refused("Unfunded basket fee"));
            }
            phase = step;
            // Books.trade settles before each trade. A later sale can
            // dispose of the replacement for an earlier sale today.
            if !matches!(order, Order::Transfer { .. }) {
                self.settle(&terms.matching)?;
            }
            match order {
                Order::Sell {
                    account,
                    lot,
                    units,
                } => {
                    let (slot, symbol) = self
                        .books
                        .lot_slot(account, *lot)
                        .ok_or_else(|| refused("Unknown sale lot"))?;
                    if !terms.allowed_sales.contains(&(*account, slot)) {
                        return Err(refused("Sale not permitted"));
                    }
                    let price = terms.price(decision.date, symbol)?;
                    self.trade(TradeEvent::Sell {
                        account: *account,
                        lot_id: *lot,
                        quantity: Quantity::new(units::from_share_units(*units)),
                        unit_proceeds: money(price),
                    })?;
                }
                Order::Transfer { from, to, cents } => {
                    let owners = |id| {
                        self.books
                            .account(id)
                            .filter(|(kind, _)| kind.is_unrestricted_funding())
                            .map(|(_, owners)| owners)
                    };
                    if !terms.allowed_transfers.contains(&(*from, *to))
                        || from == to
                        || owners(from).is_none()
                        || owners(from) != owners(to)
                    {
                        return Err(refused("Transfer not permitted"));
                    }
                    self.account(AccountEvent::Transferred {
                        from: *from,
                        to: *to,
                        amount: money(*cents),
                    })?;
                }
                Order::Buy {
                    account,
                    symbol,
                    units,
                } => {
                    if terms.forbidden.contains(symbol)
                        || !terms.allowed_buys.contains(&(*account, symbol.clone()))
                    {
                        return Err(refused("Purchase not permitted"));
                    }
                    let price = terms.price(decision.date, symbol)?;
                    let amount = units::from_share_units(*units);
                    let cost = amount
                        .checked_mul(units::from_cents(price))
                        .and_then(units::to_cents)
                        .ok_or_else(|| refused("Purchase must cost a whole number of cents"))?;
                    let lot_id = LotId::from_path_local(self.seed, self.counter);
                    self.trade(TradeEvent::Buy {
                        account: *account,
                        lot_id,
                        symbol: symbol.clone(),
                        quantity: Quantity::new(amount),
                        unit_cost: money(price),
                        ca_cost: Currency::new(units::from_cents(cost)),
                    })?;
                }
            }
        }
        if phase < 2 && self.pay(&decision.funding, decision.fee, FundingMethod::Ordered)? != 0 {
            return Err(refused("Unfunded basket fee"));
        }
        Ok(())
    }
    fn pay(
        &mut self,
        order: &[AccountId],
        due: u64,
        method: FundingMethod,
    ) -> Result<u64, Refused> {
        if due == 0 {
            return Ok(0);
        }
        let balances = order
            .iter()
            .map(|id| {
                self.books
                    .cash_cents(id)
                    .map(|amount| (*id, amount))
                    .ok_or_else(|| refused("Unknown funding account"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let (draws, unpaid) = crate::account_routing::fund(method, balances, due);
        for (id, amount) in draws {
            self.account(AccountEvent::Withdrew {
                id,
                amount: money(amount),
                target: None,
            })?;
        }
        Ok(unpaid)
    }
    fn commit<CS, SS>(self, p: &mut PathCtx<'_, CS, SS>) -> Books {
        p.event_id_counter = self.counter;
        for env in self.events {
            p.log.append(env).expect("in-memory append");
        }
        self.books
    }
}

impl Terms {
    fn price(&self, date: Date, symbol: &Symbol) -> Result<u64, Refused> {
        self.quotes
            .get(&(date, symbol.clone()))
            .copied()
            .filter(|v| *v > 0)
            .ok_or_else(|| refused(format!("Missing positive quote for {symbol:?} on {date:?}")))
    }
}

pub(super) struct Turn<'a> {
    terms: &'a Terms,
    opening: &'a Holdings,
    month: Date,
    until: Date,
    decision: Decision,
    essential: u64,
    books: Books,
    report: Option<Report>,
    inheritance: Option<(MemberId, MemberId, Vec<AccountId>)>,
}

impl Turn<'_> {
    fn batch<CS, SS>(&mut self, p: &PathCtx<'_, CS, SS>, day: Date) -> Batch {
        Batch {
            books: std::mem::take(&mut self.books),
            events: vec![],
            counter: p.event_id_counter,
            seed: p.seed,
            at: Timestamp::from_date(day),
            actor: p.strategy_actor.clone(),
        }
    }

    pub(super) fn execute<CS, SS>(&mut self, p: &mut PathCtx<'_, CS, SS>) -> Result<(), Refused> {
        let mut seen = BTreeSet::new();
        for id in &self.decision.funding {
            if !seen.insert(*id) || self.books.account(id).is_none() {
                return Err(refused("Funding needs distinct known accounts"));
            }
        }
        self.decision.funding.retain(|id| {
            self.books
                .account(id)
                .is_some_and(|(kind, _)| kind.is_unrestricted_funding())
        });
        let date = self.decision.date;
        let mut batch = self.batch(p, self.month);
        let rejection = if date < self.month || date >= self.until {
            Some("Basket outside its month".to_string())
        } else {
            batch.at = Timestamp::from_date(date);
            batch.execute(&self.decision, self.terms).err().map(|e| e.0)
        };
        if rejection.is_some() {
            // The committed log is the only rollback point. A rejected
            // attempt cannot consume an ID, move cash or close a loss.
            batch.books = project(&p.log)?;
            batch.events.clear();
            batch.counter = p.event_id_counter;
            batch.at = Timestamp::from_date(self.month);
        }
        let due = self
            .essential
            .checked_add(self.decision.flexible)
            .ok_or_else(|| refused("Spending total overflow"))?;
        let unpaid = batch.pay(&self.decision.funding, due, self.decision.spending)?;
        let paid = due - unpaid;
        let essential_paid = self.essential.min(paid);
        let at = batch.at;
        self.books = batch.commit(p);
        // Samplers observe the post-spending portfolio. Carry forward
        // earlier marks for existing lots until the new quotes arrive.
        let mut current = self.books.holdings();
        for (id, account) in &mut current.per_account {
            // Slots persist after sale. Only newly appended lots lack an
            // opening quote. Match before compacting the sampler's view.
            for (lot, old) in account
                .lots
                .iter_mut()
                .zip(&self.opening.per_account[id].lots)
            {
                debug_assert_eq!(lot.id, old.id);
                lot.market_unit_price = old.market_unit_price;
            }
            account.lots.retain(|l| l.quantity.amount() > Decimal::ZERO);
        }
        p.states.portfolio =
            PortfolioState::from_holdings_with_accounts(&current, &p.states.accounts);
        let action = Action::Withdrawal(WithdrawalDecision::new(
            money(self.essential),
            money(self.decision.flexible),
            Currency::zero(),
            BTreeMap::new(),
        ));
        p.log
            .append(materialize(
                &action,
                at,
                p.strategy_actor.clone(),
                p.seed,
                &mut p.event_id_counter,
            ))
            .expect("in-memory append");
        if unpaid != 0 {
            let id = next_event_id(p.seed, &mut p.event_id_counter);
            p.log
                .append(
                    UnpaidSpending {
                        amount: money(unpaid),
                    }
                    .encode(id, at, p.runner_actor.clone()),
                )
                .expect("in-memory append");
        }
        self.report = Some(Report {
            month: self.month,
            fee_paid: if rejection.is_none() {
                self.decision.fee
            } else {
                0
            },
            refusal: rejection,
            essential_paid,
            flexible_paid: paid - essential_paid,
            unpaid,
            closing: Holdings::default(),
        });
        Ok(())
    }

    fn last_day(&self) -> Date {
        (28..=31)
            .rev()
            .find_map(|day| Date::from_ymd(self.month.year(), self.month.month(), day).ok())
            .expect("valid month")
    }

    fn valued(&self, date: Date) -> Result<Holdings, Refused> {
        let mut holdings = self.books.holdings();
        for account in holdings.per_account.values_mut() {
            for lot in account
                .lots
                .iter_mut()
                .filter(|l| l.quantity.amount() > Decimal::ZERO)
            {
                lot.market_unit_price = money(self.terms.price(date, &lot.symbol)?);
            }
        }
        Ok(holdings)
    }

    /// The sampler gives the event date. A missing valuation is a bad
    /// scenario, never a zero price or an instruction to use the buy price.
    pub(super) fn mark<CS, SS>(
        &mut self,
        p: &mut PathCtx<'_, CS, SS>,
        start: usize,
        dead: &[MemberId],
    ) -> Result<Timestamp, Refused> {
        let mut when = Timestamp::from_date(self.last_day());
        for event in p.log.iter().skip(start) {
            if event.variant == plan::codec::household::MEMBER_DECEASED_VARIANT {
                when = event.occurred_at;
                if when.date() < self.month || when.date() >= self.until {
                    return Err(refused("Death outside its month"));
                }
            } else if event.variant.starts_with("AccountEvent::")
                || event.variant.starts_with("TradeEvent::")
                || event.variant.starts_with("CashflowEvent::")
            {
                return Err(refused(
                    "Dated execution cannot mix sampled cash or custody changes",
                ));
            }
        }
        match dead {
            [] => {}
            &[died] => {
                let death = super::Death::at(died, &p.household);
                let survivor = death
                    .spouse
                    .ok_or_else(|| refused("Dated succession requires a surviving spouse"))?
                    .0;
                let mut ids = Vec::new();
                for (&id, account) in &p.states.accounts {
                    let owners = &account.tax_attribution;
                    if !owners.owners().contains(&died) {
                        continue;
                    }
                    if owners.pass_at_death(died, &death.successors)
                        != Some(TaxAttribution::SoleOwner(survivor))
                        || death.passing(&tax::treatment::CANADA, owners)
                            != tax::treatment::Passing::CarryOver
                    {
                        return Err(refused(
                            "Dated succession requires a Canadian spouse rollover",
                        ));
                    }
                    ids.push(id);
                }
                self.inheritance = Some((died, survivor, ids));
            }
            _ => return Err(refused("Multiple deaths need separate valuation dates")),
        }
        let mut holdings = self.valued(when.date())?;
        for account in holdings.per_account.values_mut() {
            account.lots.retain(|l| l.quantity.amount() > Decimal::ZERO);
        }
        let mut live = PortfolioState::from_holdings_with_accounts(&holdings, &p.states.accounts);
        live.set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
            Decimal::ONE,
            when,
        )));
        live.open_proved_books(true);
        p.states.portfolio = live;
        Ok(when)
    }

    pub(super) fn close<CS, SS>(
        &mut self,
        p: &mut PathCtx<'_, CS, SS>,
        at: Timestamp,
        start: usize,
    ) -> Result<(), Refused> {
        for env in p.log.iter().skip(start) {
            HoldingsProjection
                .apply(&mut self.books, env)
                .map_err(refused)?;
        }
        let mut batch = self.batch(p, at.date());
        if let Some((died, survivor, accounts)) = self.inheritance.take() {
            let holdings = batch.books.holdings();
            for id in accounts {
                for lot in &holdings.per_account[&id].lots {
                    if lot.quantity.amount() == Decimal::ZERO {
                        continue;
                    }
                    let us_basis_cents = p
                        .states
                        .portfolio
                        .lot_us_basis(lot.id)
                        .ok_or_else(|| refused("Inherited lot missing on runtime books"))?;
                    batch.trade(TradeEvent::InheritedLot {
                        account: id,
                        lot_id: lot.id,
                        died,
                        survivor,
                        us_basis_cents,
                    })?;
                }
            }
        }
        batch.at = Timestamp::from_date(self.until);
        batch.settle(&self.terms.matching)?;
        self.books = batch.commit(p);
        let closing = self.valued(self.last_day())?;
        p.states.portfolio =
            PortfolioState::from_holdings_with_accounts(&closing, &p.states.accounts);
        self.report.as_mut().expect("executed turn").closing = closing;
        Ok(())
    }
}
