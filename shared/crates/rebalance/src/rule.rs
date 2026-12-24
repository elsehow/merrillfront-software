//! One basket by rule, with no search.
//!
//! What is sold, bought, exchanged and withdrawn is decided by the proved
//! `books::answer::answer`: one request has one right basket, stated in words and
//! as conditions in `shared/spec/Merrillfront/Simulator/Funding/HouseholdRule.lean`
//! and `HouseholdAnswer.lean`. This module turns the request into its cents, share
//! units and offered lots, asks, and turns the answer back into orders, cent rows
//! and measures. Not proved, and decided here:
//!
//! - what the household holds of each company, read through the same fund
//!   look-through as the company review (`look`);
//! - which lots wait for the long-term rate (`waiting`): a gain lot of a directly
//!   held stock that is not yet long-term, and every gain lot of a stock whose last
//!   one turns long-term by December 31. Funds do not wait;
//! - which securities may be exited, parts of a share included: those whose every lot
//!   is offered, is worth something and does not wait;
//! - what the wash-sale gate reads (`Screen`): the funds this run can buy, those a
//!   recent loss bars today, which are named and not bought, and what each lot's
//!   smallest sale must bring. A run that can buy nothing has no purchase to protect.
use crate::cash_rows::{
    self, Opening, SHARE_UNIT, SaleBook, Securities, Sold, dollars, limit_cents, money, sale_rows,
};
use crate::gate::{self, Beside, Index, Losses, Purchases};
use crate::policy::{RebalancingRule, TAXABLE, millionths};
use crate::proposal::{Fund, Request};
use crate::verify;
use books::answer::{self, Answered, Watched};
use books::basket::{Bought, HeldLot, SCREENING_DAYS};
use books::broker_cash as cash;
use books::choice::{self, Offer, Raised};
use books::companies::{Companies, Terms};
use books::decide::{self, Decision, Shelter};
use chrono::{Datelike, Days, NaiveDate};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use portfolio::units::{cents, exact_units, from_cents};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tax::us::cap_gains::long_term_anniversary;
use tax_optimize::asset_location::AllocationWeight;
use tax_optimize::composition::{MarkedHolding, ProjectionRequest, project};

mod walk;

pub(crate) const RANGE: &str = "a purchase exceeds the cent book";
const MILLIONTHS: &str = "a band bound is not a whole number of millionths";

/// Company weights of one dollar, by company index.
type Weights = Vec<(usize, Decimal)>;

/// A lot the rule may sell.
pub(crate) struct Lot<'a> {
    /// Its place among the request's lots.
    pub(crate) lot: usize,
    pub(crate) stated: &'a verify::Lot,
    /// Whether it is of a bond fund rather than of stock.
    pub(crate) bond: bool,
    /// The US cents its smallest sale, one share or all it holds when that is
    /// less, must bring after its charges for the books to record no loss in
    /// Canadian dollars, whatever is sold of it (`choice::needs`): 0 when it has
    /// no Canadian result, `u64::MAX` when no cents are enough.
    pub(crate) canadian_needs: u64,
}

impl std::ops::Deref for Lot<'_> {
    type Target = verify::Lot;

    fn deref(&self) -> &verify::Lot {
        self.stated
    }
}

/// A fund a sheltered account holds, and its value at the marks.
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Position {
    pub symbol: String,
    /// The account's holding of the fund at the marks.
    pub value_usd: Decimal,
}

/// The day a sheltered account last bought each of its funds, or null when it
/// has bought none. Both are required, so an omission is stated, not silent.
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LastBought {
    #[serde(deserialize_with = "Option::deserialize")]
    pub stock: Option<NaiveDate>,
    #[serde(deserialize_with = "Option::deserialize")]
    pub bond: Option<NaiveDate>,
}

/// A sheltered account of the household: one stock fund, one bond fund and
/// cash. Its funds are among the projection's holdings.
#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShelteredAccount {
    /// The caller's reference, returned unchanged.
    pub account: usize,
    /// The name the section's orders use.
    pub name: String,
    pub stock: Position,
    pub bond: Position,
    /// The account's USD cash.
    pub cash_usd: Decimal,
    pub last_bought: LastBought,
    /// The share of a withdrawal to the taxable account that is withheld:
    /// from 0, for an account whose withdrawals are not taxed, to 0.99, in
    /// whole trillionths (the proved postings' rate unit).
    pub withholding_rate: Decimal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Reason {
    Band,
    CompanyLimit,
    Excess,
    /// Sold only to raise the cash to keep.
    Cash,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct Sale {
    pub lot: usize,
    pub symbol: String,
    pub shares: Decimal,
    pub value_usd: Decimal,
    pub gain_usd: Decimal,
    pub reason: Reason,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Purchase {
    pub symbol: String,
    pub shares: Decimal,
    pub mark: Decimal,
    pub limit: Decimal,
    /// The booked amounts, in whole cents: the shares at the mark and at the
    /// limit price, this order's commission and its spread allowance.
    pub mark_value_usd: Decimal,
    pub limit_value_usd: Decimal,
    pub commission_usd: Decimal,
    pub spread_usd: Decimal,
}

/// What the rule trades in one sheltered account, in signed dollars: the
/// stock fund bought (negative: sold), the bond fund bought (negative: sold),
/// and the change in its cash those trades make. The sheltered step invests
/// all of the account's cash; a turn in the cash order sells into it, and its
/// withdrawal is listed apart.
#[derive(Debug, PartialEq, Serialize)]
pub struct Exchange {
    pub account: usize,
    pub name: String,
    pub stock_usd: Decimal,
    pub bond_usd: Decimal,
    pub cash_usd: Decimal,
}

/// A withdrawal from a sheltered account to the taxable account, in a turn of
/// the cash order: the gross taken from the account's cash, what is withheld
/// from it, and the net the taxable account receives.
#[derive(Debug, PartialEq, Serialize)]
pub struct Withdrawal {
    pub account: usize,
    pub name: String,
    pub gross_usd: Decimal,
    pub withheld_usd: Decimal,
    pub net_usd: Decimal,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Excess {
    pub company: String,
    pub usd: Decimal,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Measures {
    pub household_usd: Decimal,
    pub stock_before_usd: Decimal,
    /// At the marks, after the whole-share purchases.
    pub stock_after_usd: Decimal,
    pub drift_before_usd: Decimal,
    /// As if every sale dollar were reinvested; whole shares leave a little cash.
    pub drift_after_usd: Decimal,
    pub largest_excess_before: Option<Excess>,
    pub largest_excess_after: Option<Excess>,
    /// Dollars the band asked to move: with the household and its stock
    /// rounded to whole cents, the stock with what the sheltered accounts'
    /// cash bought, the least whole cents that bring stock to the destination.
    pub band_usd: Decimal,
    /// How far stock ends outside the band that applies after trading, in
    /// dollars: the destinations when stock opened outside the triggers, the
    /// triggers otherwise. Zero when it ends inside. Stock as the band read it
    /// and after trading (at the marks, after the whole-share purchases) and
    /// the household are rounded to whole cents, and the distance is the least
    /// amount in cents to add or remove to be inside.
    pub band_shortfall_usd: Decimal,
    /// Stock dollars the sheltered step moved: into stock when positive, out of
    /// it when negative, the purchases with the accounts' cash included. The
    /// taxable steps act on the rest of the band's shift, which the band read
    /// after those purchases.
    pub sheltered_usd: Decimal,
    /// Spare cash, beyond the cash to keep, that the rule set out to spend on
    /// the benchmark fund and on the bond fund. Zero unless `invest_cash`.
    pub cash_to_stock_usd: Decimal,
    pub cash_to_bond_usd: Decimal,
    /// When the account opens with less than the cash to keep: how far its
    /// cash rises from the opening to the close at the purchases' limit
    /// prices, after every fee and with the net of every withdrawal, and how
    /// far that close is still below the cash to keep: what no account in the
    /// cash order could give. The opening is in whole cents as the books hold
    /// it and the cash to keep is rounded up to the cent. Zero otherwise.
    pub cash_raised_usd: Decimal,
    pub cash_short_usd: Decimal,
    pub sold_usd: Decimal,
    pub estimated_fees_usd: Decimal,
    pub gains_usd: Decimal,
    pub losses_usd: Decimal,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct Basket {
    pub schema_version: u32,
    /// The digest of the rebalancing rule section the basket was chosen under.
    pub rebalancing_rule_sha256: String,
    pub sells: Vec<Sale>,
    pub buys: Vec<Purchase>,
    /// The trades in the sheltered accounts, one row for each account the
    /// sheltered step or the cash order changes. The household carries them
    /// out; the broker cannot.
    pub exchanges: Vec<Exchange>,
    /// The withdrawals to the taxable account, in the cash order's order.
    pub withdrawals: Vec<Withdrawal>,
    pub measures: Measures,
    /// Symbols that a choice, this or a refused first one, left out for less than
    /// an order. The band may have sold of them again.
    pub below_minimum: Vec<String>,
    /// Companies still outside the limit because no offered lot moves them.
    pub outside_company_limit: Vec<String>,
    /// Stocks whose gain lots all wait for the long-term rate.
    pub held_back: Vec<HeldBack>,
    /// Funds this run would buy that a recent loss bars today, each named
    /// once: none of them is bought.
    pub barred: Vec<Barred>,
    /// What ran out, in this basket or in the first choice the gate refused.
    pub exhausted: Exhausted,
}

/// For each sleeve, whether a walk over its offered lots, closest to their cost
/// first, reached the end of them while it still wanted to sell. A lot it may not
/// sell is passed over, not an end.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Exhausted {
    pub stock: bool,
    pub bonds: bool,
}

#[derive(Debug, PartialEq, Serialize)]
pub struct HeldBack {
    pub symbol: String,
    pub long_term_on: NaiveDate,
}

/// A fund the wash-sale gate bars from purchase today, and the first day it
/// may be bought.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Barred {
    pub symbol: String,
    pub buyable_on: NaiveDate,
}

/// The cent rows of a basket, as the rule counted them and the books post them, and
/// what the review's loss check reads beside them.
pub(crate) struct Rows {
    /// Of the basket's sales, in its order.
    pub(crate) sales: SaleBook,
    /// Of its purchases, in its order.
    pub(crate) buys: Vec<cash::Bought>,
    pub(crate) beside: Beside,
}

struct Look {
    names: Vec<String>,
    by_symbol: BTreeMap<Symbol, Weights>,
    /// The benchmark's weights per dollar of stock.
    target: Weights,
}

fn require(ok: bool, reason: &str) -> Result<(), String> {
    if ok { Ok(()) } else { Err(reason.into()) }
}

/// Company weights of one dollar of each symbol, and the target's, from the
/// look-through itself, so the rule and the company review cannot disagree.
///
/// The target's weights are per dollar of stock: its company dollars over the
/// allocation's stock share. A mandate of no stock has no dollar of target
/// stock to read them from, so they are read from the same mandate all in
/// stock, the target fund being the same.
fn look(projection: &ProjectionRequest, symbols: &BTreeSet<Symbol>) -> Result<Look, String> {
    let mut unit = projection.clone();
    let mut equity = projection.allocation.equity.value();
    if equity == Decimal::ZERO {
        equity = Decimal::ONE;
        unit.allocation.equity = AllocationWeight::new(equity).map_err(|e| e.to_string())?;
        unit.allocation.bond = AllocationWeight::zero();
        unit.allocation.cash = AllocationWeight::zero();
    }
    let mut index: BTreeMap<String, usize> = BTreeMap::new();
    let mut found = Look {
        names: vec![],
        by_symbol: BTreeMap::new(),
        target: vec![],
    };
    for symbol in symbols {
        unit.holdings = vec![MarkedHolding {
            symbol: symbol.clone(),
            asset_class: AssetClass::Equity,
            value_usd: Currency::new(Decimal::ONE),
        }];
        let one = project(&unit).map_err(|e| e.to_string())?;
        let mut weights = vec![];
        let first = found.by_symbol.is_empty();
        for (company, row) in one.companies {
            let next = index.len();
            let at = *index.entry(company).or_insert(next);
            if row.actual_usd.amount() != Decimal::ZERO {
                weights.push((at, row.actual_usd.amount()));
            }
            if first && row.target_usd.amount() != Decimal::ZERO {
                found.target.push((at, row.target_usd.amount() / equity));
            }
        }
        found.by_symbol.insert(symbol.clone(), weights);
    }
    found.names = vec![String::new(); index.len()];
    for (company, at) in index {
        found.names[at] = company;
    }
    Ok(found)
}

/// The gain lots of directly held stocks that wait for the long-term rate, by
/// the caller's reference, and the stocks held back whole. A lot that a barred
/// loss holds back from the first asking does not decide for the others.
fn waiting(
    request: &Request,
    offered: &[Lot],
    screen: &Screen,
) -> Result<(BTreeSet<usize>, Vec<HeldBack>), String> {
    let as_of = request.as_of;
    let year_end = NaiveDate::from_ymd_opt(as_of.year(), 12, 31).ok_or("as_of is out of range")?;
    let direct = &request.composition.projection.book.direct;
    let gains = |lot: &&Lot| {
        !lot.bond
            && direct.contains_key(&Symbol::new(lot.symbol.as_str()))
            && lot.quantity * lot.price_usd >= lot.basis_usd
    };
    let lots: Vec<&Lot> = offered.iter().filter(gains).collect();
    if lots.is_empty() {
        return Ok(Default::default());
    }
    let held = screen.held_back(request, lots.iter().copied())?;
    let mut wait = BTreeSet::new();
    let mut stocks: BTreeMap<&str, (Vec<usize>, Option<NaiveDate>)> = BTreeMap::new();
    for lot in lots.into_iter().filter(|lot| !held.contains(&lot.lot)) {
        let (gains, latest) = stocks.entry(lot.symbol.as_str()).or_default();
        gains.push(lot.lot);
        let anniversary = long_term_anniversary(lot.holding_started);
        if as_of <= anniversary {
            wait.insert(lot.lot);
            let first = anniversary
                .checked_add_days(Days::new(1))
                .ok_or("a first long-term day is out of range")?;
            *latest = Some(latest.map_or(first, |day| day.max(first)));
        }
    }
    let mut held_back = vec![];
    for (symbol, (gains, latest)) in stocks {
        if let Some(long_term_on) = latest.filter(|day| *day <= year_end) {
            wait.extend(gains);
            held_back.push(HeldBack {
                symbol: symbol.into(),
                long_term_on,
            });
        }
    }
    Ok((wait, held_back))
}

fn drift(gap: &[Decimal]) -> Decimal {
    gap.iter().filter(|g| **g > Decimal::ZERO).sum()
}

fn largest(gap: &[Decimal], names: &[String]) -> Option<Excess> {
    let (at, usd) = gap
        .iter()
        .enumerate()
        .filter(|(_, g)| **g > Decimal::ZERO)
        .max_by(|a, b| a.1.cmp(b.1).then(b.0.cmp(&a.0)))?;
    Some(Excess {
        company: names[at].clone(),
        usd: *usd,
    })
}

/// What the household has of each company, by index, and its stock, in dollars.
struct Standing<'a> {
    look: &'a Look,
    has: Vec<Decimal>,
    stock: Decimal,
}

impl Standing<'_> {
    /// Add `value` of `symbol` to the household's stock; a value below zero
    /// leaves it.
    fn add(&mut self, symbol: &Symbol, value: Decimal) {
        for (company, weight) in &self.look.by_symbol[symbol] {
            self.has[*company] += value * weight;
        }
        self.stock += value;
    }

    /// How far each company is above its part of the stock.
    fn gap(&self) -> Vec<Decimal> {
        let mut gap = self.has.clone();
        for (company, weight) in &self.look.target {
            gap[*company] -= self.stock * weight;
        }
        gap
    }

    /// The household's stock and companies in the integers of the proved rule,
    /// with its stock by its `policy`, what each of `securities` holds, and what
    /// each sheltered account's stock fund does.
    fn read(
        &self,
        request: &Request,
        policy: Decimal,
        securities: &Securities,
    ) -> Result<(Companies, Vec<Vec<u64>>), String> {
        // A security that is not stock is of no company.
        let parts = |weights: Option<&Weights>| -> Result<Vec<u64>, String> {
            let mut found = vec![0; self.has.len()];
            for (company, weight) in weights.into_iter().flatten() {
                found[*company] = walk::parts(*weight)?;
            }
            Ok(found)
        };
        let of = |symbol: &str| self.look.by_symbol.get(&Symbol::new(symbol));
        let funds = (request.sheltered.iter())
            .map(|account| parts(of(&account.stock.symbol)))
            .collect::<Result<_, _>>()?;
        let mut companies = Companies {
            of: vec![vec![]; securities.len()],
            direct: vec![None; securities.len()],
            benchmark: parts(Some(&self.look.target))?,
            has: (self.has.iter())
                .map(|has| walk::cent_parts(*has))
                .collect::<Result<_, _>>()?,
            stock: cents(self.stock)?,
            policy: cents(policy)?,
        };
        let direct = &request.composition.projection.book.direct;
        for (symbol, security) in securities {
            companies.of[*security] = parts(of(symbol))?;
            if direct.contains_key(&Symbol::new(*symbol)) {
                let own = of(symbol).and_then(|weights| weights.first());
                companies.direct[*security] = own.map(|(company, _)| *company);
            }
        }
        Ok((companies, funds))
    }
}

/// A row for each of `lots` of which some of `units` are sold.
fn sales<'a>(
    lots: &'a [&Lot],
    units: &'a [u64],
    reason: impl Fn(usize) -> Reason + 'a,
) -> impl Iterator<Item = Sale> + 'a {
    let sold = lots.iter().zip(units).enumerate();
    sold.filter(|(_, (_, units))| **units > 0)
        .map(move |(at, (lot, units))| {
            let shares = walk::shares_of(*units);
            let value = shares * lot.price_usd;
            Sale {
                lot: lot.lot,
                symbol: lot.symbol.clone(),
                shares,
                value_usd: value,
                gain_usd: value - lot.basis_usd * shares / lot.quantity,
                reason: reason(at),
            }
        })
}

/// What `units` of each of `lots` are worth.
fn worth(lots: &[&Lot], units: &[u64]) -> Decimal {
    let sold = lots.iter().zip(units);
    sold.map(|(lot, units)| walk::shares_of(*units) * lot.price_usd)
        .sum()
}

fn validate(request: &Request, offered: &[Lot]) -> Result<(), String> {
    require(request.schema_version == 1, "unsupported schema")?;
    require(
        (1..=9999).contains(&request.as_of.year()),
        "as_of is outside years 1 to 9999",
    )?;
    let section = &request.rebalancing_rule;
    section.check()?;
    let mandate = &request.composition.projection;
    require(
        section.target == mandate.allocation.equity.value(),
        "the mandate's target stock share differs from the rebalancing rule's",
    )?;
    require(
        mandate.target_fund == Symbol::new(section.stock_fund.as_str()),
        "the mandate's benchmark fund differs from the rebalancing rule's stock fund",
    )?;
    require(request.cash_usd >= Decimal::ZERO, "the cash is negative")?;
    require(
        request.cash_needed_usd >= Decimal::ZERO,
        "the cash needed is negative",
    )?;
    let limit = request.composition.max_company_drift_weight();
    require(
        limit > Decimal::ZERO && limit <= Decimal::ONE,
        "the company limit is out of range",
    )?;
    for fund in [&request.stock_buy, &request.bond_buy] {
        require(
            fund.mark > Decimal::ZERO,
            "a purchase needs a positive mark",
        )?;
    }
    validate_sheltered(request)?;
    let mut prices: BTreeMap<&str, Decimal> = BTreeMap::new();
    for lot in offered {
        require(
            !lot.symbol.is_empty()
                && lot.quantity > Decimal::ZERO
                && lot.price_usd >= Decimal::ZERO
                && lot.basis_usd >= Decimal::ZERO
                && (1..=9999).contains(&lot.holding_started.year()),
            "a lot is unnamed, empty, unpriced, misdated or listed twice",
        )?;
        let price = *prices.entry(&lot.symbol).or_insert(lot.price_usd);
        if price != lot.price_usd {
            return Err(format!(
                "the lots of {} have two prices, {price} and {}: state one price a security",
                lot.symbol, lot.price_usd
            ));
        }
    }
    Ok(())
}

fn is_stock(class: AssetClass) -> bool {
    matches!(class, AssetClass::Equity | AssetClass::Reit)
}

/// The household's value and its stock at the marks, and the stock by symbol.
fn totals(projection: &ProjectionRequest) -> (Decimal, Decimal, BTreeMap<Symbol, Decimal>) {
    let (mut household, mut stock) = (Decimal::ZERO, Decimal::ZERO);
    let mut stock_held: BTreeMap<Symbol, Decimal> = BTreeMap::new();
    for holding in &projection.holdings {
        let value = holding.value_usd.amount();
        household += value;
        if is_stock(holding.asset_class) {
            stock += value;
            *stock_held.entry(holding.symbol.clone()).or_default() += value;
        }
    }
    (household, stock, stock_held)
}

/// Every sheltered account is named once, its figures are in range, its
/// purchases are not after the order, its holdings are among the household's,
/// and the section's orders name only accounts the request states.
fn validate_sheltered(request: &Request) -> Result<(), String> {
    let (mut names, mut references) = (BTreeSet::new(), BTreeSet::new());
    // What the sheltered accounts hold of each symbol, as stock or not, and in cash.
    let mut held: BTreeMap<(&str, bool), Decimal> = BTreeMap::new();
    let mut cash = Decimal::ZERO;
    for account in &request.sheltered {
        require(
            !account.name.is_empty()
                && account.name != TAXABLE
                && names.insert(account.name.as_str())
                && references.insert(account.account),
            "a sheltered account is unnamed or named \"taxable\", or its name or reference is \
             given twice",
        )?;
        withholding(account)?;
        require(
            !account.stock.symbol.is_empty()
                && !account.bond.symbol.is_empty()
                && account.stock.symbol != account.bond.symbol
                && account.stock.value_usd >= Decimal::ZERO
                && account.bond.value_usd >= Decimal::ZERO
                && account.cash_usd >= Decimal::ZERO,
            "a sheltered account's funds are unnamed or the same, or a figure is negative",
        )?;
        require(
            [account.last_bought.stock, account.last_bought.bond]
                .into_iter()
                .flatten()
                .all(|day| day <= request.as_of),
            "a sheltered purchase is dated after the order",
        )?;
        *held
            .entry((account.stock.symbol.as_str(), true))
            .or_default() += account.stock.value_usd;
        *held
            .entry((account.bond.symbol.as_str(), false))
            .or_default() += account.bond.value_usd;
        cash += account.cash_usd;
    }
    let order = &request.rebalancing_rule.sheltered;
    require(
        order
            .buy_stock_order
            .iter()
            .chain(&order.sell_stock_order)
            .all(|name| names.contains(name.as_str())),
        "a sheltered order names an account the request does not state",
    )?;
    require(
        request
            .rebalancing_rule
            .cash_order
            .iter()
            .all(|name| name == TAXABLE || names.contains(name.as_str())),
        "the cash order names an account the request does not state",
    )?;
    let holdings = &request.composition.projection.holdings;
    let covered = |symbol: &str, stock: bool| -> Decimal {
        holdings
            .iter()
            .filter(|h| {
                h.symbol.as_str() == symbol
                    && is_stock(h.asset_class) == stock
                    && h.asset_class != AssetClass::Cash
            })
            .map(|h| h.value_usd.amount())
            .sum()
    };
    let in_cash: Decimal = holdings
        .iter()
        .filter(|h| h.asset_class == AssetClass::Cash)
        .map(|h| h.value_usd.amount())
        .sum();
    require(
        held.iter()
            .all(|((symbol, stock), value)| *value <= covered(symbol, *stock))
            && cash <= in_cash,
        "a sheltered holding is not among the household's holdings: each fund must be held \
         at least at its value, as stock or not as it is, and the cash as cash",
    )
}

/// The sheltered step's plan, by the proved `decide::shelter`.
pub(crate) struct ShelteredPlan {
    /// What the household has set, and its value and its stock in cents.
    settings: choice::Settings,
    household: u64,
    stock: u64,
    /// Every account of `request.sheltered` before the plan.
    accounts: Vec<choice::Sheltered>,
    shelter: Shelter,
    /// The purchases the plan leaves out because the fund is barred: the
    /// account's place, and 0 for its stock fund or 1 for its bond fund.
    left_out: Vec<(usize, usize)>,
}

impl ShelteredPlan {
    /// What each account of `request.sheltered` trades, in cents: of stock, of
    /// bonds and of cash.
    fn trades(&self) -> Result<Vec<[i64; 3]>, String> {
        let trade = |before: u64, after: u64| {
            let trade = i128::from(after) - i128::from(before);
            i64::try_from(trade).map_err(|_| RANGE.to_string())
        };
        let accounts = self.accounts.iter().zip(&self.shelter.after);
        accounts
            .map(|(before, after)| {
                Ok([
                    trade(before.stock, after.stock)?,
                    trade(before.bond, after.bond)?,
                    trade(before.cash, after.cash)?,
                ])
            })
            .collect()
    }
}

fn signed(cents: i64) -> Decimal {
    Decimal::new(cents, 2).normalize()
}

/// The household's settings in the integers of the proved rule, its sheltered
/// accounts by their places in the request.
fn settings(request: &Request) -> Result<choice::Settings, String> {
    let section = &request.rebalancing_rule;
    let place = |name: &String| request.sheltered.iter().position(|a| a.name == *name);
    // `validate_sheltered` has found every name.
    let places = |names: &[String]| names.iter().filter_map(place).collect();
    let mut turns = section.cash_order.split(|name| name == TAXABLE);
    let mut next = || places(turns.next().unwrap_or_default());
    let keep = cash_to_keep(section, request.cash_needed_usd)?;
    Ok(choice::Settings {
        band: section.band.millionths().ok_or(MILLIONTHS)?,
        // A run in which no cash is invested does not read the target.
        target: if section.invest_cash || request.review && !request.sheltered.is_empty() {
            millionths(section.target).ok_or(MILLIONTHS)?
        } else {
            0
        },
        invest_cash: section.invest_cash,
        keep: Opening::new(request.cash_usd, keep)?.reserve_ceiling,
        charges: section.fees.charges()?,
        buy_stock_order: places(&section.sheltered.buy_stock_order),
        sell_stock_order: places(&section.sheltered.sell_stock_order),
        cash_first: next(),
        cash_last: next(),
    })
}

/// The sheltered step (the proved `decide::shelter`), given whether each
/// account's stock fund and bond fund may be bought.
fn plan_with(request: &Request, open: &[[bool; 2]]) -> Result<ShelteredPlan, String> {
    let settings = settings(request)?;
    let account = |(account, open): (&ShelteredAccount, &[bool; 2])| {
        Ok::<_, String>(choice::Sheltered {
            cash: cents(account.cash_usd)?,
            stock: cents(account.stock.value_usd)?,
            bond: cents(account.bond.value_usd)?,
            withheld: withholding(account)?,
            buys_stock: open[0],
            buys_bonds: open[1],
        })
    };
    let accounts: Vec<_> = (request.sheltered.iter().zip(open))
        .map(account)
        .collect::<Result<_, _>>()?;
    let (household, stock, _) = totals(&request.composition.projection);
    let (household, stock) = (cents(household)?, cents(stock)?);
    let shelter = decide::shelter(&settings, &accounts, household, stock, request.review);
    let shelter = shelter.ok_or(RANGE)?;

    // What a barred fund keeps an account from buying: with its cash, and in
    // its turn to exchange while the accounts before it leave some of the shift.
    let mut left_out = vec![];
    for (at, (account, (stock, bonds))) in accounts.iter().zip(&shelter.bought).enumerate() {
        if (request.review || settings.invest_cash) && stock + bonds < account.cash {
            let barred = [(0, account.buys_stock), (1, account.buys_bonds)];
            let barred = barred.into_iter().filter(|(_, open)| !open);
            left_out.extend(barred.map(|(fund, _)| (at, fund)));
        }
    }
    let sells = shelter.sell > 0;
    let (mut left, order) = if sells {
        (shelter.sell, &settings.sell_stock_order)
    } else {
        (shelter.buy, &settings.buy_stock_order)
    };
    for (at, given) in order.iter().zip(&shelter.exchanged) {
        let (account, bought) = (&accounts[*at], shelter.bought[*at]);
        let (open, held) = if sells {
            (account.buys_bonds, account.stock + bought.0)
        } else {
            (account.buys_stock, account.bond + bought.1)
        };
        if !open && held > 0 && left > 0 {
            left_out.push((*at, usize::from(sells)));
        }
        left -= given;
    }
    Ok(ShelteredPlan {
        settings,
        household,
        stock,
        accounts,
        shelter,
        left_out,
    })
}

/// The rate of US dollars against themselves.
pub(crate) const US_RATE: u64 = books::postings::RATE as u64;

/// The highest withholding rate, 99 percent, in the proved postings' rate
/// unit. `postings::gross_for` steps a cent at a time from its first estimate,
/// and the steps grow as the rate nears one (about half a cent over one less
/// the rate), so a rate nearer one could hold the rule for hours.
const MOST_WITHHELD: u64 = 990_000_000_000;

/// A sheltered account's withholding rate in the proved postings' rate unit,
/// or why it cannot be used.
fn withholding(account: &ShelteredAccount) -> Result<u64, String> {
    exact_units(account.withholding_rate, US_RATE.ilog10())
        .filter(|rate| *rate <= MOST_WITHHELD)
        .ok_or_else(|| {
            "a sheltered account's withholding rate is not from 0 to 0.99 in whole \
             trillionths"
                .into()
        })
}

/// The cash to keep: the section's reserve and what the household needs on
/// hand beyond it.
pub(crate) fn cash_to_keep(
    section: &RebalancingRule,
    cash_needed_usd: Decimal,
) -> Result<Decimal, &'static str> {
    section
        .min_cash_reserve
        .checked_add(cash_needed_usd)
        .ok_or("the cash to keep exceeds the cent book")
}

/// Whether the taxable account can buy in this run: a review can, and so can
/// a run with cash beyond the cash to keep that `invest_cash` spends.
fn can_buy(request: &Request) -> bool {
    let section = &request.rebalancing_rule;
    let spare = || {
        let keep = cash_to_keep(section, request.cash_needed_usd);
        keep.is_ok_and(|keep| request.cash_usd > keep)
    };
    request.review || section.invest_cash && spare()
}

/// A purchase the gate protects: what the checks read, the fund, and the
/// sheltered account that buys it, if one does.
#[derive(Clone)]
struct Buying {
    bought: Bought,
    symbol: String,
    account: Option<String>,
}

/// The wash-sale gate over one request.
pub(crate) struct Screen {
    purchases: Purchases,
    losses: Losses,
    /// The purchases of the stock fund and of the bond fund.
    funds: [Bought; 2],
    /// Each sheltered account's stock fund and bond fund.
    accounts: Vec<[Bought; 2]>,
    /// The funds the sheltered step buys, once each by security.
    sheltered: Vec<Buying>,
    /// What this run can buy: both funds, or none in a run whose taxable
    /// account can buy nothing, then the sheltered purchases of any other
    /// security.
    buyable: Vec<Buying>,
    /// Each offered lot as the proved answer reads it, by the caller's reference.
    lots: BTreeMap<usize, HeldLot>,
}

impl Screen {
    /// The facts of the gate, before what the run can buy is known (`buys`).
    fn new(request: &Request, offered: &[Lot]) -> Self {
        let section = &request.rebalancing_rule;
        let mut index = Index::default();
        let funds = [&section.stock_fund, &section.bond_fund].map(|symbol| {
            index.bought(symbol, request.tax.as_ref().map(|tax| tax.buy_pool(symbol)))
        });
        // A sheltered purchase joins no Canadian pool.
        let accounts = (request.sheltered.iter())
            .map(|a| [&a.stock, &a.bond].map(|fund| index.bought(&fund.symbol, None)))
            .collect();
        let related = index.related(&section.replacements);
        let losses = (request.realized_trades.iter())
            .filter(|trade| trade.result_usd < Decimal::ZERO)
            .map(|trade| (trade.symbol.as_str(), trade.date));
        let barred = request.non_tradable.iter();
        let purchases = Purchases::new(&mut index, barred, losses, &related, request.as_of);
        // Every lot counts as an acquisition, offered or not.
        let held = (request.lots.iter().enumerate())
            .map(|(at, lot)| index.lot(&lot.symbol, request.pool(at), lot.acquired));
        let held: Vec<HeldLot> = held.collect();
        let lots = offered.iter().map(|lot| (lot.lot, held[lot.lot]));
        let lots = lots.collect();
        let mut acquired = held;
        for account in &request.sheltered {
            let last = &account.last_bought;
            for (position, day) in [(&account.stock, last.stock), (&account.bond, last.bond)] {
                if let Some(day) = day {
                    acquired.push(index.lot(&position.symbol, None, day));
                }
            }
        }
        let losses = Losses::new(request.as_of, acquired.into_iter(), related);
        Self {
            purchases,
            losses,
            funds,
            accounts,
            sheltered: vec![],
            buyable: vec![],
            lots,
        }
    }

    /// Whether each sheltered account's stock fund and bond fund may be bought:
    /// not when a recent loss bars the fund today.
    fn open(&self) -> Vec<[bool; 2]> {
        let open = |fund: Bought| self.purchases.refused(&[fund.security]).0 != 2;
        (self.accounts.iter())
            .map(|funds| funds.map(open))
            .collect()
    }

    /// Note what this run can buy: both of the rule's funds when the taxable
    /// account can buy, and what `plan` buys. Returns the funds it would buy
    /// but for a recent loss, with the first day each may be bought; an error
    /// when a fund it can buy is not tradable. A run that can buy nothing is not
    /// refused.
    pub(crate) fn buys(
        &mut self,
        request: &Request,
        plan: &ShelteredPlan,
    ) -> Result<Vec<Barred>, String> {
        let section = &request.rebalancing_rule;
        let sheltered = |at: usize, fund: usize| {
            let account = &request.sheltered[at];
            Buying {
                bought: self.accounts[at][fund],
                symbol: [&account.stock, &account.bond][fund].symbol.clone(),
                account: Some(account.name.clone()),
            }
        };
        let once = |funds: &mut Vec<Buying>, buying: Buying| {
            if (funds.iter()).all(|b| b.bought.security != buying.bought.security) {
                funds.push(buying);
            }
        };
        let mut bought = vec![];
        for (at, trade) in plan.trades()?.iter().enumerate() {
            for fund in [0, 1] {
                if trade[fund] > 0 {
                    once(&mut bought, sheltered(at, fund));
                }
            }
        }
        let mut wanted = vec![];
        if can_buy(request) {
            let symbols = [&section.stock_fund, &section.bond_fund];
            wanted.extend(
                self.funds
                    .into_iter()
                    .zip(symbols)
                    .map(|(bought, symbol)| Buying {
                        bought,
                        symbol: symbol.clone(),
                        account: None,
                    }),
            );
        }
        for buying in &bought {
            once(&mut wanted, buying.clone());
        }
        for (at, fund) in &plan.left_out {
            once(&mut wanted, sheltered(*at, *fund));
        }
        self.sheltered = bought;
        let mut barred = vec![];
        let mut buyable = vec![];
        for buying in wanted {
            match self.purchases.refused(&[buying.bought.security]).0 {
                0 => buyable.push(buying),
                2 => barred.push(Barred {
                    buyable_on: request
                        .as_of
                        .checked_add_days(Days::new(
                            self.purchases.frees_in(buying.bought.security),
                        ))
                        .ok_or("the day a fund frees is out of range")?,
                    symbol: buying.symbol,
                }),
                _ => {
                    let account = buying.account.map(|name| format!(" in {name}"));
                    return Err(format!(
                        "{}{} cannot be bought: it is not tradable",
                        buying.symbol,
                        account.unwrap_or_default()
                    ));
                }
            }
        }
        self.buyable = buyable;
        Ok(barred)
    }

    /// What the proved answer reads to hold lots back, of the lots of each sleeve
    /// in the order it is offered them.
    fn gate(&self, request: &Request, bonds: &[&Lot], stocks: &[&Lot]) -> answer::Gate {
        let watched = |lots: &[&Lot]| lots.iter().map(|lot| self.watched(lot)).collect();
        let today = gate::day(request.as_of);
        answer::Gate {
            bonds: watched(bonds),
            stocks: watched(stocks),
            near: self.losses.near.clone(),
            related: self.losses.related.clone(),
            today,
            window: SCREENING_DAYS,
            stock_fund: self.funds[0],
            bond_fund: self.funds[1],
            sheltered: self.sheltered.iter().map(|b| b.bought).collect(),
        }
    }

    /// A lot, and the cents its smallest sale needs in each country: against its
    /// own cost, and against what the request states.
    fn watched(&self, lot: &Lot) -> Watched {
        let piece = cash_rows::smallest(lot.quantity);
        let own = cash_rows::needs(piece, [lot.quantity, lot.basis_usd], US_RATE, 1);
        Watched {
            lot: self.lots[&lot.lot],
            needs: (own, lot.canadian_needs),
        }
    }

    /// What the review reads of the gate's list for `basket`.
    fn beside(&self, section: &RebalancingRule, basket: &Basket) -> Beside {
        let sold = basket.sells.iter().map(|sale| self.lots[&sale.lot]);
        let funds = (basket.buys.iter())
            .map(|buy| self.funds[usize::from(buy.symbol != section.stock_fund)]);
        Beside {
            lots: sold.chain(self.losses.near.iter().copied()).collect(),
            buys: funds
                .chain(self.sheltered.iter().map(|b| b.bought))
                .collect(),
            related: self.losses.related.clone(),
        }
    }

    /// The lots of `offered`, by the caller's reference, that the proved answer
    /// holds back in its first asking (`answer::held_back`).
    pub(crate) fn held_back<'l>(
        &self,
        request: &Request,
        offered: impl Iterator<Item = &'l Lot<'l>>,
    ) -> Result<BTreeSet<usize>, String> {
        let charges = request.rebalancing_rule.fees.charges()?;
        let gate = self.gate(request, &[], &[]);
        let may: Vec<Bought> = self.buyable.iter().map(|b| b.bought).collect();
        let held = |lot: &&Lot| {
            walk::figures(lot).is_none_or(|(left, price)| {
                answer::held_back(&charges, &gate, &may, price, left, self.watched(lot), false)
            })
        };
        Ok(offered.filter(held).map(|lot| lot.lot).collect())
    }
}

/// The one right basket of the request, and its cent rows; or why nothing is traded.
pub(crate) fn propose(request: &Request) -> Result<(Basket, Rows), String> {
    let mut offered = request.offered();
    validate(request, &offered)?;
    // The sheltered plan does not depend on the taxable lots, so the gate knows
    // every sheltered purchase before it screens them.
    let mut screen = Screen::new(request, &offered);
    let plan = plan_with(request, &screen.open())?;
    let barred = screen.buys(request, &plan)?;
    offered.retain(|lot| !walk::worthless(lot));
    choose(request, &offered, &plan, &screen, barred)
}

/// The basket of the lots `offered`, with the `barred` funds left unbought; or why
/// nothing is traded.
fn choose(
    request: &Request,
    offered: &[Lot],
    plan: &ShelteredPlan,
    screen: &Screen,
    barred: Vec<Barred>,
) -> Result<(Basket, Rows), String> {
    let (household, stock, stock_held) = totals(&request.composition.projection);
    require(household > Decimal::ZERO, "the household holds nothing")?;
    let buy_symbol = Symbol::new(request.rebalancing_rule.stock_fund.as_str());
    let mut symbols: BTreeSet<Symbol> = stock_held.keys().cloned().collect();
    symbols.insert(buy_symbol.clone());
    let mut trades = plan.trades()?;
    for (account, trade) in request.sheltered.iter().zip(&trades) {
        if trade[0] != 0 {
            symbols.insert(Symbol::new(account.stock.symbol.as_str()));
        }
    }
    for lot in offered.iter().filter(|lot| !lot.bond) {
        symbols.insert(Symbol::new(lot.symbol.as_str()));
    }
    let look = look(&request.composition.projection, &symbols)?;
    require(
        !look.by_symbol[&buy_symbol].is_empty(),
        "the stock purchase has no look-through",
    )?;

    let mut standing = Standing {
        look: &look,
        has: vec![Decimal::ZERO; look.names.len()],
        stock: Decimal::ZERO,
    };
    for (symbol, value) in &stock_held {
        standing.add(symbol, *value);
    }
    let before = standing.gap();

    // The lots that may be sold, each sleeve's in the order of its walk. The
    // orders of a run are numbered by security, over both.
    let mut securities = Securities::new();
    for lot in offered {
        let next = securities.len();
        securities.entry(lot.symbol.as_str()).or_insert(next);
    }
    let (wait, held_back) = waiting(request, offered, screen)?;
    let waits = |lot: &&Lot| wait.contains(&lot.lot);
    // A security is never exited when one of its lots is not offered, is worth nothing
    // or waits.
    let free = offered.iter().filter(|lot| !waits(lot)).map(|lot| lot.lot);
    let free: BTreeSet<usize> = free.collect();
    let others = (request.lots.iter().enumerate()).filter(|(at, _)| !free.contains(at));
    let kept = others.map(|(_, lot)| lot.symbol.as_str()).collect();
    let sleeve = |bond: bool| {
        let lots = offered.iter().filter(|lot| lot.bond == bond && !waits(lot));
        walk::offers(lots, &securities, &kept, request.as_of)
    };
    let ((bonds, bond_offers), (stocks, stock_offers)) = (sleeve(true)?, sleeve(false)?);

    // The request in the integers of the proved rule. Only a review reads the
    // companies. A fund the gate bars has no quote.
    let section = &request.rebalancing_rule;
    let (companies, account_funds) = if request.review {
        let policy = request.composition.projection.allocation.equity.value() * household;
        standing.read(request, policy, &securities)?
    } else {
        let companies = Companies {
            of: vec![vec![]; securities.len()],
            direct: vec![None; securities.len()],
            benchmark: vec![],
            has: vec![],
            stock: plan.stock,
            policy: 0,
        };
        (companies, vec![vec![]; request.sheltered.len()])
    };
    let can_buy = can_buy(request);
    let quoted = |symbol: &String, fund: &Fund| -> Result<Option<cash::Quote>, &str> {
        let limit = limit_cents(fund.mark, section.fees.limit_buffer);
        let buys = can_buy && barred.iter().all(|barred| barred.symbol != *symbol);
        buys.then(|| cash_rows::quote(0, fund.mark, limit?, 0))
            .transpose()
    };
    let stock_fund = quoted(&section.stock_fund, &request.stock_buy)?;
    let cash_usd = cents(request.cash_usd)?;
    let asked = decide::Request {
        unit: SHARE_UNIT,
        settings: plan.settings.clone(),
        household: plan.household,
        stock: plan.stock,
        cash: cash_usd,
        review: request.review,
        accounts: plan.accounts.clone(),
        account_funds,
        bonds: bond_offers.clone(),
        stocks: stock_offers.clone(),
        terms: Terms {
            price: walk::parts(section.max_gain_per_excess)?,
            floor: walk::parts(section.min_excess_share)?,
            trading: walk::parts(section.trading_cost)?,
            order: money(section.min_order_usd)?,
            cap: Some(cents(
                request.composition.max_company_drift_weight() * household,
            )?),
            buys: stock_fund.is_some(),
        },
        companies,
        stock_fund,
        bond_fund: quoted(&section.bond_fund, &request.bond_buy)?,
    };
    let gate = screen.gate(request, &bonds, &stocks);
    let (chosen, refused) = match answer::answer(asked, &gate) {
        Answered::Basket(chosen, refused) => (chosen, refused),
        Answered::Charges => {
            return Err(
                "the sales' fees and the cash to keep exceed the opening cash and the sale \
                 proceeds"
                    .into(),
            );
        }
        Answered::Unfit => return Err("the settings or the lots are out of order".into()),
        Answered::TooLarge => return Err(RANGE.into()),
    };
    // What each basket ran out of, and the lots its small orders left out: of
    // the one refused too.
    let mut ran_out = Exhausted::default();
    let mut left_out = vec![];
    for decision in [Some(&chosen), refused.as_ref()]
        .into_iter()
        .flatten()
        .map(|chosen| &chosen.decision)
    {
        let ends = exhausted(decision, &bond_offers, &stock_offers)?;
        ran_out.stock |= ends.stock;
        ran_out.bonds |= ends.bonds;
        let trimmed = &decision.review.stocks;
        let chosen = trimmed.chosen.iter().zip(&trimmed.excess);
        left_out.extend(
            (stocks.iter().zip(chosen))
                .filter(|(_, (chosen, stays))| chosen > stays)
                .map(|(lot, _)| *lot),
        );
    }
    let small: BTreeSet<&String> = left_out.iter().map(|lot| &lot.symbol).collect();
    let Decision {
        shelter,
        opening,
        review,
        cash,
        purchases,
    } = chosen.decision;

    // The basket's sales, one row a lot with the first step that sold of it:
    // what the review sells, then the lots sold only for the cash to keep.
    let bond_reason = |at: usize| match review.bonds[at] {
        0 => Reason::Cash,
        _ => Reason::Band,
    };
    let trimmed = &review.stocks;
    let stock_reason = |at: usize| {
        if trimmed.sold[at] == 0 {
            Reason::Cash
        } else if trimmed.excess[at] > 0 && trimmed.band[at] == 0 {
            Reason::Excess
        } else if trimmed.enough[at] > 0 {
            Reason::Band
        } else {
            Reason::CompanyLimit
        }
    };
    let mut sells: Vec<Sale> = sales(&bonds, &cash.sold_bonds, bond_reason)
        .chain(sales(&stocks, &cash.sold_stocks, stock_reason))
        .collect();
    sells.sort_by_key(|sale| sale.reason == Reason::Cash);
    // The whole-cent rows the verifier will book for them.
    let lots: BTreeMap<usize, &Lot> = offered.iter().map(|lot| (lot.lot, lot)).collect();
    let sold: Vec<Sold> = sells
        .iter()
        .map(|sale| Sold {
            slot: sale.lot,
            symbol: &sale.symbol,
            held: lots[&sale.lot].quantity,
            quantity: sale.shares,
            price: lots[&sale.lot].price_usd,
        })
        .collect();
    let sale_book = sale_rows(&sold, &section.fees)?;

    let mut fees_cents = cents(sale_book.spread)?;
    for row in &sale_book.rows {
        fees_cents += row.commission;
    }
    let (mut buys, mut booked) = (vec![], vec![]);
    let bills = &purchases.bills;
    for (bought, quote, symbol) in [
        (bills.bonds, &request.bond_buy, &section.bond_fund),
        (bills.stock, &request.stock_buy, &section.stock_fund),
    ] {
        let Some(bought) = bought.filter(|bought| bought.shares > 0) else {
            continue;
        };
        fees_cents += bought.row.commission + bought.spread;
        buys.push(Purchase {
            symbol: symbol.clone(),
            shares: bought.shares.into(),
            mark: quote.mark,
            limit: dollars(bought.row.limit / bought.shares),
            mark_value_usd: dollars(bought.row.marked),
            limit_value_usd: dollars(bought.row.limit),
            commission_usd: dollars(bought.row.commission),
            spread_usd: dollars(bought.spread),
        });
        booked.push(bought);
    }
    let stock_shares = Decimal::from(bills.stock.map_or(0, |bought| bought.shares));

    // The sheltered accounts' trades, then what each gives in the cash order:
    // the bonds and stock it sells for that are cash until they leave it.
    let sheltered = signed(trades.iter().map(|trade| trade[0]).sum());
    let places = plan.settings.cash_first.iter().zip(&opening.first);
    let turns = places.chain(plan.settings.cash_last.iter().zip(&purchases.last));
    let mut withdrawals = vec![];
    let mut withdrawn = 0;
    for (at, turn) in turns {
        let gross = turn.cash + turn.bond + turn.stock;
        if gross == 0 {
            continue;
        }
        let part = |cents: u64| i64::try_from(cents).map_err(|_| RANGE);
        let trade = &mut trades[*at];
        trade[0] -= part(turn.stock)?;
        trade[1] -= part(turn.bond)?;
        trade[2] += part(turn.stock + turn.bond)?;
        withdrawn += turn.net;
        let account = &request.sheltered[*at];
        withdrawals.push(Withdrawal {
            account: account.account,
            name: account.name.clone(),
            gross_usd: from_cents(gross),
            withheld_usd: from_cents(gross - turn.net),
            net_usd: from_cents(turn.net),
        });
    }
    let gives = |account: &ShelteredAccount| withdrawals.iter().any(|w| w.name == account.name);
    let exchanges: Vec<Exchange> = (request.sheltered.iter().zip(&trades))
        .filter(|(account, trade)| **trade != [0; 3] || gives(account))
        .map(|(account, trade)| Exchange {
            account: account.account,
            name: account.name.clone(),
            stock_usd: signed(trade[0]),
            bond_usd: signed(trade[1]),
            cash_usd: signed(trade[2]),
        })
        .collect();
    let cash_raised = if cash_usd < opening.keep {
        purchases.closing.saturating_sub(cash_usd)
    } else {
        0
    };

    // The household after the basket, at the marks. What the review sold of
    // stock but not for bonds, the bonds the band sold and the spare cash it
    // spent count as the benchmark fund.
    let asked = review.asked;
    let mut stock_after = stock + stock_shares * request.stock_buy.mark;
    for (account, trade) in request.sheltered.iter().zip(&trades) {
        if trade[0] != 0 {
            standing.add(
                &Symbol::new(account.stock.symbol.as_str()),
                signed(trade[0]),
            );
            stock_after += signed(trade[0]);
        }
    }
    for sale in sells.iter().filter(|sale| !lots[&sale.lot].bond) {
        standing.add(&Symbol::new(sale.symbol.as_str()), -sale.value_usd);
        stock_after -= sale.value_usd;
    }
    let stock_sold = worth(&stocks, &trimmed.sold);
    let for_bonds = stock_sold.min(from_cents(asked.stock));
    let into_stock = worth(&bonds, &review.bonds) + from_cents(asked.cash);
    standing.add(&buy_symbol, into_stock + stock_sold - for_bonds);
    let after = standing.gap();

    let gains = |positive: bool| -> Decimal {
        let gains = sells.iter().map(|sale| sale.gain_usd);
        gains.filter(|g| (*g > Decimal::ZERO) == positive).sum()
    };
    let [
        lower_trigger,
        lower_destination,
        upper_destination,
        upper_trigger,
    ] = plan.settings.band;
    let band_shortfall = books::basket::band_shortfall(
        plan.household,
        shelter.stock,
        cents(stock_after)?,
        lower_trigger,
        lower_destination,
        upper_destination,
        upper_trigger,
    );
    let measures = Measures {
        household_usd: household,
        stock_before_usd: stock,
        stock_after_usd: stock_after,
        drift_before_usd: drift(&before),
        drift_after_usd: drift(&after),
        largest_excess_before: largest(&before, &look.names),
        largest_excess_after: largest(&after, &look.names),
        band_usd: from_cents(shelter.sell) + from_cents(shelter.buy),
        band_shortfall_usd: from_cents(band_shortfall),
        sheltered_usd: sheltered,
        cash_to_stock_usd: from_cents(purchases.spend.cash_to_stock),
        cash_to_bond_usd: from_cents(purchases.spend.cash_to_bonds),
        cash_raised_usd: from_cents(cash_raised.checked_add(withdrawn).ok_or(RANGE)?),
        cash_short_usd: from_cents(purchases.short),
        sold_usd: sells.iter().map(|sale| sale.value_usd).sum(),
        estimated_fees_usd: dollars(fees_cents),
        gains_usd: gains(true),
        losses_usd: gains(false),
    };
    let beyond = look.names.iter().zip(&trimmed.beyond);
    let basket = Basket {
        schema_version: 1,
        rebalancing_rule_sha256: request.rebalancing_rule.sha256(),
        below_minimum: small.into_iter().cloned().collect(),
        outside_company_limit: (beyond.filter(|(_, beyond)| **beyond))
            .map(|(name, _)| name.clone())
            .collect(),
        exhausted: ran_out,
        sells,
        buys,
        exchanges,
        withdrawals,
        measures,
        held_back,
        barred,
    };
    let rows = Rows {
        beside: screen.beside(section, &basket),
        sales: sale_book,
        buys: booked,
    };
    Ok((basket, rows))
}

/// Which sleeves `decision` ran out of, of the lots it was offered.
fn exhausted(decision: &Decision, bonds: &[Offer], stocks: &[Offer]) -> Result<Exhausted, String> {
    let (review, cash) = (&decision.review, &decision.cash);
    let missing = |offers, sold, wanted, raised: &Raised| {
        Ok::<_, String>(walk::missing(offers, sold, wanted)? || raised.short > 0)
    };
    // What the band sells of the securities that stay, before of another.
    let trimmed = &review.stocks;
    let stay: BTreeSet<usize> = (stocks.iter().zip(&trimmed.excess))
        .filter(|(_, units)| **units > 0)
        .map(|(offer, _)| offer.security)
        .collect();
    let of_basket: Vec<u64> = (stocks.iter().zip(&trimmed.enough))
        .map(|(offer, units)| units * u64::from(stay.contains(&offer.security)))
        .collect();
    Ok(Exhausted {
        stock: missing(stocks, &of_basket, review.asked.stock, &cash.stocks)?,
        bonds: missing(bonds, &review.bonds, review.asked.bonds, &cash.bonds)?,
    })
}
