//! One basket by rule, with no search.
//!
//! Every company has one target: its weight in the benchmark fund times the
//! household's stock total, read through the same fund look-through as the
//! company review. What the household holds above a target is that company's
//! excess, and drift is the sum of the excesses.
//!
//! Sheltered step. Before any taxable trade, a review, and with `invest_cash`
//! every run, first invests the cash of every sheltered account, in the order
//! the request states them, toward the month's target as spare taxable cash is
//! invested: its stock fund while the household's stock, with what these
//! purchases have bought so far, is below the target, up to the target, and
//! the rest its bond fund (the proved `books::choice::invest`). A barred
//! fund's part of the cash stays cash. In a review the band then reads the
//! household as it stands after these purchases, and the review exchanges
//! stock and bonds inside the sheltered accounts the section's orders name
//! (the proved `books::choice::exchange`): the band's shift is filled account
//! by account in the order the section gives (`sell_stock_order` above the
//! band, `buy_stock_order` below), each as far as the account's stock, or its
//! bonds, reach. An account in neither order is never sold or exchanged. The
//! taxable steps act on what is left of the shift (`books::choice::shift` and
//! `asked`, proved in `shared/spec/Merrillfront/Household/OneBasketBand.lean`).
//!
//! The rule sells in three steps:
//!
//! 1. Band. When stock is outside its band the household trades to the
//!    destination. Above the band it sells stock and buys the bond fund; below
//!    it sells bonds and buys the benchmark fund.
//! 2. Company limit. A company further from its policy target than the limit,
//!    above or below, is brought back to the limit whatever the gain. This is
//!    the company review's own measure, so a basket that leaves no company
//!    outside the limit here passes that review at the marks.
//! 3. Excess. More stock is sold, and the benchmark fund bought, only while a
//!    sale carries no more gain or loss per dollar of excess it removes than
//!    the stated price.
//!
//! Stock sales are ordered by gain or loss per dollar of excess removed,
//! lowest first, so lots near their cost in the holdings furthest above target
//! go first. A fund is sold lot by lot. A directly held stock is sold as one
//! piece, its cheapest lots up to its company's excess, and only when the
//! piece is worth an order. Shares are whole, but for a full exit.
//!
//! Closest to cost. A walk of the bond lots, of the stock lots or of one
//! directly held stock's lots reaches them in one proved order
//! (`books::choice::reached_before`): by the gain or loss at the mark, unsigned,
//! in trillionths of the lot's worth, then long-term before short-term, then
//! the lot acquired earlier, then the lower reference.
//!
//! Full exit. A sale that leaves a security only parts of a share in its
//! lots sells each of its lots in full instead, parts of a share and lots
//! under one share included. A walk closest to cost reaches the lots under one
//! share last, after every lot with a whole share and in the same order among
//! themselves, and a security held only in such lots is exited whole when the
//! walk reaches it. A security with a lot the rule may not sell, one not
//! offered (among the other acquisitions), one worth nothing, which is never
//! sold, one the wash-sale gate holds back or one that waits for the long-term
//! rate, is never exited: its parts of a share are not sold. What a walk sells
//! to its first point that is enough, exits included, is the proved
//! `books::choice::sell_down`.
//!
//! A directly held stock waits for the long-term rate: a gain lot that is not
//! yet long-term is not sold, and no gain lot is sold while the stock's last
//! one turns long-term by December 31. Funds do not wait.
//!
//! The rule runs the wash-sale gate (`crate::gate`) itself, so no caller can
//! have a basket without it. The purchases it protects are the two funds the
//! rule can buy and every fund the sheltered step buys; the acquisitions it
//! counts include each sheltered account's last purchase of each fund.
//!
//! - A fund the rule can buy in this run, or that the sheltered step buys,
//!   that a recent loss bars today is not bought, and the basket names it and
//!   the day it frees (`barred`). The basket is chosen as if the fund could not
//!   be bought: a step that would buy it leaves that money in cash, and a sale
//!   made only to pay for it is not made. A sheltered account's cash meant
//!   for it stays cash, and an account whose exchange would buy it is passed
//!   over. A fund that is not tradable at all stops the rule.
//! - An offered lot some sale of which could be at a loss is held back before
//!   any step when the loss check refuses that loss. One could unless its
//!   smallest sale, one share, brings its cost, its charges and a margin of a
//!   few cents for rounding (the proved `books::choice::could_lose`). The rule
//!   chooses first with an order's minimum commission left out of those
//!   charges, then asks the loss check of the finished basket, each lot's
//!   share bearing its part of its own order's minimum. If the check refuses,
//!   the rule chooses once more, with the whole minimum on each lot's one
//!   share, and that basket the check accepts (proved). There is no third choice.
//! - A basket either check refuses is not returned.
//!
//! The rule knows no more about tax than that and the long-term wait. The
//! `proposal` module books the basket and prices it with the tax engine.
//!
//! Cash. The household keeps the section's reserve and what the caller says
//! it needs on hand beyond it (`cash_needed_usd`): the cash to keep. No
//! purchase is paid out of it.
//!
//! - With more cash than that and `invest_cash` set, every run invests the
//!   spare cash: below the band, in a review, it buys the benchmark fund before
//!   any bond lot is sold, then it buys the benchmark fund up to the policy's
//!   target, and the rest buys the bond fund. Without `invest_cash` it stays
//!   cash.
//! - With less, the basket raises the difference and does not reinvest it,
//!   whether the cash is short of the reserve alone or of what is needed
//!   beyond it. Above the band the stock the band sells for bonds counts
//!   first, so only the bond purchase is smaller. Nothing else the steps sell
//!   counts: below the band the raise is added to the band's bond sale, and
//!   stock the company limit and the excess sell still buys the benchmark
//!   fund, so the purchase of stock is not made smaller. For what is still
//!   missing, bond lots closest to their cost are sold, then stock lots
//!   closest to their cost, in whole shares but for a full exit, to the first
//!   share after which the booked cents cover it with every order's fees (the
//!   proved `books::choice::raise`). When the bond lots run out the
//!   cash comes before the purchase of stock. A lot the wash-sale gate holds
//!   back or that waits for the long-term rate is not sold. What the offered
//!   lots cannot raise is reported, not refused.
//!
//! When the benchmark fund is barred, below the band the taxable account
//! neither sells bonds for it nor spends spare cash on it, the band sells
//! above it no more than the band needs, the company limit and the excess sell
//! nothing for it (a company left outside the limit is named), and spare cash
//! the rule would put in it stays cash. When the bond fund is barred, the band
//! still sells stock above it and the proceeds stay cash, as does spare cash
//! the rule would put in it.
//!
//! A run that is not a review (`review` false) skips the three steps and the
//! exchanges: it sells only to raise cash, and buys only with cash under
//! `invest_cash`. A run that can buy nothing (not a review, and no cash that
//! `invest_cash` would spend) has no purchase for the gate to protect: no fund
//! refuses it, and a loss lot is held back only for an acquisition already
//! made near the order.
//!
//! A Rust caller whose household holds its stock as one pooled sleeve builds
//! its request with `Request::single_company` from typed facts: the request the
//! JSON would state, decided by the same `propose`. `idle` says, from the
//! section, the cash, the cash needed and `review` alone, when such a run can
//! trade nothing, so the caller can leave the request unbuilt.
use crate::cash_rows::{
    self, Opening, Schedule, Securities, Sold, dollars, limit_cents, money, sale_rows,
};
use crate::gate::{self, Index, Losses, Purchases};
use crate::policy::{RebalancingRule, TAXABLE};
use books::basket::{Bought, HeldLot};
use books::broker_cash as cash;
use books::choice;
use chrono::{Datelike, Days, NaiveDate};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use portfolio::units::{cents, exact_units, from_cents, shares};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use tax::us::cap_gains::long_term_anniversary;
use tax_optimize::asset_location::AllocationWeight;
use tax_optimize::composition::{MarkedHolding, ProjectionRequest, project};

mod build;
#[cfg(test)]
pub(crate) mod tests;
mod walk;

pub use build::PooledHousehold;
use walk::{CashNeed, Sleeve};

pub(crate) const RANGE: &str = "a purchase exceeds the cent book";
const MILLIONTHS: &str = "a band bound is not a whole number of millionths";

/// Company weights of one dollar, by company index.
type Weights = Vec<(usize, Decimal)>;

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub struct Quote {
    /// The fund's price per share at the marks.
    pub mark: Decimal,
    /// The Canadian pool a purchase joins, when the account's lots have pools.
    pub pool: Option<String>,
}

/// A lot the caller offers for sale. The caller has already left out
/// non-tradable positions; the rule itself holds back the losses the wash-sale
/// gate refuses.
#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub struct Lot {
    /// The caller's reference, returned unchanged.
    pub lot: usize,
    pub symbol: String,
    /// Shares held; only whole shares are sold, but for a full exit of the
    /// security, which sells every lot of it in full.
    pub quantity: Decimal,
    /// The price of one share at the marks, the same for every lot of the
    /// security, and the lot's US cost.
    pub price_usd: Decimal,
    pub basis_usd: Decimal,
    /// The day the holding period starts, as the long-term rate counts it.
    pub holding_started: NaiveDate,
    /// The day the lot was acquired, as the replacement rules count it.
    pub acquired: NaiveDate,
    /// The lot's Canadian pool, when it has one.
    pub pool: Option<String>,
    /// The US cents its smallest sale, one share or all it holds when that is
    /// less, must bring after its charges for the caller's books to record no
    /// loss in Canadian dollars, whatever is sold of it (`choice::needs`): 0
    /// when it has no Canadian result, `u64::MAX` when no cents are enough.
    pub canadian_needs: u64,
    /// The same for a loss in US dollars of one of its owners, when the
    /// caller's books split it between two. The rule itself asks what the lot
    /// needs as a whole.
    #[serde(default)]
    pub us_needs: u64,
    /// Whether the lot is of a bond fund rather than of stock.
    #[serde(default)]
    pub bond: bool,
}

/// An acquisition the rule may not sell but the replacement rules count.
#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub struct Acquisition {
    pub symbol: String,
    pub pool: Option<String>,
    pub acquired: NaiveDate,
}

/// A fund a sheltered account holds, and its value at the marks.
#[derive(Clone, Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub struct Position {
    pub symbol: String,
    /// The account's holding of the fund at the marks.
    pub value_usd: Decimal,
}

/// The day a sheltered account last bought each of its funds, or null when it
/// has bought none. Both are required, so an omission is stated, not silent.
#[derive(Clone, Deserialize)]
#[cfg_attr(test, derive(Serialize))]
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
#[cfg_attr(test, derive(Serialize))]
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

#[derive(Deserialize)]
#[cfg_attr(test, derive(Serialize))]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub(crate) schema_version: u32,
    pub(crate) as_of: NaiveDate,
    /// The look-through request with every marked holding of the household.
    pub(crate) projection: ProjectionRequest,
    pub(crate) lots: Vec<Lot>,
    /// Every other acquisition the replacement rules count: the account's lots
    /// that are not offered.
    pub(crate) other_acquisitions: Vec<Acquisition>,
    /// The days on which a loss was realized, by symbol.
    pub(crate) recent_losses: BTreeMap<String, Vec<NaiveDate>>,
    /// Symbols that may not be bought.
    pub(crate) non_tradable: BTreeSet<String>,
    /// Every sheltered account of the household, in the order a review
    /// invests their cash. Those the section's orders name may be exchanged.
    pub(crate) sheltered: Vec<ShelteredAccount>,
    /// The policy's rebalancing rule: the band, the limits, the fees, the cash
    /// to keep and the two funds the rule buys.
    pub(crate) rebalancing_rule: RebalancingRule,
    /// Furthest one company may stay from its policy target, above or below,
    /// as a share of the household: the company review's own limit.
    #[serde(default)]
    pub(crate) max_company_drift_weight: Option<Decimal>,
    /// The marks of the benchmark fund and the bond fund the rule buys.
    pub(crate) stock_buy: Quote,
    pub(crate) bond_buy: Quote,
    /// The USD cash in the account. The cash beyond the cash to keep, with
    /// the proceeds, pays the fees and covers limit prices above the marks.
    pub(crate) cash_usd: Decimal,
    /// Cash the household must have on hand beyond the section's reserve: the
    /// bills due and the month's spending less the income expected. The cash
    /// to keep is the reserve plus this.
    pub(crate) cash_needed_usd: Decimal,
    /// Whether this run reviews the mix. When false the band, the company
    /// limit and the excess steps do not run.
    pub(crate) review: bool,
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
    /// Symbols whose excess sales fell short of the minimum and were left out.
    pub below_minimum: Vec<String>,
    /// Companies still outside the limit because no offered lot moves them.
    pub outside_company_limit: Vec<String>,
    /// Stocks whose gain lots all wait for the long-term rate.
    pub held_back: Vec<HeldBack>,
    /// Funds this run would buy that a recent loss bars today, each named
    /// once: none of them is bought.
    pub barred: Vec<Barred>,
    /// Whether a walk over the offered lots of stock, and of bonds, reached
    /// their end while it still looked for a lot to sell, in this basket or
    /// in the first choice the gate refused before it.
    pub exhausted: Exhausted,
    /// The securities sold of which the loss check was told that a sale could
    /// be at a loss, in US dollars and in Canadian: no other sale is booked at
    /// one.
    #[serde(skip)]
    pub could_lose: BTreeMap<String, [bool; 2]>,
    /// The lots the first choice sold, when the gate refused it and this is the
    /// second.
    #[serde(skip)]
    pub first_choice: Vec<usize>,
}

/// For each sleeve, whether a walk over its offered lots, closest to their
/// cost first, reached the end of them while it still wanted to sell: the
/// band's or the cash step's walk over the stock lots, or a walk over the bond
/// lots below the band or in the cash step. A lot under one share of a
/// security that is not exited when the walk reaches it, a lot held back by
/// the gate and one waiting for the long-term rate are passed over, not an
/// end. A walk that stops because it has what it wants has not run out.
///
/// With each, the most dollars of sales a walk over that sleeve still wanted
/// when it ran out, none when none ran out. The amounts tell a caller that
/// offered only some lots how many more would do; they are not part of the
/// basket's statement.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Exhausted {
    pub stock: bool,
    pub bonds: bool,
    #[serde(skip)]
    pub stock_usd: Decimal,
    #[serde(skip)]
    pub bonds_usd: Decimal,
}

impl Exhausted {
    /// What ran out in either choice.
    fn or(self, other: Self) -> Self {
        Exhausted {
            stock: self.stock || other.stock,
            bonds: self.bonds || other.bonds,
            stock_usd: self.stock_usd.max(other.stock_usd),
            bonds_usd: self.bonds_usd.max(other.bonds_usd),
        }
    }
}

/// Whether a walk over a sleeve's offered lots ran out, and the most dollars
/// of sales one still wanted then.
#[derive(Clone, Copy, Debug, Default)]
struct Short {
    ran_out: bool,
    usd: Decimal,
}

impl Short {
    /// A walk ran out still wanting `usd` dollars of sales.
    fn wanted(&mut self, usd: Decimal) {
        self.ran_out = true;
        self.usd = self.usd.max(usd);
    }
}

impl Exhausted {
    fn of(stock: Short, bonds: Short) -> Self {
        Exhausted {
            stock: stock.ran_out,
            bonds: bonds.ran_out,
            stock_usd: stock.usd,
            bonds_usd: bonds.usd,
        }
    }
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

/// Why the rule trades nothing on a request it can read: a fact of the
/// household or of its settings. Whatever else keeps the rule from an answer
/// is a fault, an `Err`: a request that is not in order, a figure the books do
/// not hold, or a check the rule's own basket fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NoTrade {
    /// The household has nothing at the marks.
    HoldsNothing,
    /// A fund this run would buy may not be bought at all: its symbol, and the
    /// sheltered account that would buy it, if one would.
    NotTradable {
        fund: String,
        account: Option<String>,
    },
    /// The fees of the sales the household needs, with the cash it must keep,
    /// come to more than its cash and what the sales bring.
    FeesAboveCash,
}

impl std::fmt::Display for NoTrade {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            NoTrade::HoldsNothing => write!(f, "the household holds nothing"),
            NoTrade::NotTradable { fund, account } => {
                write!(f, "{fund}")?;
                if let Some(account) = account {
                    write!(f, " in {account}")?;
                }
                write!(f, " cannot be bought: it is not tradable")
            }
            NoTrade::FeesAboveCash => write!(
                f,
                "the sales' fees and the cash to keep exceed the opening cash and the sale \
                 proceeds"
            ),
        }
    }
}

/// The rule's answer to a request: a basket, which can be empty, or why it
/// trades nothing.
#[derive(Debug)]
pub enum Answer {
    Basket(Box<Basket>, BTreeSet<usize>),
    NoTrade(NoTrade),
}

impl Answer {
    /// The basket and the lots the gate held back, for a caller to whom a
    /// reason not to trade is an error too.
    pub fn basket(self) -> Result<(Basket, BTreeSet<usize>), String> {
        match self {
            Answer::Basket(basket, held) => Ok((*basket, held)),
            Answer::NoTrade(reason) => Err(reason.to_string()),
        }
    }
}

struct Held<'a> {
    /// The lot as the caller offers it.
    offered: &'a Lot,
    symbol: Symbol,
    price: Decimal,
    gain_per_share: Decimal,
    /// Gain or loss per dollar sold, unsigned.
    cost: Decimal,
    /// The company of a directly held stock.
    company: Option<usize>,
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

/// A symbol's own entry in the book: its fund weights and its company.
type Entry<'a> = (
    Option<&'a BTreeMap<String, AllocationWeight>>,
    Option<&'a String>,
);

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
    // A dollar of one symbol projects to the companies of its own entry and
    // of the target fund's, so after the whole book has been read once, each
    // symbol is projected with only those two entries: the same rows.
    unit.holdings = vec![];
    project(&unit).map_err(|e| e.to_string())?;
    let book = std::mem::take(&mut unit.book.funds);
    let direct = std::mem::take(&mut unit.book.direct);
    let coverage = std::mem::take(&mut unit.book.fund_coverage);
    let entry = |unit: &mut ProjectionRequest, symbol: &Symbol| {
        if let Some(weights) = book.get(symbol) {
            unit.book.funds.insert(symbol.clone(), weights.clone());
        }
        if let Some(company) = direct.get(symbol) {
            unit.book.direct.insert(symbol.clone(), company.clone());
        }
        if let Some(facts) = coverage.get(symbol) {
            unit.book
                .fund_coverage
                .insert(symbol.clone(), facts.clone());
        }
    };
    let target_fund = unit.target_fund.clone();
    entry(&mut unit, &target_fund);
    // Symbols with no coverage facts and the same entry, or none, project to
    // the same rows; each such entry is projected once.
    let mut seen: BTreeMap<Entry, Weights> = BTreeMap::new();
    for (count, symbol) in symbols.iter().enumerate() {
        let key = (!coverage.contains_key(symbol)).then(|| (book.get(symbol), direct.get(symbol)));
        if let Some(weights) = key.and_then(|key| seen.get(&key)) {
            found.by_symbol.insert(symbol.clone(), weights.clone());
            continue;
        }
        let mut unit = unit.clone();
        entry(&mut unit, symbol);
        unit.holdings = vec![MarkedHolding {
            symbol: symbol.clone(),
            asset_class: AssetClass::Equity,
            value_usd: Currency::new(Decimal::ONE),
        }];
        let one = project(&unit).map_err(|e| e.to_string())?;
        let mut weights = vec![];
        for (company, row) in &one.companies {
            let at = *index.entry(company.clone()).or_insert_with(|| {
                found.names.push(company.clone());
                found.names.len() - 1
            });
            if row.actual_usd.amount() != Decimal::ZERO {
                weights.push((at, row.actual_usd.amount()));
            }
            if count == 0 && row.target_usd.amount() != Decimal::ZERO {
                found.target.push((at, row.target_usd.amount() / equity));
            }
        }
        if let Some(key) = key {
            seen.insert(key, weights.clone());
        }
        found.by_symbol.insert(symbol.clone(), weights);
    }
    Ok(found)
}

/// The gain lots of directly held stocks that wait for the long-term rate, by
/// the caller's reference, and the stocks held back whole.
fn waiting(request: &Request) -> Result<(BTreeSet<usize>, Vec<HeldBack>), String> {
    let as_of = request.as_of;
    let year_end = NaiveDate::from_ymd_opt(as_of.year(), 12, 31).ok_or("as_of is out of range")?;
    let mut wait = BTreeSet::new();
    let mut stocks: BTreeMap<&str, (Vec<usize>, Option<NaiveDate>)> = BTreeMap::new();
    for lot in &request.lots {
        let direct = request
            .projection
            .book
            .direct
            .contains_key(&Symbol::new(lot.symbol.as_str()));
        if lot.bond || !direct || lot.quantity * lot.price_usd < lot.basis_usd {
            continue;
        }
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

/// One row a lot: a lot sold in two steps keeps the first step's reason.
fn merged(sales: impl Iterator<Item = Sale>) -> Vec<Sale> {
    let mut place: BTreeMap<usize, usize> = BTreeMap::new();
    let mut rows: Vec<Sale> = vec![];
    for sale in sales {
        if let Some(at) = place.get(&sale.lot) {
            rows[*at].shares += sale.shares;
            rows[*at].value_usd += sale.value_usd;
            rows[*at].gain_usd += sale.gain_usd;
        } else {
            place.insert(sale.lot, rows.len());
            rows.push(sale);
        }
    }
    rows
}

fn weight_of(weights: &Weights, company: usize) -> Decimal {
    weights
        .iter()
        .find(|(at, _)| *at == company)
        .map_or(Decimal::ZERO, |(_, w)| *w)
}

/// Whole shares that cover `dollars` at `price`, at most `available`.
fn shares_for(dollars: Decimal, price: Decimal, available: Decimal) -> Decimal {
    (dollars / price).ceil().max(Decimal::ZERO).min(available)
}

struct Run<'a> {
    request: &'a Request,
    look: &'a Look,
    held: &'a [Held<'a>],
    /// Positions in `held` of each direct stock's lots, in the order of a walk.
    direct: &'a BTreeMap<Symbol, Vec<usize>>,
    /// Positions in `held` of the lots of funds (stocks that are not held
    /// directly), in ascending order, by the funds' company weights: funds
    /// that look through to the same companies remove the same excess.
    funds: &'a BTreeMap<&'a Weights, Vec<usize>>,
    buy: &'a Weights,
    household: Decimal,
    /// Stock dollars the band asks to sell (above the band).
    need: Decimal,
    gap: Vec<Decimal>,
    /// The benchmark's weight in each company, by company index.
    target: &'a [Decimal],
    /// Stock dollars above the policy's share of the household. A company's
    /// gap plus this much of its target is its distance from the policy target.
    above_policy: Decimal,
    /// Stock dollars the three steps sold, and those sold only to raise cash.
    sold: Decimal,
    raised: Decimal,
    /// What is still unsold of `held`.
    sleeve: Sleeve,
    /// Direct stocks not yet sold as a piece.
    pieces: BTreeSet<Symbol>,
    sales: Vec<Sale>,
    unreachable: BTreeSet<usize>,
    /// Whether the benchmark fund can be bought: when not, no stock is sold
    /// to buy it.
    exchange: bool,
    /// Whether a walk ran out of lots while it still wanted one, and what it
    /// still wanted.
    ran_out: Short,
}

enum Pick {
    Lot(usize),
    Piece(Symbol, Vec<(usize, Decimal)>),
}

struct Candidate {
    key: Decimal,
    value: Decimal,
    order: usize,
    pick: Pick,
}

impl<'a> Run<'a> {
    /// Proceeds go to bonds until the band is met, then to the benchmark fund.
    fn against(&self) -> &'a Weights {
        if self.sold < self.need {
            &self.look.target
        } else {
            self.buy
        }
    }

    /// Sell `shares` whole shares of the lot at `at`, and what they bring along.
    fn sell(&mut self, at: usize, shares: Decimal, reason: Reason) -> Result<(), String> {
        for (at, shares) in self.sleeve.sell(at, shares)? {
            self.record(at, shares, reason);
        }
        Ok(())
    }

    fn record(&mut self, at: usize, shares: Decimal, reason: Reason) {
        if shares > Decimal::ZERO {
            let (look, held) = (self.look, &self.held[at]);
            let value = shares * held.price;
            for (company, weight) in &look.by_symbol[&held.symbol] {
                self.gap[*company] -= value * weight;
            }
            // Stock sold for cash leaves the household's stock, as stock sold
            // for bonds does.
            let to_bonds = if reason == Reason::Cash {
                value
            } else {
                value.min((self.need - self.sold).max(Decimal::ZERO))
            };
            for (company, weight) in &look.target {
                self.gap[*company] += to_bonds * weight;
            }
            for (company, weight) in self.buy {
                self.gap[*company] += (value - to_bonds) * weight;
            }
            if reason == Reason::Cash {
                self.raised += value;
            } else {
                self.sold += value;
            }
            self.above_policy -= to_bonds;
            self.sales.push(Sale {
                lot: held.offered.lot,
                symbol: held.symbol.as_str().into(),
                shares,
                value_usd: value,
                gain_usd: shares * held.gain_per_share,
                reason,
            });
        }
    }

    /// The cheapest unsold lots of one direct stock that cover `excess`, with
    /// their value and their gain or loss per dollar.
    fn piece(&self, symbol: &Symbol, excess: Decimal) -> (Vec<(usize, Decimal)>, Decimal, Decimal) {
        let (mut picks, mut value, mut cost) = (vec![], Decimal::ZERO, Decimal::ZERO);
        for at in &self.direct[symbol] {
            if value >= excess {
                break;
            }
            let Some(available) = self.sleeve.left(*at) else {
                continue;
            };
            let held = &self.held[*at];
            let shares = shares_for(excess - value, held.price, available);
            if shares > Decimal::ZERO {
                picks.push((*at, shares));
                value += shares * held.price;
                cost += shares * held.price * held.cost;
            }
        }
        let rate = if value > Decimal::ZERO {
            cost / value
        } else {
            Decimal::ZERO
        };
        (picks, value, rate)
    }

    /// Sales that remove excess: each fund lot, and one piece per direct stock.
    fn candidates(&self) -> Vec<Candidate> {
        let (held, look, against) = (self.held, self.look, self.against());
        let over: Vec<bool> = self.gap.iter().map(|g| *g > Decimal::ZERO).collect();
        let excess_in = |weights: &Weights| -> Decimal {
            weights
                .iter()
                .filter(|(company, _)| over[*company])
                .map(|(_, weight)| *weight)
                .sum()
        };
        let replaced = excess_in(against);
        let rate = |symbol: &Symbol| excess_in(&look.by_symbol[symbol]) - replaced;
        let floor = self.request.rebalancing_rule.min_excess_share;
        let trading = self.request.rebalancing_rule.trading_cost;
        let mut found = vec![];
        // Only the lots of a fund whose rate reaches the floor are visited. No
        // two candidates tie on the whole of `cheapest`'s order, so the order
        // they are found in does not matter.
        for (weights, lots) in self.funds {
            let removes = excess_in(weights) - replaced;
            if removes < floor {
                continue;
            }
            for at in lots {
                let Some(shares) = self.sleeve.left(*at) else {
                    continue;
                };
                let lot = &held[*at];
                found.push(Candidate {
                    key: (lot.cost + trading) / removes,
                    value: shares * lot.price,
                    order: *at,
                    pick: Pick::Lot(*at),
                });
            }
        }
        for symbol in &self.pieces {
            let Some(first) = self.direct[symbol]
                .iter()
                .find(|at| self.sleeve.left(**at).is_some())
            else {
                continue;
            };
            let company = held[*first].company.expect("pieces are direct stocks");
            let (excess, removes) = (self.gap[company], rate(symbol));
            if excess <= Decimal::ZERO || removes < floor {
                continue;
            }
            let (picks, value, cost) = self.piece(symbol, excess);
            if value > Decimal::ZERO && value >= self.request.rebalancing_rule.min_order_usd {
                found.push(Candidate {
                    key: (cost + trading) / removes,
                    value,
                    order: *first,
                    pick: Pick::Piece(symbol.clone(), picks),
                });
            }
        }
        found
    }

    fn cheapest(found: Vec<Candidate>) -> Option<Candidate> {
        found.into_iter().min_by(|a, b| {
            a.key
                .cmp(&b.key)
                .then(b.value.cmp(&a.value))
                .then(a.order.cmp(&b.order))
        })
    }

    /// Take a candidate whole, or only as much as the band still needs.
    fn take(&mut self, candidate: Candidate, whole: bool, reason: Reason) -> Result<(), String> {
        let picks = match candidate.pick {
            Pick::Lot(at) => vec![(at, self.sleeve.left(at).unwrap_or_default())],
            Pick::Piece(symbol, picks) => {
                self.pieces.remove(&symbol);
                picks
            }
        };
        for (at, offered) in picks {
            let shares = if whole {
                offered
            } else {
                shares_for(self.need - self.sold, self.held[at].price, offered)
            };
            self.sell(at, shares, reason)?;
        }
        Ok(())
    }

    /// Step 1 above the band: the cheapest excess first, then any stock lot
    /// closest to its cost.
    fn band(&mut self) -> Result<(), String> {
        while self.sold < self.need {
            if let Some(candidate) = Self::cheapest(self.candidates()) {
                let cheap = candidate.key <= self.request.rebalancing_rule.max_gain_per_excess;
                self.take(candidate, cheap && self.exchange, Reason::Band)?;
                continue;
            }
            // A sale can leave a company's excess cheap to remove, so with more
            // than one company the walk is asked again after each lot.
            let need = self.need - self.sold;
            let companies = self.look.names.len() > 1;
            let sales = self.sleeve.sell_down(need, companies)?;
            if sales.is_empty() {
                self.ran_out.wanted(need);
                break;
            }
            for (at, shares) in sales {
                self.record(at, shares, Reason::Band);
            }
        }
        Ok(())
    }

    /// Sell stock only to raise cash: down the walk to the first point whose
    /// booked cents cover the cash to keep ([`Sleeve::raise`]).
    fn raise(&mut self, need: &CashNeed) -> Result<(), String> {
        let (sales, short) = self.sleeve.raise(need)?;
        if short > 0 {
            self.ran_out.wanted(from_cents(short));
        }
        for (at, shares) in sales {
            self.record(at, shares, Reason::Cash);
        }
        Ok(())
    }

    /// Step 2: bring every company within the limit as the company review
    /// measures it, against the policy's stock share of the household. A
    /// company above is reduced by selling the lots that hold it. A company
    /// below is raised by selling what holds least of it for the benchmark fund.
    /// When that fund cannot be bought, every company outside stays outside.
    fn company_limit(&mut self) -> Result<(), String> {
        let Some(weight) = self.request.max_company_drift_weight else {
            return Ok(());
        };
        let (held, look, trading) = (
            self.held,
            self.look,
            self.request.rebalancing_rule.trading_cost,
        );
        let limit = weight * self.household;
        loop {
            let furthest = (0..self.gap.len())
                .filter(|at| !self.unreachable.contains(at))
                .map(|at| (at, self.gap[at] + self.above_policy * self.target[at]))
                .filter(|(_, off)| off.abs() > limit)
                .max_by(|a, b| a.1.abs().cmp(&b.1.abs()).then(b.0.cmp(&a.0)));
            let Some((company, off)) = furthest else {
                return Ok(());
            };
            let replaced = if self.sold < self.need {
                Decimal::ZERO
            } else {
                weight_of(self.buy, company)
            };
            let choice = (0..held.len())
                .filter(|at| self.exchange && self.sleeve.left(*at).is_some())
                .filter_map(|at| {
                    let lot = &held[at];
                    let removes = weight_of(&look.by_symbol[&lot.symbol], company) - replaced;
                    let moves = if off > Decimal::ZERO {
                        removes
                    } else {
                        -removes
                    };
                    (moves > Decimal::ZERO).then(|| ((lot.cost + trading) / moves, at, moves))
                })
                .min_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
            let Some((_, at, moves)) = choice else {
                self.unreachable.insert(company);
                continue;
            };
            let left = self.sleeve.left(at).unwrap_or_default();
            let shares = shares_for((off.abs() - limit) / moves, held[at].price, left);
            self.sell(at, shares, Reason::CompanyLimit)?;
        }
    }

    /// Step 3: excess within the price, cheapest first, for the benchmark
    /// fund: nothing when it cannot be bought.
    fn excess(&mut self) -> Result<(), String> {
        if !self.exchange {
            return Ok(());
        }
        while let Some(candidate) = Self::cheapest(self.candidates()) {
            if candidate.key > self.request.rebalancing_rule.max_gain_per_excess {
                break;
            }
            self.take(candidate, true, Reason::Excess)?;
        }
        Ok(())
    }
}

/// The bond lots the rule may sell, and what it has sold of them.
struct Bonds<'a> {
    lots: Vec<&'a Lot>,
    /// The securities that may not be sold to their last part of a share.
    kept: &'a BTreeSet<String>,
    /// What is still unsold of the lots, made the first time it is needed.
    sleeve: Option<Sleeve>,
    securities: &'a Securities<'a>,
    /// Whether a walk ran out of lots, and what it still wanted.
    ran_out: Short,
}

impl Bonds<'_> {
    /// Sell down the walk of the lots until the sales cover `wanted` dollars,
    /// for the band. Returns the dollars sold.
    fn sell(
        &mut self,
        as_of: NaiveDate,
        wanted: Decimal,
        sales: &mut Vec<Sale>,
    ) -> Result<Decimal, String> {
        let mut sold = Decimal::ZERO;
        while sold < wanted {
            let found = self.unsold(as_of)?.sell_down(wanted - sold, false)?;
            if found.is_empty() {
                self.ran_out.wanted(wanted - sold);
                break;
            }
            sold += self.record(found, Reason::Band, sales);
        }
        Ok(sold)
    }

    /// Sell down the walk of the lots to the first point whose booked cents
    /// cover the cash to keep ([`Sleeve::raise`]). Returns the cents missing.
    fn raise(
        &mut self,
        as_of: NaiveDate,
        need: &CashNeed,
        sales: &mut Vec<Sale>,
    ) -> Result<u64, String> {
        let (found, short) = self.unsold(as_of)?.raise(need)?;
        if short > 0 {
            self.ran_out.wanted(from_cents(short));
        }
        self.record(found, Reason::Cash, sales);
        Ok(short)
    }

    fn unsold(&mut self, as_of: NaiveDate) -> Result<&mut Sleeve, String> {
        Ok(match &mut self.sleeve {
            Some(sleeve) => sleeve,
            none => {
                let lots = self.lots.iter().copied();
                none.insert(Sleeve::new(lots, self.securities, self.kept, as_of)?)
            }
        })
    }

    /// Add what a walk found to `sales`. Returns the dollars sold.
    fn record(&self, found: walk::Sales, reason: Reason, sales: &mut Vec<Sale>) -> Decimal {
        let mut sold = Decimal::ZERO;
        for (at, shares) in found {
            let lot = self.lots[at];
            let value = shares * lot.price_usd;
            sold += value;
            sales.push(Sale {
                lot: lot.lot,
                symbol: lot.symbol.clone(),
                shares,
                value_usd: value,
                gain_usd: value - lot.basis_usd * shares / lot.quantity,
                reason,
            });
        }
        sold
    }
}

fn validate(request: &Request) -> Result<(), String> {
    require(request.schema_version == 1, "unsupported schema")?;
    require(
        (1..=9999).contains(&request.as_of.year()),
        "as_of is outside years 1 to 9999",
    )?;
    let section = &request.rebalancing_rule;
    section.check()?;
    let mandate = &request.projection;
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
    require(
        request
            .max_company_drift_weight
            .is_none_or(|w| w > Decimal::ZERO && w <= Decimal::ONE),
        "the company limit is out of range",
    )?;
    for quote in [&request.stock_buy, &request.bond_buy] {
        require(
            quote.mark > Decimal::ZERO,
            "a purchase needs a positive mark",
        )?;
    }
    validate_sheltered(request)?;
    let mut seen = BTreeSet::new();
    let mut prices: BTreeMap<&str, Decimal> = BTreeMap::new();
    for lot in &request.lots {
        require(
            !lot.symbol.is_empty()
                && lot.quantity > Decimal::ZERO
                && lot.price_usd >= Decimal::ZERO
                && lot.basis_usd >= Decimal::ZERO
                && (1..=9999).contains(&lot.holding_started.year())
                && seen.insert(lot.lot),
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
    let holdings = &request.projection.holdings;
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

/// An account's row of the sheltered plan: its place in `request.sheltered`,
/// its trades in cents (stock and bond fund, signed) and the cash it invests.
type PlanRow = (usize, [i64; 2], u64);

/// The sheltered step's plan.
#[derive(Default)]
pub(crate) struct ShelteredPlan {
    /// The row of each account the plan changes.
    rows: Vec<PlanRow>,
    /// Every account of `request.sheltered` as the plan leaves it.
    accounts: Vec<choice::Sheltered>,
    /// The stock cents the accounts' cash bought.
    stock_bought: u64,
    /// The cents of stock the band, reading the household after those
    /// purchases, asks to sell and to buy, and how many the exchanges move.
    shift: (u64, u64),
    exchanged: u64,
    /// The purchases the plan leaves out because the fund is barred: the
    /// account's place, and 0 for its stock fund or 1 for its bond fund.
    left_out: Vec<(usize, usize)>,
}

impl ShelteredPlan {
    /// The stock cents the plan moves in all: into stock when positive.
    fn moved(&self) -> Result<i64, String> {
        let signed = |cents: u64| i64::try_from(cents).map_err(|_| RANGE);
        let exchanged = signed(self.exchanged)?;
        let exchanged = if self.shift.0 > 0 {
            -exchanged
        } else {
            exchanged
        };
        Ok(signed(self.stock_bought)?
            .checked_add(exchanged)
            .ok_or(RANGE)?)
    }
}

fn signed(cents: i64) -> Decimal {
    Decimal::new(cents, 2).normalize()
}

/// The sheltered step when no fund is barred.
#[cfg(test)]
pub(crate) fn sheltered_plan(request: &Request) -> Result<ShelteredPlan, String> {
    plan_with(request, &vec![[true; 2]; request.sheltered.len()])
}

/// The gate over a request whose sheltered accounts do `plan`.
#[cfg(test)]
pub(crate) fn screen_of(request: &Request, plan: &ShelteredPlan) -> Screen {
    let mut screen = Screen::new(request);
    let _ = screen.buys(request, plan);
    screen
}

/// The sheltered step, given whether each account's stock fund and bond fund
/// may be bought: in a review, or with `invest_cash`, the accounts invest
/// their cash (the proved `choice::invest`); then, in a review, those the
/// section's order names exchange toward the band's shift (the proved
/// `choice::exchange`), which the band reads after those purchases.
fn plan_with(request: &Request, open: &[[bool; 2]]) -> Result<ShelteredPlan, String> {
    let section = &request.rebalancing_rule;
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
    let mut plan = ShelteredPlan {
        rows: vec![],
        accounts,
        stock_bought: 0,
        shift: (0, 0),
        exchanged: 0,
        left_out: vec![],
    };
    if !request.review && !section.invest_cash {
        return Ok(plan);
    }
    let accounts = &plan.accounts;
    let (household, stock, _) = totals(&request.projection);
    let (household, stock) = (cents(household)?, cents(stock)?);
    let (bought, after) = if accounts.is_empty() {
        (vec![], stock)
    } else {
        choice::invest(accounts, household, stock, millionths(section.target)?).ok_or(RANGE)?
    };
    if request.review {
        plan.shift = section.band.trade(household, after).ok_or(MILLIONTHS)?;
    }
    let (sell, buy) = plan.shift;
    let sells = sell > 0;
    let (shift, order) = if sells {
        (sell, &section.sheltered.sell_stock_order)
    } else {
        (buy, &section.sheltered.buy_stock_order)
    };
    let place = |name: &String| request.sheltered.iter().position(|a| a.name == *name);
    let order: Vec<usize> = (order.iter().map(place).collect::<Option<_>>())
        .ok_or("a sheltered order names an account the request does not state")?;
    let (given, left) = choice::exchange(accounts, &bought, &order, sells, shift).ok_or(RANGE)?;
    plan.stock_bought = after - stock;
    plan.exchanged = shift - left;

    for (at, (account, (stock, bonds))) in accounts.iter().zip(&bought).enumerate() {
        if stock + bonds < account.cash {
            let barred = [(0, account.buys_stock), (1, account.buys_bonds)];
            let barred = barred.into_iter().filter(|(_, open)| !open);
            plan.left_out.extend(barred.map(|(fund, _)| (at, fund)));
        }
    }
    let mut moved = 0;
    let mut exchanges = vec![0; accounts.len()];
    for (at, given) in order.into_iter().zip(given) {
        let account = &accounts[at];
        let (open, held) = if sells {
            (account.buys_bonds, account.stock + bought[at].0)
        } else {
            (account.buys_stock, account.bond + bought[at].1)
        };
        if !open && held > 0 && moved < shift {
            plan.left_out.push((at, usize::from(sells)));
        }
        moved += given;
        let given = i64::try_from(given).map_err(|_| RANGE)?;
        exchanges[at] = if sells { -given } else { given };
    }
    for (at, ((stock, bonds), exchange)) in bought.into_iter().zip(exchanges).enumerate() {
        let part = |cents: u64| i64::try_from(cents).map_err(|_| RANGE);
        let row = [
            part(stock)?.checked_add(exchange).ok_or(RANGE)?,
            part(bonds)?.checked_sub(exchange).ok_or(RANGE)?,
        ];
        if row == [0, 0] {
            continue;
        }
        plan.rows.push((at, row, stock + bonds));
        let account = &mut plan.accounts[at];
        account.cash -= stock + bonds;
        account.stock = account.stock.checked_add_signed(row[0]).ok_or(RANGE)?;
        account.bond = account.bond.checked_add_signed(row[1]).ok_or(RANGE)?;
    }
    Ok(plan)
}

/// A share of the household in whole millionths.
fn millionths(share: Decimal) -> Result<u32, &'static str> {
    exact_units(share, 6)
        .and_then(|units| u32::try_from(units).ok())
        .ok_or(MILLIONTHS)
}

/// The rate of US dollars against themselves.
pub(crate) const US_RATE: u64 = books::postings::RATE as u64;

/// The decimal places of the proved postings' rate unit: `postings::RATE` is
/// one in units of 10^-12.
const RATE_PLACES: u32 = 12;

/// The highest withholding rate, 99 percent, in the proved postings' rate
/// unit. `postings::gross_for` steps a cent at a time from its first estimate,
/// and the steps grow as the rate nears one (about half a cent over one less
/// the rate), so a rate nearer one could hold the rule for hours.
const MOST_WITHHELD: u64 = 990_000_000_000;

/// A sheltered account's withholding rate in the proved postings' rate unit,
/// or why it cannot be used.
fn withholding(account: &ShelteredAccount) -> Result<u64, String> {
    exact_units(account.withholding_rate, RATE_PLACES)
        .filter(|rate| *rate <= MOST_WITHHELD)
        .ok_or_else(|| {
            "a sheltered account's withholding rate is not from 0 to 0.99 in whole \
             trillionths"
                .into()
        })
}

/// The places in `request.sheltered` of the accounts the cash order names
/// before the taxable account, and of those it names after it.
fn cash_turns(request: &Request) -> (Vec<usize>, Vec<usize>) {
    let (mut first, mut last, mut past) = (vec![], vec![], false);
    for name in &request.rebalancing_rule.cash_order {
        if name == TAXABLE {
            past = true;
        } else if let Some(at) = request.sheltered.iter().position(|a| a.name == *name) {
            if past { &mut last } else { &mut first }.push(at);
        }
    }
    (first, last)
}

/// A sheltered account's turn in the cash order, in cents: its place in
/// `request.sheltered`; what it gives from its cash, from selling its bond
/// fund and from selling its stock fund; and the gross withdrawal and its net.
struct Turn {
    at: usize,
    from: [u64; 3],
    gross: u64,
    net: u64,
}

/// The turns of the sheltered accounts at `places`, in order, on what the
/// sheltered step left in each: the proved `choice::turns`, but for the turns
/// that give nothing. `still` is left at what they could not give.
fn turns(plan: &ShelteredPlan, places: &[usize], still: &mut u64) -> Result<Vec<Turn>, String> {
    let accounts: Vec<_> = places.iter().map(|at| plan.accounts[*at]).collect();
    let (gives, short) = choice::turns(&accounts, *still).ok_or(RANGE)?;
    *still = short;
    let turn = |(at, turn): (&usize, choice::Turn)| Turn {
        at: *at,
        from: [turn.cash, turn.bond, turn.stock],
        gross: turn.cash + turn.bond + turn.stock,
        net: turn.net,
    };
    let found = places.iter().zip(gives).map(turn);
    Ok(found.filter(|turn| turn.gross > 0).collect())
}

/// The cash to keep: the section's reserve and what the household needs on
/// hand beyond it.
fn cash_to_keep(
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
fn can_buy(
    section: &RebalancingRule,
    cash_usd: Decimal,
    cash_needed_usd: Decimal,
    review: bool,
) -> bool {
    review
        || (section.invest_cash
            && cash_to_keep(section, cash_needed_usd).is_ok_and(|keep| cash_usd > keep))
}

/// The charge in cents on one order that sells `shares` shares of one fund
/// worth `value_usd` at the mark, under `section` at the run's price level:
/// the broker's commission, which the rule's sale rows for that order bear
/// together, and its spread allowance.
pub fn sale_charge(
    section: &RebalancingRule,
    shares: Decimal,
    value_usd: Decimal,
) -> Result<u64, String> {
    Ok(cash_rows::order_charge(
        &schedule(section),
        shares,
        value_usd,
    )?)
}

/// The broker's charges the section states.
pub(crate) fn schedule(section: &RebalancingRule) -> Schedule {
    Schedule {
        min_commission: section.fees.min_commission,
        commission_per_share: section.fees.commission_per_share,
        spread_rate: section.fees.spread_rate,
    }
}

/// Whether a run on these facts can trade nothing, checked without the lots or
/// the look-through: it has nothing to pay and no cash to invest. It is not a
/// review, its cash is at least the cash to keep, and under `invest_cash` it
/// has no cash beyond it and no sheltered account holds cash
/// (`sheltered_cash_usd` is theirs in all). Then `propose` on a request with
/// the same section, cash, cash needed, sheltered cash and `review` sells
/// nothing, buys nothing and exchanges nothing: a run that is not a review
/// runs no exchange and no band, company limit or excess step, sells only when
/// its cash is below the cash to keep, and buys only with cash `invest_cash`
/// spends.
///
/// It does not check the request: one `propose` refuses is not made valid by
/// being idle. False is not a promise of a trade.
pub fn idle(
    section: &RebalancingRule,
    cash_usd: Decimal,
    cash_needed_usd: Decimal,
    sheltered_cash_usd: Decimal,
    review: bool,
) -> bool {
    !can_buy(section, cash_usd, cash_needed_usd, review)
        && (!section.invest_cash || sheltered_cash_usd <= Decimal::ZERO)
        && cash_to_keep(section, cash_needed_usd).is_ok_and(|keep| cash_usd >= keep)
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
    /// Each offered lot as the loss check reads it, by the caller's reference.
    lots: BTreeMap<usize, HeldLot>,
}

impl Screen {
    /// The facts of the gate, before what the run can buy is known (`buys`).
    pub(crate) fn new(request: &Request) -> Self {
        let section = &request.rebalancing_rule;
        let mut index = Index::default();
        let funds = [
            (&section.stock_fund, &request.stock_buy),
            (&section.bond_fund, &request.bond_buy),
        ]
        .map(|(symbol, quote)| index.bought(symbol, quote.pool.as_deref()));
        // A sheltered purchase joins no Canadian pool.
        let accounts = (request.sheltered.iter())
            .map(|a| [&a.stock, &a.bond].map(|fund| index.bought(&fund.symbol, None)))
            .collect();
        let related = index.related(&section.replacements);
        let purchases = Purchases::new(
            &mut index,
            request.non_tradable.iter(),
            &request.recent_losses,
            &related,
            request.as_of,
        );
        let lots: BTreeMap<usize, HeldLot> = request
            .lots
            .iter()
            .map(|lot| {
                let held = index.lot(&lot.symbol, lot.pool.as_deref(), lot.acquired);
                (lot.lot, held)
            })
            .collect();
        let mut others: Vec<HeldLot> = request
            .other_acquisitions
            .iter()
            .map(|other| index.lot(&other.symbol, other.pool.as_deref(), other.acquired))
            .collect();
        for account in &request.sheltered {
            let last = &account.last_bought;
            for (position, day) in [(&account.stock, last.stock), (&account.bond, last.bond)] {
                if let Some(day) = day {
                    others.push(index.lot(&position.symbol, None, day));
                }
            }
        }
        let losses = Losses::new(request.as_of, lots.values().copied().chain(others), related);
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
    /// but for a recent loss, with the first day each may be bought; no trade
    /// when a fund it can buy is not tradable, and a fault when one is bought
    /// twice. A run that can buy nothing is not refused.
    pub(crate) fn buys(
        &mut self,
        request: &Request,
        plan: &ShelteredPlan,
    ) -> Result<Result<Vec<Barred>, NoTrade>, String> {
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
        for (at, row, _) in &plan.rows {
            for fund in [0, 1] {
                if row[fund] > 0 {
                    once(&mut bought, sheltered(*at, fund));
                }
            }
        }
        let mut wanted = vec![];
        if can_buy(
            section,
            request.cash_usd,
            request.cash_needed_usd,
            request.review,
        ) {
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
        let name = |buying: &Buying| match &buying.account {
            None => buying.symbol.clone(),
            Some(account) => format!("{} in {account}", buying.symbol),
        };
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
                    return Ok(Err(NoTrade::NotTradable {
                        fund: buying.symbol,
                        account: buying.account,
                    }));
                }
            }
        }
        self.buyable = buyable;
        let securities: Vec<usize> = self.buyable.iter().map(|b| b.bought.security).collect();
        let (reason, at) = self.purchases.refused(&securities);
        if reason != 0 {
            let buying = self
                .buyable
                .get(at)
                .ok_or("the purchase check refused a fund that does not exist")?;
            return Err(format!("{} is both funds the rule buys", name(buying)));
        }
        Ok(Ok(barred))
    }

    /// The offered lots, by the caller's reference, the gate holds back: those
    /// some sale of which could be at a loss, in US dollars or in Canadian
    /// (`could_lose`), and whose sale at that loss the loss check refuses beside
    /// either fund this run can buy, a fund the sheltered step buys, or an
    /// acquisition near the order. The smallest sale of each bears the whole
    /// minimum commission of its order when sold `alone`, else none of it. It
    /// reads the book, the day and the settings, never a basket.
    pub(crate) fn held_back(
        &self,
        request: &Request,
        alone: bool,
    ) -> Result<BTreeSet<usize>, String> {
        let charges = schedule(&request.rebalancing_rule).charges()?;
        let buys: Vec<Bought> = self.buyable.iter().map(|b| b.bought).collect();
        let mut holds_back = self.losses.holds_back(&buys);
        let mut held = BTreeSet::new();
        for lot in &request.lots {
            let lost = could_lose(lot, &charges, alone.then_some(1));
            if holds_back(self.lots[&lot.lot], lost) {
                held.insert(lot.lot);
            }
        }
        Ok(held)
    }

    /// What the finished basket buys, with the sheltered step's purchases
    /// beside its own: as the checks read each, and its symbol.
    fn bought<'s>(
        &'s self,
        request: &Request,
        buys: &'s [Purchase],
    ) -> (Vec<Bought>, Vec<&'s str>) {
        let stock_fund = &request.rebalancing_rule.stock_fund;
        let mut bought: Vec<Bought> = buys
            .iter()
            .map(|buy| self.funds[usize::from(buy.symbol != *stock_fund)])
            .collect();
        let mut names: Vec<&str> = buys.iter().map(|buy| buy.symbol.as_str()).collect();
        for buying in &self.sheltered {
            if bought.iter().all(|b| b.security != buying.bought.security) {
                bought.push(buying.bought);
                names.push(&buying.symbol);
            }
        }
        (bought, names)
    }

    /// Why the loss check refuses the finished basket beside what it and the
    /// sheltered step buy, if it does. A sale is told to it as a loss when it
    /// could be one (`could_lose`), its lot's smallest sale bearing its part of
    /// the order's minimum commission, or all of it when the basket was chosen
    /// so (`alone`): the check then never refuses it (`never_refused` in
    /// `OneBasketHoldBack.lean`). A sale that is a loss on the rule's own cents
    /// (its gross and commission as the books post them, and its share of the
    /// lot's cost) is told as one too: that guards the decimals around the
    /// proved integers. Notes in the basket which securities could lose.
    fn refuses(
        &self,
        request: &Request,
        basket: &mut Basket,
        rows: &[cash::SaleRow],
        alone: bool,
    ) -> Result<Option<String>, String> {
        let charges = schedule(&request.rebalancing_rule).charges()?;
        let offered: BTreeMap<usize, &Lot> =
            request.lots.iter().map(|lot| (lot.lot, lot)).collect();
        let mut orders: BTreeMap<&str, u64> = BTreeMap::new();
        for sale in &basket.sells {
            *orders.entry(&sale.symbol).or_default() += shares(sale.shares)?;
        }
        let mut sales = Vec::with_capacity(rows.len());
        for (sale, row) in basket.sells.iter().zip(rows) {
            let lot = offered[&sale.lot];
            let pieces = if alone {
                1
            } else {
                let smallest = shares(cash_rows::smallest(lot.quantity)).unwrap_or(0);
                orders[sale.symbol.as_str()]
                    .checked_div(smallest)
                    .unwrap_or(0)
            };
            let [us, canadian] = could_lose(lot, &charges, Some(pieces));
            let cost = cents(lot.basis_usd * sale.shares / lot.quantity)?;
            let lost = [us || row.gross < row.commission + cost, canadian];
            let seen = basket.could_lose.entry(sale.symbol.clone()).or_default();
            *seen = [seen[0] || lost[0], seen[1] || lost[1]];
            sales.push((self.lots[&sale.lot], gate::lost(lost)));
        }
        let (bought, _) = self.bought(request, &basket.buys);
        let (reason, at) = self.losses.refused(&sales, &bought);
        if reason == 0 {
            return Ok(None);
        }
        let sale =
            (basket.sells.get(at)).ok_or("the loss check refused a sale that does not exist")?;
        Ok(Some(format!(
            "no basket: the loss check refuses the sale of lot {} of {} at a loss beside {}",
            sale.lot,
            sale.symbol,
            if reason == 2 {
                "a purchase that replaces it"
            } else {
                "a lot acquired near the order"
            }
        )))
    }

    /// The finished basket passes the purchase check of what it buys, with the
    /// sheltered step's purchases beside its own; else why not.
    fn purchases_pass(&self, request: &Request, buys: &[Purchase]) -> Result<(), String> {
        let (bought, names) = self.bought(request, buys);
        let securities: Vec<usize> = bought.iter().map(|fund| fund.security).collect();
        let (reason, at) = self.purchases.refused(&securities);
        if reason != 0 {
            let symbol = names
                .get(at)
                .ok_or("the purchase check refused a purchase that does not exist")?;
            return Err(format!("no basket: the purchase check refuses {symbol}"));
        }
        Ok(())
    }
}

/// Whether some sale of `lot` could be at a loss, in US dollars and in Canadian,
/// its smallest one of `pieces` such in its order (`cash_rows::could_lose`):
/// against its own cost, and against what the request states it needs.
fn could_lose(lot: &Lot, charges: &cash::Charges, pieces: Option<u64>) -> [bool; 2] {
    let own = cash_rows::needs([lot.quantity, lot.basis_usd], US_RATE, 1);
    let needs = [own.max(lot.us_needs), lot.canadian_needs];
    cash_rows::could_lose(charges, [lot.quantity, lot.price_usd], pieces, needs)
}

/// The basket of a caller to whom a reason not to trade is an error too: the
/// real account, which asked for a trade.
pub fn propose(request: Request) -> Result<Basket, String> {
    decide(request).map(|(basket, _)| basket)
}

/// The basket, and every offered lot the gate held back, by the caller's
/// reference.
pub(crate) fn decide(request: Request) -> Result<(Basket, BTreeSet<usize>), String> {
    answer(request)?.basket()
}

/// The rule's answer: `propose`'s basket with the offered lots the gate held
/// back, or the reason it trades nothing. An error is a fault, never a month
/// without a trade.
pub fn answer(mut request: Request) -> Result<Answer, String> {
    validate(&request)?;
    let (plan, screen, barred) = match gated(&request)? {
        Ok(gated) => gated,
        Err(reason) => return Ok(Answer::NoTrade(reason)),
    };
    // A security with a lot that is not offered, that is worth nothing or that
    // the gate holds back is never exited. The gate has read the lots worth
    // nothing: they are acquisitions too.
    let mut kept = unoffered(&request);
    let worthless = (request.lots.iter().filter(|lot| walk::worthless(lot)))
        .map(|lot| lot.lot)
        .collect();
    hold_back(&mut request.lots, &worthless, &mut kept);
    let mut chosen = |alone| attempt(&mut request, &plan, &screen, &barred, &kept, alone);
    let first = match chosen(false)? {
        Ok(answer) => return Ok(answer),
        Err((refused, _)) => refused,
    };
    let mut answer = chosen(true)?.map_err(|(_, why)| why)?;
    if let Answer::Basket(basket, _) = &mut answer {
        basket.exhausted = basket.exhausted.or(first.exhausted);
        basket.first_choice = first.sells.iter().map(|sale| sale.lot).collect();
    }
    Ok(answer)
}

/// The answer with the lots the gate holds back, each asked about `alone` or
/// not (`Screen::held_back`), or the basket the loss check refuses and why. A
/// refused choice leaves the request as it was.
#[allow(clippy::type_complexity)]
fn attempt(
    request: &mut Request,
    plan: &ShelteredPlan,
    screen: &Screen,
    barred: &[Barred],
    kept: &BTreeSet<String>,
    alone: bool,
) -> Result<Result<Answer, (Box<Basket>, String)>, String> {
    let held = screen.held_back(request, alone)?;
    let mut kept = kept.clone();
    let back = hold_back(&mut request.lots, &held, &mut kept);
    let (mut basket, rows) = match choose(request, plan, screen, barred, &kept)? {
        Ok(chosen) => chosen,
        Err(reason) => return Ok(Ok(Answer::NoTrade(reason))),
    };
    let Some(why) = screen.refuses(request, &mut basket, &rows, alone)? else {
        return Ok(Ok(Answer::Basket(basket, held)));
    };
    for (at, lot) in back {
        request.lots.insert(at, lot);
    }
    Ok(Err((basket, why)))
}

/// The securities of the account's lots that are not offered: those of its
/// other acquisitions.
fn unoffered(request: &Request) -> BTreeSet<String> {
    (request.other_acquisitions.iter())
        .map(|acquisition| acquisition.symbol.clone())
        .collect()
}

/// Leave out of `lots` those in `back`, and note their securities in `kept`.
/// Returns them, each with its place.
fn hold_back(
    lots: &mut Vec<Lot>,
    back: &BTreeSet<usize>,
    kept: &mut BTreeSet<String>,
) -> Vec<(usize, Lot)> {
    let mut out = vec![];
    for (at, lot) in std::mem::take(lots).into_iter().enumerate() {
        if back.contains(&lot.lot) {
            kept.insert(lot.symbol.clone());
            out.push((at, lot));
        } else {
            lots.push(lot);
        }
    }
    out
}

/// The sheltered accounts' plan, the loss check's screen and the funds it bars.
pub(crate) type Gated = (ShelteredPlan, Screen, Vec<Barred>);

/// The sheltered plan, the gate over it, and the funds the gate bars today.
/// The sheltered plan does not depend on the taxable lots, so the gate knows
/// every sheltered purchase before it screens them.
pub(crate) fn gated(request: &Request) -> Result<Result<Gated, NoTrade>, String> {
    let mut screen = Screen::new(request);
    let plan = plan_with(request, &screen.open())?;
    Ok((screen.buys(request, &plan)?).map(|barred| (plan, screen, barred)))
}

/// The basket of the lots `request` offers, with the `barred` funds left
/// unbought and the securities in `kept` never exited, and its sale rows; or why
/// nothing is traded.
#[allow(clippy::type_complexity)]
fn choose(
    request: &Request,
    plan: &ShelteredPlan,
    screen: &Screen,
    barred: &[Barred],
    kept: &BTreeSet<String>,
) -> Result<Result<(Box<Basket>, Vec<cash::SaleRow>), NoTrade>, String> {
    let (household, stock, stock_held) = totals(&request.projection);
    if household <= Decimal::ZERO {
        return Ok(Err(NoTrade::HoldsNothing));
    }
    let buy_symbol = Symbol::new(request.rebalancing_rule.stock_fund.as_str());
    let mut symbols: BTreeSet<Symbol> = stock_held.keys().cloned().collect();
    symbols.insert(buy_symbol.clone());
    for (at, _, _) in &plan.rows {
        symbols.insert(Symbol::new(request.sheltered[*at].stock.symbol.as_str()));
    }
    for lot in request.lots.iter().filter(|lot| !lot.bond) {
        symbols.insert(Symbol::new(lot.symbol.as_str()));
    }
    let look = look(&request.projection, &symbols)?;
    let buy = &look.by_symbol[&buy_symbol];
    require(!buy.is_empty(), "the stock purchase has no look-through")?;

    let mut gap = vec![Decimal::ZERO; look.names.len()];
    for (symbol, value) in &stock_held {
        for (company, weight) in &look.by_symbol[symbol] {
            gap[*company] += value * weight;
        }
    }
    for (company, weight) in &look.target {
        gap[*company] -= stock * weight;
    }
    let drift_before = drift(&gap);
    let largest_before = largest(&gap, &look.names);
    // The sheltered exchanges move each company by its weight in the account's
    // stock fund, and the household's stock by what they move. Each account's
    // trades are kept in cents (stock, bonds, cash) by its place.
    let mut traded: Vec<(usize, [i64; 3])> = vec![];
    for (at, row, cash) in &plan.rows {
        let account = &request.sheltered[*at];
        let moved = signed(row[0]);
        for (company, weight) in &look.by_symbol[&Symbol::new(account.stock.symbol.as_str())] {
            gap[*company] += moved * weight;
        }
        for (company, weight) in &look.target {
            gap[*company] -= moved * weight;
        }
        let cash = i64::try_from(*cash).map_err(|_| RANGE)?;
        traded.push((*at, [row[0], row[1], -cash]));
    }
    // What the sheltered step bought of stock: the exchanges toward the shift
    // and the accounts' cash.
    let sheltered = signed(plan.moved()?);
    // Stock a turn of the cash order sells leaves the household's stock.
    let sell_sheltered_stock = |gap: &mut [Decimal], turn: &Turn| {
        let value = from_cents(turn.from[2]);
        let symbol = Symbol::new(request.sheltered[turn.at].stock.symbol.as_str());
        for (company, weight) in &look.by_symbol[&symbol] {
            gap[*company] -= value * weight;
        }
        for (company, weight) in &look.target {
            gap[*company] += value * weight;
        }
    };

    // The cash order. When the taxable account opens short of the cash to
    // keep, the accounts named before it give first, for all it is short of;
    // its own turn below raises what they leave missing; the accounts named
    // after it give what is still missing after that.
    let section = &request.rebalancing_rule;
    let keep = cash_to_keep(section, request.cash_needed_usd)?;
    let (first, last) = cash_turns(request);
    let opened = Opening::new(request.cash_usd, keep)?;
    let mut still = if request.cash_usd < keep {
        opened.reserve_ceiling.saturating_sub(opened.opening)
    } else {
        0
    };
    let mut drawn = turns(plan, &first, &mut still)?;
    let mut stock_drawn = 0u64;
    for turn in &drawn {
        sell_sheltered_stock(&mut gap, turn);
        stock_drawn += turn.from[2];
    }
    let net_first: u64 = drawn.iter().map(|turn| turn.net).sum();
    // The taxable account's turn keeps what they left of the cash to keep.
    // What is withdrawn counts only toward the cash to keep and pays for no
    // purchase: an account that opens short has no spare cash, and its
    // purchases are paid only with what its sales raise beyond what it keeps.
    let keep = if net_first > 0 {
        keep - from_cents(net_first)
    } else {
        keep
    };

    // The cash to keep, and the spare cash beyond it in whole cents. Spare
    // cash is invested only when the section says so.
    let thresholds = Opening::new(request.cash_usd, keep)?;
    let short_of_keep = request.cash_usd < keep;
    let spare = if section.invest_cash {
        thresholds.opening.saturating_sub(thresholds.protected())
    } else {
        0
    };

    // The household, and its stock with what the sheltered accounts' cash
    // bought, in whole cents: the band asked for its shift on these.
    let household_cents = cents(household)?;
    let stock_cents = cents(stock)?.checked_add(plan.stock_bought).ok_or(RANGE)?;
    // The taxable steps act on what the sheltered exchanges leave of the
    // shift, which has the shift's sign and is no larger. Below the band
    // they buy the benchmark fund, with spare cash before any bond lot is
    // sold, and nothing when it is barred.
    let can = |fund: &String| barred.iter().all(|b| b.symbol != *fund);
    let (buy_stock_fund, buy_bond_fund) = (can(&section.stock_fund), can(&section.bond_fund));
    let asked = choice::asked(plan.shift, plan.exchanged, spare, buy_stock_fund)
        .ok_or("the sheltered accounts moved more than the band's shift")?;
    let from_cash = asked.cash;
    let (need, short) = (from_cents(asked.stock), from_cents(asked.bonds));

    // Step 1 below the band: bonds closest to their cost pay for the benchmark fund.
    // The orders of a run are numbered by security, over both sleeves.
    let mut securities = Securities::new();
    for lot in &request.lots {
        let next = securities.len();
        securities.entry(lot.symbol.as_str()).or_insert(next);
    }
    let mut bond_sales = vec![];
    let mut bonds = Bonds {
        lots: request.lots.iter().filter(|lot| lot.bond).collect(),
        kept,
        sleeve: None,
        securities: &securities,
        ran_out: Short::default(),
    };
    let bonds_sold = bonds.sell(request.as_of, short, &mut bond_sales)?;
    let into_stock = bonds_sold + from_cents(from_cash);
    for (company, weight) in buy {
        gap[*company] += into_stock * weight;
    }
    for (company, weight) in &look.target {
        gap[*company] -= into_stock * weight;
    }

    let (wait, held_back) = waiting(request)?;
    // A security with a lot that waits for the long-term rate is never exited.
    let mut kept = kept.clone();
    kept.extend(
        request
            .lots
            .iter()
            .filter(|lot| wait.contains(&lot.lot))
            .map(|lot| lot.symbol.clone()),
    );
    let kept = &kept;
    // The stock lots the steps may sell. A run that is not a review reads
    // them only when the bond lots cannot raise the cash to keep, so it
    // figures them only then.
    let stock_lots = OnceCell::new();
    let figure = || -> Vec<Held> {
        request
            .lots
            .iter()
            .filter(|lot| !lot.bond && !wait.contains(&lot.lot))
            .map(|lot| {
                let symbol = Symbol::new(lot.symbol.as_str());
                let gain_per_share = lot.price_usd - lot.basis_usd / lot.quantity;
                let company = request
                    .projection
                    .book
                    .direct
                    .get(&symbol)
                    .and_then(|_| look.by_symbol[&symbol].first().map(|(at, _)| *at));
                Held {
                    offered: lot,
                    price: lot.price_usd,
                    gain_per_share,
                    cost: gain_per_share.abs() / lot.price_usd,
                    company,
                    symbol,
                }
            })
            .collect()
    };
    let held: &[Held] = if request.review {
        stock_lots.get_or_init(figure)
    } else {
        &[]
    };

    let sleeve_of = |held: &[Held]| {
        let lots = held.iter().map(|lot| lot.offered);
        Sleeve::new(lots, &securities, kept, request.as_of)
    };
    let sleeve = sleeve_of(held)?;
    let mut direct: BTreeMap<Symbol, Vec<usize>> = BTreeMap::new();
    for at in sleeve.order() {
        let lot = &held[*at];
        if lot.company.is_some() {
            direct.entry(lot.symbol.clone()).or_default().push(*at);
        }
    }
    let mut funds: BTreeMap<&Weights, Vec<usize>> = BTreeMap::new();
    for (at, lot) in held.iter().enumerate() {
        if lot.company.is_none() {
            funds
                .entry(&look.by_symbol[&lot.symbol])
                .or_default()
                .push(at);
        }
    }

    let mut target = vec![Decimal::ZERO; look.names.len()];
    for (company, weight) in &look.target {
        target[*company] = *weight;
    }
    let equity = request.projection.allocation.equity.value();
    let mut skipped: BTreeSet<Symbol> = BTreeSet::new();
    let mut run = loop {
        let mut sleeve = sleeve.clone();
        for (at, lot) in held.iter().enumerate() {
            if skipped.contains(&lot.symbol) {
                sleeve.offer(at, false);
            }
        }
        let mut run = Run {
            request,
            look: &look,
            held,
            direct: &direct,
            funds: &funds,
            buy,
            household,
            need,
            gap: gap.clone(),
            target: &target,
            above_policy: stock + sheltered + into_stock
                - from_cents(stock_drawn)
                - equity * household,
            sold: Decimal::ZERO,
            raised: Decimal::ZERO,
            sleeve,
            pieces: held
                .iter()
                .filter(|lot| lot.company.is_some() && !skipped.contains(&lot.symbol))
                .map(|lot| lot.symbol.clone())
                .collect(),
            sales: vec![],
            unreachable: BTreeSet::new(),
            exchange: buy_stock_fund,
            ran_out: Short::default(),
        };
        if !request.review {
            break run;
        }
        run.band()?;
        run.company_limit()?;
        run.excess()?;
        // Selling excess for the benchmark fund moves every company a little:
        // look again so that none is left outside the limit.
        run.company_limit()?;
        // An excess sale below the minimum is not worth an order: leave the
        // symbol out and build again. Band and limit sales are never dropped.
        let mut totals: BTreeMap<&str, (Decimal, bool)> = BTreeMap::new();
        for sale in &run.sales {
            let entry = totals
                .entry(sale.symbol.as_str())
                .or_insert((Decimal::ZERO, true));
            entry.0 += sale.value_usd;
            entry.1 &= sale.reason == Reason::Excess;
        }
        let small: Vec<Symbol> = totals
            .iter()
            .filter(|(_, (value, excess_only))| {
                *excess_only && *value < request.rebalancing_rule.min_order_usd
            })
            .map(|(symbol, _)| Symbol::new(*symbol))
            .collect();
        if small.is_empty() {
            break run;
        }
        skipped.extend(small);
    };

    let stock_sold = run.sold;
    let lots: BTreeMap<usize, &Lot> = request.lots.iter().map(|lot| (lot.lot, lot)).collect();
    let schedule = Schedule {
        min_commission: section.fees.min_commission,
        commission_per_share: section.fees.commission_per_share,
        spread_rate: section.fees.spread_rate,
    };
    let charges = schedule.charges()?;
    // The basket's sales, one row a lot, and the whole-cent rows the verifier
    // will book for them.
    let booked = |sales: Vec<Sale>| -> Result<(Vec<Sale>, cash_rows::SaleBook), String> {
        let sells = merged(sales.into_iter());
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
        let book = sale_rows(&sold, &schedule)?;
        Ok((sells, book))
    };
    // The cash step when the account opens with less than the cash to keep.
    // Of what the steps above sold, only the stock the band sold for bonds
    // counts toward it. What the rest brings after the steps' own fees (the
    // band's bond sale, and stock the company limit and the excess exchange
    // for the benchmark fund) stays for the purchase of stock. Bond lots
    // closest to their cost are sold to the first point whose booked cents,
    // after every order's fees, cover both. When they run out the purchase of
    // stock gives way, and stock lots closest to their cost are sold only for
    // the cash to keep itself. A symbol left out as an excess sale below the
    // minimum is offered again.
    let reviewed = run.sales.len();
    let mut cash_bond_sales = vec![];
    let mut for_stock = 0;
    if short_of_keep {
        for (at, lot) in run.held.iter().enumerate() {
            if skipped.contains(&lot.symbol) {
                run.sleeve.offer(at, true);
            }
        }
        let review = bond_sales.iter().chain(&run.sales);
        let orders = cash_rows::orders(review.clone(), &securities)?;
        if buy_stock_fund {
            let for_bonds = money(stock_sold.min(need))?;
            for_stock = choice::set_aside(&orders, for_bonds, &charges).ok_or(RANGE)?;
        }
        let keep = thresholds.reserve_ceiling;
        let mut wanted = CashNeed {
            orders,
            cash: thresholds.opening,
            keep: keep.checked_add(for_stock).ok_or(RANGE)?,
            charges,
        };
        let short = bonds.raise(request.as_of, &wanted, &mut cash_bond_sales)?;
        if short > for_stock {
            wanted.orders = cash_rows::orders(review.chain(&cash_bond_sales), &securities)?;
            wanted.keep = keep;
            if stock_lots.get().is_none() {
                run.held = stock_lots.get_or_init(figure);
                run.sleeve = sleeve_of(run.held)?;
            }
            run.raise(&wanted)?;
        }
    }
    let cash_sales = run.sales.split_off(reviewed);
    let run_raised = run.raised;
    let cash_sold: Decimal = cash_bond_sales.iter().map(|sale| sale.value_usd).sum();
    let (sells, sale_book) = booked(
        [bond_sales, run.sales, cash_bond_sales, cash_sales]
            .into_iter()
            .flatten()
            .collect(),
    )?;
    let sale_spread = cents(sale_book.spread)?;
    // Purchases at their limit prices, with every order's fees, are sized on
    // the rows the verifier will book, so that
    // after every sale and purchase the closing cash stays at or above the
    // cash to keep, or above the opening cash when that is lower. Bonds come
    // first, up to the band's need. With nothing sold and no spare cash to
    // invest nothing is bought, and the opening cash is not spent.
    let power_over = |protected: u64| {
        cash::buying_power(thresholds.opening, protected, &sale_book.rows, sale_spread)
    };
    let least = if sells.is_empty() && spare == 0 {
        0
    } else if let Some(least) = power_over(thresholds.protected()) {
        least
    } else {
        // None when the fees and the cash to keep are more than there is, or
        // when what there is does not fit the cent book.
        let gross = |sum: u64, row: &cash::SaleRow| sum.checked_add(row.gross);
        (sale_book.rows.iter())
            .try_fold(thresholds.opening, gross)
            .ok_or(RANGE)?;
        return Ok(Err(NoTrade::FeesAboveCash));
    };
    // An account that opens short pays for purchases only with what the sales
    // raise beyond the cash to keep: nothing while it is still short.
    let funded = if short_of_keep {
        power_over(thresholds.reserve_ceiling).unwrap_or(0)
    } else {
        least
    };
    // Spare cash not spent below the band is split between the funds by the
    // stock at the marks after the steps above.
    let (stock_cash, bond_cash) = if spare > from_cash {
        let target = millionths(section.target)?;
        let stock_now = cents(stock + sheltered + into_stock - stock_sold.min(need))?;
        choice::split_spare(
            household_cents,
            stock_now,
            target,
            spare - from_cash,
            buy_stock_fund,
            buy_bond_fund,
        )
    } else {
        (0, 0)
    };
    let cash_to_stock = from_cents(from_cash + stock_cash);
    let cash_to_bond = from_cents(bond_cash);
    // The purchases, by the proved `choice::purchases`. A fund the gate bars
    // has no quote.
    let quoted = |fund: &Quote, buys: bool| -> Result<Option<cash::Quote>, &str> {
        let limit = |fund: &Quote| limit_cents(fund.mark, section.fees.limit_buffer);
        buys.then(|| cash_rows::quote(0, fund.mark, limit(fund)?, 0))
            .transpose()
    };
    let spend = choice::Spend {
        stock_sold: money(stock_sold)?,
        bonds_sold: money(bonds_sold)?,
        for_bonds: asked.stock,
        cash_to_stock: from_cash + stock_cash,
        cash_to_bonds: bond_cash,
        power: funded,
        set_aside: for_stock,
    };
    let bills = choice::purchases(
        spend,
        quoted(&request.bond_buy, buy_bond_fund)?,
        quoted(&request.stock_buy, buy_stock_fund)?,
        &charges,
    )
    .ok_or(RANGE)?;
    let mut fees_cents = sale_spread;
    for row in &sale_book.rows {
        fees_cents += row.commission;
    }
    let mut buys = vec![];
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
    }
    let stock_shares = Decimal::from(bills.stock.map_or(0, |bought| bought.shares));
    screen.purchases_pass(request, &buys)?;
    // The cash at the close, at the limit prices: the cash after the sales
    // and their fees, less what the purchases took of the buying power.
    let (cash_raised, cash_short) = if short_of_keep {
        let after_sales = if sells.is_empty() {
            thresholds.opening
        } else {
            thresholds.protected() + least
        };
        let closing = after_sales - (funded - bills.left);
        (
            closing.saturating_sub(thresholds.opening),
            thresholds.reserve_ceiling.saturating_sub(closing),
        )
    } else {
        (0, 0)
    };
    // The accounts after the taxable account in the cash order give what is
    // still missing. Every net withdrawn counts as cash raised.
    let mut still = cash_short;
    for turn in turns(plan, &last, &mut still)? {
        sell_sheltered_stock(&mut run.gap, &turn);
        stock_drawn += turn.from[2];
        drawn.push(turn);
    }
    let net: u64 = drawn.iter().map(|turn| turn.net).sum();
    let (cash_raised, cash_short) = (cash_raised.checked_add(net).ok_or(RANGE)?, still);
    let mut withdrawals = Vec::with_capacity(drawn.len());
    for turn in &drawn {
        let account = &request.sheltered[turn.at];
        let sold = i64::try_from(turn.from[1] + turn.from[2]).map_err(|_| RANGE)?;
        let row = match traded.iter().position(|(at, _)| *at == turn.at) {
            Some(place) => &mut traded[place].1,
            None => {
                traded.push((turn.at, [0; 3]));
                &mut traded.last_mut().expect("just pushed").1
            }
        };
        row[0] -= i64::try_from(turn.from[2]).map_err(|_| RANGE)?;
        row[1] -= i64::try_from(turn.from[1]).map_err(|_| RANGE)?;
        row[2] += sold;
        withdrawals.push(Withdrawal {
            account: account.account,
            name: account.name.clone(),
            gross_usd: from_cents(turn.gross),
            withheld_usd: from_cents(turn.gross - turn.net),
            net_usd: from_cents(turn.net),
        });
    }
    let exchanges: Vec<Exchange> = traded
        .iter()
        .map(|(at, row)| {
            let account = &request.sheltered[*at];
            Exchange {
                account: account.account,
                name: account.name.clone(),
                stock_usd: signed(row[0]),
                bond_usd: signed(row[1]),
                cash_usd: signed(row[2]),
            }
        })
        .collect();
    let fees = dollars(fees_cents);
    let outside_company_limit = run
        .unreachable
        .iter()
        .map(|at| look.names[*at].clone())
        .collect();
    let gains = |positive: bool| -> Decimal {
        sells
            .iter()
            .map(|s| s.gain_usd)
            .filter(|g| (*g > Decimal::ZERO) == positive)
            .sum()
    };
    let mut stock_after =
        stock + sheltered - stock_sold - run_raised + stock_shares * request.stock_buy.mark;
    if stock_drawn > 0 {
        stock_after -= from_cents(stock_drawn);
    }
    let [
        lower_trigger,
        lower_destination,
        upper_destination,
        upper_trigger,
    ] = section.band.millionths().ok_or(MILLIONTHS)?;
    let band_shortfall = books::basket::band_shortfall(
        household_cents,
        stock_cents,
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
        drift_before_usd: drift_before,
        drift_after_usd: drift(&run.gap),
        largest_excess_before: largest_before,
        largest_excess_after: largest(&run.gap, &look.names),
        band_usd: from_cents(plan.shift.0) + from_cents(plan.shift.1),
        band_shortfall_usd: from_cents(band_shortfall),
        sheltered_usd: sheltered,
        cash_to_stock_usd: cash_to_stock,
        cash_to_bond_usd: cash_to_bond,
        cash_raised_usd: from_cents(cash_raised),
        cash_short_usd: from_cents(cash_short),
        sold_usd: stock_sold + bonds_sold + cash_sold + run_raised,
        estimated_fees_usd: fees,
        gains_usd: gains(true),
        losses_usd: gains(false),
    };
    let basket = Basket {
        schema_version: 1,
        rebalancing_rule_sha256: request.rebalancing_rule.sha256(),
        sells,
        buys,
        exchanges,
        withdrawals,
        measures,
        below_minimum: skipped.iter().map(|s| s.as_str().into()).collect(),
        outside_company_limit,
        held_back,
        barred: barred.to_vec(),
        exhausted: Exhausted::of(run.ran_out, bonds.ran_out),
        could_lose: BTreeMap::new(),
        first_choice: vec![],
    };
    Ok(Ok((Box::new(basket), sale_book.rows)))
}
