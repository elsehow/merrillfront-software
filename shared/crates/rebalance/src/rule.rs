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
//! the rest its bond fund. A barred fund's part of the cash stays cash; the
//! purchases meet the gate as every sheltered purchase does. In a review the
//! band then reads the household as it stands after these purchases, and the
//! review exchanges stock and bonds inside the
//! sheltered accounts the section's orders name, by the proved
//! `postings::review_plan` on those accounts as the purchases left them, with
//! no cash to sweep: the band's shift is filled account by account in the
//! order the section gives (`sell_stock_order` above the band,
//! `buy_stock_order` below), each as far as the account's stock, or its bonds,
//! reach. An account in neither order is never sold or exchanged. The taxable
//! steps act on what is left of the shift.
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
//! offered (among the other acquisitions), one the wash-sale gate holds back
//! or one that waits for the long-term rate, is never exited: its parts of a
//! share are not sold.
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
//!   for it stays cash, and an account whose exchange would buy it takes no
//!   part in the exchanges, which are planned again without it. A fund that
//!   is not tradable at all stops the rule.
//! - An offered lot whose sale alone at the marks the loss check refuses is
//!   held back before any step.
//! - The finished basket is checked on the rule's own cents. A lot whose sale
//!   there the loss check refuses (at a gain at the marks, at a loss after its
//!   commission) is held back too, and the basket is chosen again without it.
//!   A basket the purchase check refuses is not returned.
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
//!   closest to their cost, in whole shares but for a full exit, until the
//!   cash after the sales' own fees covers it. When the bond lots run out the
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
use crate::cash_rows::{self, Opening, Schedule, Sold, dollars, limit_cents, sale_rows};
use crate::gate::{self, Index, Losses, Purchases};
use crate::policy::{PAR, RebalancingRule, TAXABLE};
use books::basket::{Bought, HeldLot, MILLION, outside};
use books::broker_cash as cash;
use books::postings;
use chrono::{Datelike, Days, NaiveDate};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use portfolio::units::{cents, exact_units, from_cents};
use rust_decimal::Decimal;
use rust_decimal::prelude::ToPrimitive;
use serde::{Deserialize, Serialize};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use tax::us::cap_gains::long_term_anniversary;
use tax_optimize::asset_location::AllocationWeight;
use tax_optimize::composition::{MarkedHolding, ProjectionRequest, project};

mod build;
#[cfg(test)]
pub(crate) mod tests;
mod walk;

pub use build::PooledHousehold;
use walk::Walk;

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
    /// The price of one share at the marks, and the lot's US cost.
    pub price_usd: Decimal,
    pub basis_usd: Decimal,
    /// The day the holding period starts, as the long-term rate counts it.
    pub holding_started: NaiveDate,
    /// The day the lot was acquired, as the replacement rules count it.
    pub acquired: NaiveDate,
    /// The lot's Canadian pool, when it has one.
    pub pool: Option<String>,
    /// Whether a sale at the mark is a loss in Canadian dollars. Not read
    /// when the request reads the books ([`Booked`]).
    pub canadian_loss: bool,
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

/// What a caller that keeps the household's books says each sale would
/// record: given sales as (lot, shares), in the order the basket lists them,
/// for each whether the books would record a loss for some owner in US
/// dollars and whether in Canadian dollars, as they would carry the sales out
/// together. The loss check then reads these in place of the lots' costs
/// and Canadian flags.
pub type Booked = Arc<dyn Fn(&[(usize, Decimal)]) -> Result<Vec<[bool; 2]>, String> + Send + Sync>;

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
    /// What the books would record of the sales, when the caller keeps them.
    #[serde(skip)]
    pub(crate) booked: Option<Booked>,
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
    /// in a basket the gate refused before it.
    pub exhausted: Exhausted,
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

    fn join(&mut self, other: Short) {
        if other.ran_out {
            self.wanted(other.usd);
        }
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

    fn sleeves(self) -> [Short; 2] {
        [
            Short {
                ran_out: self.stock,
                usd: self.stock_usd,
            },
            Short {
                ran_out: self.bonds,
                usd: self.bonds_usd,
            },
        ]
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
    Basket(Box<Basket>, HeldByGate),
    NoTrade(NoTrade),
}

impl Answer {
    /// The basket and the lots the gate held back, for a caller to whom a
    /// reason not to trade is an error too.
    pub fn basket(self) -> Result<(Basket, HeldByGate), String> {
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
    whole: Decimal,
    /// The part of a share beyond the whole shares.
    part: Decimal,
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

/// Whole shares still unsold of each lot, by position in `held`: all of
/// each lot with a whole share whose symbol is not `skipped`.
fn unsold(held: &[Held], skipped: &BTreeSet<Symbol>) -> BTreeMap<usize, Decimal> {
    held.iter()
        .enumerate()
        .filter(|(_, lot)| lot.whole > Decimal::ZERO && !skipped.contains(&lot.symbol))
        .map(|(at, lot)| (at, lot.whole))
        .collect()
}

/// The securities a sale may exit, by symbol: the whole shares their lots
/// still hold, and the lots' places. A security is exited once, when a sale
/// leaves it no whole share, or when a walk reaches a lot of it while it has
/// none.
struct Exits(BTreeMap<String, (Decimal, Vec<usize>)>);

impl Exits {
    /// Over lots given as their symbol and whole shares, by place, leaving out
    /// the securities in `kept`.
    fn new<'a>(lots: impl Iterator<Item = (&'a str, Decimal)>, kept: &BTreeSet<String>) -> Self {
        let mut found: BTreeMap<String, (Decimal, Vec<usize>)> = BTreeMap::new();
        for (at, (symbol, whole)) in lots.enumerate() {
            if !kept.contains(symbol) {
                let entry = found.entry(symbol.into()).or_default();
                entry.0 += whole;
                entry.1.push(at);
            }
        }
        Exits(found)
    }

    /// The whole shares still held of `symbol` and the places of its lots,
    /// when a sale may still exit it.
    fn of(&self, symbol: &str) -> Option<(Decimal, &[usize])> {
        let (whole, places) = self.0.get(symbol)?;
        Some((*whole, places))
    }

    /// Note `shares` whole shares of `symbol` sold. When that leaves it none,
    /// the places of its lots, whose parts of a share are to be sold too.
    fn sold(&mut self, symbol: &str, shares: Decimal) -> Option<Vec<usize>> {
        let (whole, _) = self.0.get_mut(symbol)?;
        *whole -= shares;
        if *whole > Decimal::ZERO {
            return None;
        }
        self.0.remove(symbol).map(|(_, places)| places)
    }
}

/// The stock lots' exits: every security of `held` but those in `kept`.
fn stock_exits(held: &[Held], kept: &BTreeSet<String>) -> Exits {
    Exits::new(
        held.iter().map(|lot| (lot.symbol.as_str(), lot.whole)),
        kept,
    )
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
    /// Whole shares still unsold, by position in `held`.
    left: BTreeMap<usize, Decimal>,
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
    /// The securities a sale may still exit.
    exits: Exits,
    /// The walk over `held`, made the first time one is needed.
    walk: Option<Walk>,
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

    /// Sell `shares` whole shares of the lot at `at`, and, when that leaves
    /// its security no whole share, the parts of a share of all its lots.
    fn sell(&mut self, at: usize, shares: Decimal, reason: Reason) {
        self.record(at, shares, reason);
        let rest = self.left.get(&at).copied().unwrap_or_default() - shares;
        if rest > Decimal::ZERO {
            self.left.insert(at, rest);
        } else {
            self.left.remove(&at);
        }
        if let Some(places) = self.exits.sold(self.held[at].symbol.as_str(), shares) {
            for place in places {
                self.record(place, self.held[place].part, reason);
            }
        }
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
            let Some(available) = self.left.get(at) else {
                continue;
            };
            let held = &self.held[*at];
            let shares = shares_for(excess - value, held.price, *available);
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
                let Some(shares) = self.left.get(at) else {
                    continue;
                };
                let lot = &held[*at];
                found.push(Candidate {
                    key: (lot.cost + trading) / removes,
                    value: *shares * lot.price,
                    order: *at,
                    pick: Pick::Lot(*at),
                });
            }
        }
        for symbol in &self.pieces {
            let Some(first) = self.direct[symbol]
                .iter()
                .find(|at| self.left.contains_key(at))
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
    fn take(&mut self, candidate: Candidate, whole: bool, reason: Reason) {
        let picks = match candidate.pick {
            Pick::Lot(at) => vec![(at, self.left[&at])],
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
            self.sell(at, shares, reason);
        }
    }

    /// Step 1 above the band: the cheapest excess first, then any stock lot
    /// closest to its cost.
    fn band(&mut self) -> Result<(), String> {
        while self.sold < self.need {
            if let Some(candidate) = Self::cheapest(self.candidates()) {
                let cheap = candidate.key <= self.request.rebalancing_rule.max_gain_per_excess;
                self.take(candidate, cheap && self.exchange, Reason::Band);
                continue;
            }
            let sales = self.reach(self.need - self.sold)?;
            if sales.is_empty() {
                self.ran_out.wanted(self.need - self.sold);
                break;
            }
            for (at, shares) in sales {
                self.sell(at, shares, Reason::Band);
                // A sale can leave a company's excess cheap to remove.
                if self.sold < self.need && !self.candidates().is_empty() {
                    break;
                }
            }
        }
        Ok(())
    }

    /// The sales of the first point of the stock walk worth `wanted` dollars, of
    /// what is still to sell.
    fn reach(&mut self, wanted: Decimal) -> Result<Vec<(usize, Decimal)>, String> {
        let (held, left, exits) = (self.held, &self.left, &self.exits);
        let walk = match &mut self.walk {
            Some(walk) => walk,
            none => none.insert(Walk::new(
                held.iter().map(|lot| lot.offered),
                self.request.as_of,
            )?),
        };
        walk.reach(
            |at| left.get(&at).copied().unwrap_or_default(),
            |at| exits.of(held[at].symbol.as_str()),
            wanted,
        )
    }

    /// Sell stock only to raise cash: the least whole shares, closest to their
    /// cost first, that cover `wanted` dollars, with the full exits they make.
    /// Returns the dollars sold.
    fn raise(&mut self, wanted: Decimal) -> Result<Decimal, String> {
        let before = self.raised;
        while self.raised - before < wanted {
            let still = wanted - (self.raised - before);
            let sales = self.reach(still)?;
            if sales.is_empty() {
                self.ran_out.wanted(still);
                break;
            }
            for (at, shares) in sales {
                self.sell(at, shares, Reason::Cash);
            }
        }
        Ok(self.raised - before)
    }

    /// Step 2: bring every company within the limit as the company review
    /// measures it, against the policy's stock share of the household. A
    /// company above is reduced by selling the lots that hold it. A company
    /// below is raised by selling what holds least of it for the benchmark fund.
    /// When that fund cannot be bought, every company outside stays outside.
    fn company_limit(&mut self) {
        let Some(weight) = self.request.max_company_drift_weight else {
            return;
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
                return;
            };
            let replaced = if self.sold < self.need {
                Decimal::ZERO
            } else {
                weight_of(self.buy, company)
            };
            let choice = self
                .left
                .keys()
                .copied()
                .filter(|_| self.exchange)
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
            let shares = shares_for((off.abs() - limit) / moves, held[at].price, self.left[&at]);
            self.sell(at, shares, Reason::CompanyLimit);
        }
    }

    /// Step 3: excess within the price, cheapest first, for the benchmark
    /// fund: nothing when it cannot be bought.
    fn excess(&mut self) {
        if !self.exchange {
            return;
        }
        while let Some(candidate) = Self::cheapest(self.candidates()) {
            if candidate.key > self.request.rebalancing_rule.max_gain_per_excess {
                break;
            }
            self.take(candidate, true, Reason::Excess);
        }
    }
}

/// The bond lots the rule may sell, and what it has sold of them.
struct Bonds<'a> {
    lots: Vec<&'a Lot>,
    /// Whole shares still unsold, by place.
    left: Vec<Decimal>,
    exits: Exits,
    /// The walk over the lots, made the first time one is needed.
    walk: Option<Walk>,
    /// Whether a walk ran out of lots, and what it still wanted.
    ran_out: Short,
}

impl<'a> Bonds<'a> {
    fn new(lots: Vec<&'a Lot>, kept: &BTreeSet<String>) -> Self {
        let left: Vec<Decimal> = lots.iter().map(|lot| lot.quantity.floor()).collect();
        let whole = lots.iter().zip(&left);
        let exits = Exits::new(whole.map(|(lot, left)| (lot.symbol.as_str(), *left)), kept);
        Bonds {
            lots,
            left,
            exits,
            walk: None,
            ran_out: Short::default(),
        }
    }

    /// Sell the least whole shares, closest to their cost first, that cover
    /// `wanted` dollars, with the full exits they make. Returns the dollars
    /// sold.
    fn sell(
        &mut self,
        as_of: NaiveDate,
        wanted: Decimal,
        reason: Reason,
        sales: &mut Vec<Sale>,
    ) -> Result<Decimal, String> {
        let mut sold = Decimal::ZERO;
        let mut sell = |lot: &Lot, shares: Decimal| {
            let value = shares * lot.price_usd;
            if shares > Decimal::ZERO {
                sales.push(Sale {
                    lot: lot.lot,
                    symbol: lot.symbol.clone(),
                    shares,
                    value_usd: value,
                    gain_usd: value - lot.basis_usd * shares / lot.quantity,
                    reason,
                });
            }
            value
        };
        while sold < wanted {
            let walk = match &mut self.walk {
                Some(walk) => walk,
                none => none.insert(Walk::new(self.lots.iter().copied(), as_of)?),
            };
            let found = walk.reach(
                |at| self.left[at],
                |at| self.exits.of(&self.lots[at].symbol),
                wanted - sold,
            )?;
            if found.is_empty() {
                self.ran_out.wanted(wanted - sold);
                break;
            }
            for (at, shares) in found {
                let lot = self.lots[at];
                self.left[at] -= shares;
                sold += sell(lot, shares);
                for place in self.exits.sold(&lot.symbol, shares).unwrap_or_default() {
                    let lot = self.lots[place];
                    sold += sell(lot, lot.quantity - lot.quantity.floor());
                }
            }
        }
        Ok(sold)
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
    for lot in &request.lots {
        require(
            !lot.symbol.is_empty()
                && lot.quantity > Decimal::ZERO
                && lot.price_usd > Decimal::ZERO
                && lot.basis_usd >= Decimal::ZERO
                && (1..=9999).contains(&lot.holding_started.year())
                && seen.insert(lot.lot),
            "a lot is unnamed, empty, unpriced, misdated or listed twice",
        )?;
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

/// The sheltered step's plan: by place in `request.sheltered`, the row of each
/// account the plan changes; the stock cents the exchanges moved toward the
/// band's shift; the stock cents the accounts' cash bought; and by place, the
/// exchange each exchangeable account makes after investing its cash.
#[derive(Default)]
pub(crate) struct ShelteredPlan {
    rows: Vec<PlanRow>,
    moved: i64,
    stock_bought: i64,
    exchanges: Vec<(usize, [i64; 2])>,
}

fn signed(cents: i64) -> Decimal {
    Decimal::new(cents, 2).normalize()
}

/// The sheltered step with every account the orders name.
#[cfg(test)]
pub(crate) fn sheltered_plan(request: &Request) -> Result<ShelteredPlan, String> {
    plan_without(request, &BTreeSet::new(), &[])
}

/// The sheltered step: first every sheltered account invests its cash toward
/// the month's target (`invested`), then, in a review, the proved
/// `postings::review_plan` runs on the exchangeable accounts as they stand
/// after those purchases, with no cash left to sweep, in whole cents, at the
/// quote `PAR` that makes a share unit a cent, with no taxable row (its index
/// is past the accounts) and no floor, for the band's whole shift as the band
/// reads the household after those purchases. The exchangeable accounts at
/// the places `idle` in `request.sheltered` do not exchange, and no purchase
/// with cash is of a `barred` fund.
fn plan_without(
    request: &Request,
    idle: &BTreeSet<usize>,
    barred: &[Barred],
) -> Result<ShelteredPlan, String> {
    let (bought, stock) = invested(request, barred)?;
    let (exchanges, moved) = exchanged(request, idle, &bought, stock)?;
    let mut plan = ShelteredPlan {
        rows: vec![],
        moved,
        stock_bought: i64::try_from(stock).map_err(|_| RANGE)?,
        exchanges,
    };
    for at in 0..request.sheltered.len() {
        let parts = bought.get(at).copied().unwrap_or([0, 0]);
        let exchange = plan
            .exchanges
            .iter()
            .find(|(place, _)| *place == at)
            .map_or([0, 0], |(_, row)| *row);
        let mut row = [0i64; 2];
        for k in 0..2 {
            row[k] = i64::try_from(parts[k])
                .ok()
                .and_then(|cents| cents.checked_add(exchange[k]))
                .ok_or(RANGE)?;
        }
        if row != [0, 0] {
            plan.rows.push((at, row, parts[0] + parts[1]));
        }
    }
    Ok(plan)
}

/// What a review, or with `invest_cash` any run, buys, in cents, with the
/// cash of each sheltered account, in the order the request states them, as
/// spare taxable cash is invested: its stock fund while the household's
/// stock, with the stock these purchases have bought so far, is below the
/// month's target, up to the target, and the rest its bond fund. A `barred`
/// fund's part stays cash. By place, each account's stock and bond fund
/// cents, and the stock cents bought in all.
fn invested(request: &Request, barred: &[Barred]) -> Result<(Vec<[u64; 2]>, u64), String> {
    let mut parts = vec![[0u64; 2]; request.sheltered.len()];
    let mut bought = 0u64;
    if !request.review && !request.rebalancing_rule.invest_cash {
        return Ok((parts, bought));
    }
    let (household, stock, _) = totals(&request.projection);
    let (household, stock) = (cents(household)?, cents(stock)?);
    let open = |fund: &Position| barred.iter().all(|b| b.symbol != fund.symbol);
    for (account, part) in request.sheltered.iter().zip(&mut parts) {
        let cash = cents(account.cash_usd)?;
        if cash == 0 {
            continue;
        }
        let target = exact_units(request.rebalancing_rule.target, 6)
            .and_then(|units| u32::try_from(units).ok())
            .ok_or(MILLIONTHS)?;
        let now = stock.checked_add(bought).ok_or(RANGE)?;
        let toward = cash.min(outside(household, now, target, MILLION));
        *part = [
            if open(&account.stock) { toward } else { 0 },
            if open(&account.bond) {
                cash - toward
            } else {
                0
            },
        ];
        bought = bought.checked_add(part[0]).ok_or(RANGE)?;
    }
    Ok((parts, bought))
}

/// The exchangeable accounts' part of the sheltered step: nothing but in a
/// review with accounts to exchange. Each account is handed to the proved
/// plan holding what the purchases `bought` with its cash added to its funds,
/// and no cash; the band reads the household's stock with the `stock` cents
/// they bought. The plan's rows that exchange, by place, and the stock cents
/// they move.
#[allow(clippy::type_complexity)]
fn exchanged(
    request: &Request,
    idle: &BTreeSet<usize>,
    bought: &[[u64; 2]],
    stock_bought: u64,
) -> Result<(Vec<(usize, [i64; 2])>, i64), String> {
    let order = &request.rebalancing_rule.sheltered;
    let exchangeable: Vec<usize> = request
        .sheltered
        .iter()
        .enumerate()
        .filter(|(at, account)| {
            !idle.contains(at)
                && (order.buy_stock_order.contains(&account.name)
                    || order.sell_stock_order.contains(&account.name))
        })
        .map(|(at, _)| at)
        .collect();
    if !request.review || exchangeable.is_empty() {
        return Ok((vec![], 0));
    }
    let (household, stock, _) = totals(&request.projection);
    let (sell, buy) = request
        .rebalancing_rule
        .band
        .trade(
            cents(household)?,
            cents(stock)?.checked_add(stock_bought).ok_or(RANGE)?,
        )
        .ok_or(MILLIONTHS)?;
    let shift = i64::try_from(buy).map_err(|_| RANGE)? - i64::try_from(sell).map_err(|_| RANGE)?;
    let mut accounts = Vec::with_capacity(exchangeable.len());
    for at in &exchangeable {
        let account = &request.sheltered[*at];
        accounts.push(postings::Account {
            cash: 0,
            units: [
                cents(account.stock.value_usd)?
                    .checked_add(bought[*at][0])
                    .ok_or(RANGE)?,
                cents(account.bond.value_usd)?
                    .checked_add(bought[*at][1])
                    .ok_or(RANGE)?,
            ],
        });
    }
    // An idle account named in an order takes no turn.
    let idle_name = |name: &String| {
        idle.iter()
            .any(|at| request.sheltered.get(*at).is_some_and(|a| a.name == *name))
    };
    let places = |names: &[String]| -> Result<Vec<usize>, String> {
        names
            .iter()
            .filter(|name| !idle_name(name))
            .map(|name| {
                exchangeable
                    .iter()
                    .position(|at| request.sheltered[*at].name == *name)
                    .ok_or_else(|| {
                        "a sheltered order names an account the request does not state".into()
                    })
            })
            .collect()
    };
    let rows = postings::review_plan(
        &accounts,
        accounts.len(),
        [0, 0],
        [PAR, PAR],
        0,
        shift,
        &places(&order.buy_stock_order)?,
        &places(&order.sell_stock_order)?,
    )
    .map_err(|_| "the sheltered plan exceeds the cent book")?;
    let (mut exchanges, mut moved) = (vec![], 0i64);
    for (at, row) in exchangeable.into_iter().zip(rows) {
        if row != [0, 0] {
            moved = moved.checked_add(row[0]).ok_or(RANGE)?;
            exchanges.push((at, row));
        }
    }
    Ok((exchanges, moved))
}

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

/// What the sheltered account at `at` holds once the sheltered step has
/// exchanged in it, in cents: its cash, its bond fund and its stock fund.
fn after_exchange(request: &Request, plan: &ShelteredPlan, at: usize) -> Result<[u64; 3], String> {
    let account = &request.sheltered[at];
    let mut held = [
        cents(account.cash_usd)?,
        cents(account.bond.value_usd)?,
        cents(account.stock.value_usd)?,
    ];
    if let Some((_, row, invested)) = plan.rows.iter().find(|(place, _, _)| *place == at) {
        held = [
            held[0].checked_sub(*invested).ok_or(RANGE)?,
            held[1].checked_add_signed(row[1]).ok_or(RANGE)?,
            held[2].checked_add_signed(row[0]).ok_or(RANGE)?,
        ];
    }
    Ok(held)
}

/// What a gross withdrawal withheld at `rate` leaves: the most cents whose
/// smallest gross, by the proved `postings::gross_for`, is no more than it.
/// The net of a gross is at most the gross, and grows by at most a cent with
/// each cent of gross, so it is that most and `gross_for` of it is the gross
/// when the gross is a `gross_for`.
fn net_of(gross: u64, rate: u64) -> u64 {
    let (mut low, mut high) = (0, gross);
    while low < high {
        let middle = low + (high - low).div_ceil(2);
        if postings::gross_for(middle, rate).is_some_and(|least| least <= gross) {
            low = middle;
        } else {
            high = middle - 1;
        }
    }
    low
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
/// sheltered step left in each. Each withdraws the smallest gross whose net
/// covers what is `still` needed, or all it holds when that is less: first its
/// cash, then its bond fund sold, then its stock fund sold, in cents as the
/// sheltered step trades. `still` is left at what they could not give.
fn turns(
    request: &Request,
    plan: &ShelteredPlan,
    places: &[usize],
    still: &mut u64,
) -> Result<Vec<Turn>, String> {
    let mut found = vec![];
    for at in places {
        if *still == 0 {
            break;
        }
        let held = after_exchange(request, plan, *at)?;
        let rate = withholding(&request.sheltered[*at])?;
        let wanted = postings::gross_for(*still, rate).ok_or(RANGE)?;
        let all = held
            .iter()
            .try_fold(0u64, |sum, part| sum.checked_add(*part))
            .ok_or(RANGE)?;
        let gross = wanted.min(all);
        if gross == 0 {
            continue;
        }
        let cash = held[0].min(gross);
        let bond = held[1].min(gross - cash);
        let net = net_of(gross, rate);
        *still = still.saturating_sub(net);
        found.push(Turn {
            at: *at,
            from: [cash, bond, gross - cash - bond],
            gross,
            net,
        });
    }
    Ok(found)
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
    let schedule = Schedule {
        min_commission: section.fees.min_commission,
        commission_per_share: section.fees.commission_per_share,
        spread_rate: section.fees.spread_rate,
    };
    Ok(cash_rows::order_charge(&schedule, shares, value_usd)?)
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
    pub(crate) fn new(request: &Request, plan: &ShelteredPlan) -> Self {
        let section = &request.rebalancing_rule;
        let mut index = Index::default();
        let funds = [
            (&section.stock_fund, &request.stock_buy),
            (&section.bond_fund, &request.bond_buy),
        ]
        .map(|(symbol, quote)| index.bought(symbol, quote.pool.as_deref()));
        // A sheltered purchase joins no Canadian pool.
        let mut sheltered: Vec<Buying> = vec![];
        for (at, row, _) in &plan.rows {
            let account = &request.sheltered[*at];
            for (position, units) in [(&account.stock, row[0]), (&account.bond, row[1])] {
                let bought = index.bought(&position.symbol, None);
                if units > 0
                    && sheltered
                        .iter()
                        .all(|b| b.bought.security != bought.security)
                {
                    sheltered.push(Buying {
                        bought,
                        symbol: position.symbol.clone(),
                        account: Some(account.name.clone()),
                    });
                }
            }
        }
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
        let mut buyable = vec![];
        if can_buy(
            section,
            request.cash_usd,
            request.cash_needed_usd,
            request.review,
        ) {
            for (bought, symbol) in funds
                .into_iter()
                .zip([&section.stock_fund, &section.bond_fund])
            {
                buyable.push(Buying {
                    bought,
                    symbol: symbol.clone(),
                    account: None,
                });
            }
        }
        for buying in &sheltered {
            if buyable
                .iter()
                .all(|b| b.bought.security != buying.bought.security)
            {
                buyable.push(Buying {
                    bought: buying.bought,
                    symbol: buying.symbol.clone(),
                    account: buying.account.clone(),
                });
            }
        }
        Self {
            purchases,
            losses,
            funds,
            sheltered,
            buyable,
            lots,
        }
    }

    /// Take out of what this run can buy each fund a recent loss bars today,
    /// and return them with the first day each may be bought; no trade when a
    /// fund it can buy is not tradable, and a fault when one is bought twice. A
    /// run that can buy nothing is not refused.
    fn bar(&mut self, request: &Request) -> Result<Result<Vec<Barred>, NoTrade>, String> {
        let name = |buying: &Buying| match &buying.account {
            None => buying.symbol.clone(),
            Some(account) => format!("{} in {account}", buying.symbol),
        };
        let mut barred = vec![];
        let mut buyable = vec![];
        for buying in std::mem::take(&mut self.buyable) {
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

    /// The offered lots, by the caller's reference, whose sale alone at the
    /// marks the loss check refuses: at a loss in US dollars at the marks or in
    /// Canadian dollars as the request states (or, when the request reads the
    /// books, as they would record the sale), beside either fund this run can
    /// buy, a fund the sheltered step buys, or an acquisition near the order.
    pub(crate) fn held_back(&self, request: &Request) -> Result<BTreeSet<usize>, String> {
        let buys: Vec<Bought> = self.buyable.iter().map(|b| b.bought).collect();
        let mut holds_back = self.losses.holds_back(&buys);
        let mut held = BTreeSet::new();
        for lot in &request.lots {
            let [us_loss, canadian_loss] = match &request.booked {
                Some(booked) => *booked(&[(lot.lot, lot.quantity)])?
                    .first()
                    .ok_or("the books recorded nothing of a sale")?,
                None => [
                    lot.quantity * lot.price_usd < lot.basis_usd,
                    lot.canadian_loss,
                ],
            };
            if holds_back(self.lots[&lot.lot], us_loss, canadian_loss) {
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

    /// The lots, by the caller's reference, whose sales in the finished basket
    /// the loss check refuses on the rule's own cents (each sale's gross and
    /// commission as the books post them, and its share of the lot's cost; or,
    /// when the request reads the books, the losses they would record of the
    /// basket's sales) beside what the basket and the sheltered step buy; none
    /// when it passes.
    /// The check names the first sale it refuses, so it is asked again of the
    /// sales after that one until it refuses none of them.
    fn refused_sales(
        &self,
        request: &Request,
        sells: &[Sale],
        rows: &[cash::SaleRow],
        buys: &[Purchase],
    ) -> Result<Vec<usize>, String> {
        let offered: BTreeMap<usize, &Lot> =
            request.lots.iter().map(|lot| (lot.lot, lot)).collect();
        let sales = match &request.booked {
            Some(booked) => {
                let asked: Vec<(usize, Decimal)> =
                    sells.iter().map(|sale| (sale.lot, sale.shares)).collect();
                let recorded = booked(&asked)?;
                if recorded.len() != sells.len() {
                    return Err("the books recorded other sales than the basket's".into());
                }
                sells
                    .iter()
                    .zip(recorded)
                    .map(|(sale, [us_loss, canadian_loss])| {
                        (self.lots[&sale.lot], gate::marked(us_loss, canadian_loss))
                    })
                    .collect()
            }
            None => sells
                .iter()
                .zip(rows)
                .map(|(sale, row)| {
                    let lot = offered[&sale.lot];
                    let cost = cents(lot.basis_usd * sale.shares / lot.quantity)?;
                    Ok((
                        self.lots[&sale.lot],
                        gate::sale(row.gross, row.commission, cost, lot.canadian_loss),
                    ))
                })
                .collect::<Result<Vec<_>, &str>>()?,
        };
        let (bought, _) = self.bought(request, buys);
        let (mut refused, mut from) = (vec![], 0);
        while from < sales.len() {
            let (reason, at) = self.losses.refused(&sales[from..], &bought);
            if reason == 0 {
                break;
            }
            let sale = sells
                .get(from + at)
                .ok_or("the loss check refused a sale that does not exist")?;
            refused.push(sale.lot);
            from += at + 1;
        }
        Ok(refused)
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

/// The basket of a caller to whom a reason not to trade is an error too: the
/// real account, which asked for a trade.
pub fn propose(request: Request) -> Result<Basket, String> {
    decide(request).map(|(basket, _)| basket)
}

/// The offered lots the wash-sale gate held back, by the caller's reference:
/// those whose sale alone at the marks it refuses, held back before any step,
/// and those whose sale in a finished basket it refused, after which the
/// basket was chosen again without them; and every lot a basket the gate
/// refused sold.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct HeldByGate {
    pub at_marks: BTreeSet<usize>,
    pub in_rounds: BTreeSet<usize>,
    pub sold_in_rounds: BTreeSet<usize>,
}

/// A finished basket the loss check refused: the lots whose sales it refused,
/// every lot the basket sold, and whether its walks ran out.
#[derive(Debug)]
pub(crate) struct Refused {
    pub(crate) lots: Vec<usize>,
    pub(crate) sold: Vec<usize>,
    pub(crate) exhausted: Exhausted,
}

/// The basket, and every offered lot the gate held back, by the caller's
/// reference: at the marks before any step, or after its sale in a finished
/// basket was refused.
pub(crate) fn decide(request: Request) -> Result<(Basket, BTreeSet<usize>), String> {
    let (basket, held) = answer(request)?.basket()?;
    Ok((
        basket,
        held.at_marks.into_iter().chain(held.in_rounds).collect(),
    ))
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
    let mut held = HeldByGate {
        at_marks: screen.held_back(&request)?,
        ..HeldByGate::default()
    };
    let mut ran_out = [Short::default(); 2];
    // A security with a lot that is not offered, or that the gate holds back,
    // is never exited.
    let mut kept = unoffered(&request);
    hold_back(&mut request.lots, &held.at_marks, &mut kept);
    // A lot whose sale in the finished basket the loss check refuses is held
    // back too, and the basket is chosen again without it. Each round holds
    // back a lot the last one sold, so the rounds end: at the latest with a
    // basket that sells nothing, which the loss check cannot refuse.
    loop {
        hold_back(&mut request.lots, &held.in_rounds, &mut kept);
        match choose(&request, &plan, &screen, &barred, &kept)? {
            Chosen::NoTrade(reason) => return Ok(Answer::NoTrade(reason)),
            Chosen::Basket(mut basket) => {
                let [mut stock, mut bonds] = basket.exhausted.sleeves();
                stock.join(ran_out[0]);
                bonds.join(ran_out[1]);
                basket.exhausted = Exhausted::of(stock, bonds);
                return Ok(Answer::Basket(basket, held));
            }
            Chosen::Refused(refused) => {
                held.in_rounds.extend(refused.lots);
                held.sold_in_rounds.extend(refused.sold);
                let [stock, bonds] = refused.exhausted.sleeves();
                ran_out[0].join(stock);
                ran_out[1].join(bonds);
            }
        }
    }
}

/// The securities of the account's lots that are not offered: those of its
/// other acquisitions.
fn unoffered(request: &Request) -> BTreeSet<String> {
    (request.other_acquisitions.iter())
        .map(|acquisition| acquisition.symbol.clone())
        .collect()
}

/// Leave out of `lots` those in `back`, and note their securities in `kept`.
fn hold_back(lots: &mut Vec<Lot>, back: &BTreeSet<usize>, kept: &mut BTreeSet<String>) {
    lots.retain(|lot| {
        let held = back.contains(&lot.lot);
        if held {
            kept.insert(lot.symbol.clone());
        }
        !held
    });
}

/// The sheltered accounts' plan, the loss check's screen and the funds it bars.
pub(crate) type Gated = (ShelteredPlan, Screen, Vec<Barred>);

/// The sheltered plan, the gate over it, and the funds the gate bars today.
/// The sheltered plan does not depend on the taxable lots, so the gate knows
/// every sheltered purchase before it screens them. The plan is made again
/// while it buys a barred fund: the purchases with cash leave a barred fund's
/// part in cash, and an account whose exchange buys a barred fund is left out
/// of the exchanges. Each round bars another fund or leaves out another
/// account, so the rounds end.
pub(crate) fn gated(request: &Request) -> Result<Result<Gated, NoTrade>, String> {
    let (mut idle, mut barred) = (BTreeSet::new(), Vec::<Barred>::new());
    loop {
        let plan = plan_without(request, &idle, &barred)?;
        let mut screen = Screen::new(request, &plan);
        let known = barred.len();
        let found = match screen.bar(request)? {
            Ok(found) => found,
            Err(reason) => return Ok(Err(reason)),
        };
        for fund in found {
            if barred.iter().all(|b| b.symbol != fund.symbol) {
                barred.push(fund);
            }
        }
        let buys_barred = |at: usize, row: &[i64; 2]| {
            let account = &request.sheltered[at];
            [(&account.stock, row[0]), (&account.bond, row[1])]
                .into_iter()
                .any(|(fund, units)| units > 0 && barred.iter().any(|b| b.symbol == fund.symbol))
        };
        if plan.rows.iter().all(|(at, row, _)| !buys_barred(*at, row)) {
            return Ok(Ok((plan, screen, barred)));
        }
        let left_out = idle.len();
        idle.extend(
            plan.exchanges
                .iter()
                .filter(|(at, row)| buys_barred(*at, row))
                .map(|(at, _)| *at),
        );
        if barred.len() == known && idle.len() == left_out {
            return Err("the sheltered plan buys a barred fund".into());
        }
    }
}

/// What [`choose`] finds.
enum Chosen {
    Basket(Box<Basket>),
    Refused(Refused),
    NoTrade(NoTrade),
}

/// The basket of the lots `request` offers, all of them past the gate's hold
/// at the marks, with the `barred` funds left unbought and the securities in
/// `kept` never exited; or, when the loss check refuses sales of the finished
/// basket, the lots those sales sell; or why nothing is traded.
fn choose(
    request: &Request,
    plan: &ShelteredPlan,
    screen: &Screen,
    barred: &[Barred],
    kept: &BTreeSet<String>,
) -> Result<Chosen, String> {
    let (household, stock, stock_held) = totals(&request.projection);
    if household <= Decimal::ZERO {
        return Ok(Chosen::NoTrade(NoTrade::HoldsNothing));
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
    let sheltered = signed(plan.moved.checked_add(plan.stock_bought).ok_or(RANGE)?);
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
    let mut drawn = turns(request, plan, &first, &mut still)?;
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

    // The band reads the household and its stock in whole cents, the stock
    // with what the sheltered accounts' cash bought, and asks for whole
    // cents. Only a review runs it.
    let household_cents = cents(household)?;
    let stock_cents = cents(stock)?
        .checked_add(u64::try_from(plan.stock_bought).map_err(|_| RANGE)?)
        .ok_or(RANGE)?;
    let (sell, buy_stock) = if request.review {
        section
            .band
            .trade(household_cents, stock_cents)
            .ok_or(MILLIONTHS)?
    } else {
        (0, 0)
    };
    // The taxable steps act on what the sheltered exchanges leave of the
    // shift, which has the shift's sign and is no larger. Below the band
    // they buy the benchmark fund, and nothing when it is barred.
    let can = |fund: &String| barred.iter().all(|b| b.symbol != *fund);
    let (buy_stock_fund, buy_bond_fund) = (can(&section.stock_fund), can(&section.bond_fund));
    let rest = i128::from(buy_stock) - i128::from(sell) - i128::from(plan.moved);
    let size = u64::try_from(rest.unsigned_abs()).map_err(|_| RANGE)?;
    let (sell_rest, buy_rest) = if rest > 0 {
        (0, if buy_stock_fund { size } else { 0 })
    } else {
        (size, 0)
    };
    // Below the band spare cash buys the benchmark fund before any bond lot is sold.
    let from_cash = spare.min(buy_rest);
    let (need, short) = (from_cents(sell_rest), from_cents(buy_rest - from_cash));

    // Step 1 below the band: bonds closest to their cost pay for the benchmark fund.
    let mut bond_sales = vec![];
    let mut bonds = Bonds::new(request.lots.iter().filter(|lot| lot.bond).collect(), kept);
    let bonds_sold = bonds.sell(request.as_of, short, Reason::Band, &mut bond_sales)?;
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
                    whole: lot.quantity.floor(),
                    part: lot.quantity - lot.quantity.floor(),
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

    let mut direct: BTreeMap<Symbol, Vec<usize>> = BTreeMap::new();
    for (at, lot) in held.iter().enumerate() {
        if lot.company.is_some() {
            direct.entry(lot.symbol.clone()).or_default().push(at);
        }
    }
    for lots in direct.values_mut() {
        let walk = Walk::new(lots.iter().map(|at| held[*at].offered), request.as_of)?;
        *lots = walk.order().iter().map(|at| lots[*at]).collect();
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
            left: unsold(held, &skipped),
            pieces: held
                .iter()
                .filter(|lot| lot.company.is_some() && !skipped.contains(&lot.symbol))
                .map(|lot| lot.symbol.clone())
                .collect(),
            sales: vec![],
            unreachable: BTreeSet::new(),
            exchange: buy_stock_fund,
            ran_out: Short::default(),
            exits: stock_exits(held, kept),
            walk: None,
        };
        if !request.review {
            break run;
        }
        run.band()?;
        run.company_limit();
        run.excess();
        // Selling excess for the benchmark fund moves every company a little:
        // look again so that none is left outside the limit.
        run.company_limit();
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
    // for the benchmark fund) stays for the purchase of stock. While the cash
    // after the sales' own fees is still short, bond lots closest to their
    // cost are sold for the rest, in whole shares but for full exits; when
    // they run out the purchase of stock gives way, and stock lots closest to
    // their cost are sold only for the cash to keep itself. A symbol left out
    // as an excess sale below the minimum is offered again.
    let reviewed = run.sales.len();
    let mut cash_bond_sales = vec![];
    let mut for_stock = 0;
    if short_of_keep {
        for (at, lot) in run.held.iter().enumerate() {
            if skipped.contains(&lot.symbol) {
                run.left.insert(at, lot.whole);
            }
        }
        let set_aside = if !buy_stock_fund {
            0
        } else {
            let (_, book) = booked(bond_sales.iter().chain(&run.sales).cloned().collect())?;
            let (mut gross, mut out) = (
                0u128,
                u128::from(cents(book.spread)?) + u128::from(cents(stock_sold.min(need))?),
            );
            for row in &book.rows {
                gross += u128::from(row.gross);
                out += u128::from(row.commission);
            }
            gross.saturating_sub(out)
        };
        for_stock = u64::try_from(set_aside).map_err(|_| RANGE)?;
        loop {
            let (review_sales, cash_sales) = run.sales.split_at(reviewed);
            let (_, book) = booked(
                [&bond_sales, review_sales, &cash_bond_sales, cash_sales]
                    .into_iter()
                    .flatten()
                    .cloned()
                    .collect(),
            )?;
            let (mut cash, mut out) = (
                u128::from(thresholds.opening),
                u128::from(thresholds.reserve_ceiling) + u128::from(cents(book.spread)?),
            );
            for row in &book.rows {
                cash += u128::from(row.gross);
                out += u128::from(row.commission);
            }
            if cash >= out + set_aside {
                break;
            }
            let dollars_of =
                |cents: u128| Ok::<_, &str>(from_cents(u64::try_from(cents).map_err(|_| RANGE)?));
            let wanted = dollars_of(out + set_aside - cash)?;
            let mut found =
                bonds.sell(request.as_of, wanted, Reason::Cash, &mut cash_bond_sales)?;
            let to_keep = dollars_of(out.saturating_sub(cash))?;
            if found < wanted && found < to_keep {
                if stock_lots.get().is_none() {
                    run.held = stock_lots.get_or_init(figure);
                    run.left = unsold(run.held, &skipped);
                    run.exits = stock_exits(run.held, kept);
                }
                found += run.raise(to_keep - found)?;
            }
            if found <= Decimal::ZERO {
                break;
            }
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
    // Purchases at their limit prices, with every order's fees, are sized by
    // the proved cent arithmetic on the rows the verifier will book, so that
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
        return Ok(Chosen::NoTrade(NoTrade::FeesAboveCash));
    };
    // An account that opens short pays for purchases only with what the sales
    // raise beyond the cash to keep: nothing while it is still short.
    let funded = if short_of_keep {
        power_over(thresholds.reserve_ceiling).unwrap_or(0)
    } else {
        least
    };
    // Spare cash not spent below the band buys the benchmark fund while stock,
    // at the marks after the steps above, is under the policy's target; the
    // rest buys the bond fund.
    // Either part stays cash when its fund is barred.
    let (stock_cash, bond_cash) = if spare > from_cash {
        let target = exact_units(section.target, 6)
            .and_then(|units| u32::try_from(units).ok())
            .ok_or(MILLIONTHS)?;
        let stock_now = cents(stock + sheltered + into_stock - stock_sold.min(need))?;
        let under = outside(household_cents, stock_now, target, MILLION);
        let stock_cash = (spare - from_cash).min(under);
        (
            if buy_stock_fund { stock_cash } else { 0 },
            if buy_bond_fund {
                spare - from_cash - stock_cash
            } else {
                0
            },
        )
    } else {
        (0, 0)
    };
    let cash_to_stock = from_cents(from_cash + stock_cash);
    let cash_to_bond = from_cents(bond_cash);
    let mut fees_cents = sale_spread;
    for row in &sale_book.rows {
        fees_cents += row.commission;
    }
    let mut power = funded;
    let mut unspent = stock_sold + bonds_sold + cash_to_stock + cash_to_bond;
    let mut buys = vec![];
    let mut stock_shares = Decimal::ZERO;
    for (quote, symbol, is_stock) in [
        (&request.bond_buy, &section.bond_fund, false),
        (&request.stock_buy, &section.stock_fund, true),
    ] {
        // The bond fund takes the band's need and its part of the spare cash;
        // the stock fund what the steps' sales raised at the marks and the
        // spare cash, less the bond purchase. A barred fund's part stays cash.
        let wanted = if is_stock {
            unspent
        } else {
            stock_sold.min(need) + cash_to_bond
        };
        if !can(symbol) {
            if !is_stock {
                unspent -= wanted;
            }
            continue;
        }
        let most = (wanted / quote.mark)
            .floor()
            .max(Decimal::ZERO)
            .to_u64()
            .ok_or("a purchase exceeds the share book")?;
        let limit = limit_cents(quote.mark, section.fees.limit_buffer)?;
        let priced = cash_rows::quote(0, quote.mark, limit, most)?;
        // In an account that opens short the bond fund leaves what is set
        // aside for the purchase of stock.
        let within = if is_stock {
            power
        } else {
            power.saturating_sub(for_stock)
        };
        let bought = cash::size(within, &priced, &charges).ok_or(RANGE)?;
        power = cash::remaining(power, &bought).ok_or(RANGE)?;
        if bought.shares == 0 {
            continue;
        }
        let shares = Decimal::from(bought.shares);
        fees_cents += bought.row.commission + bought.spread;
        unspent -= shares * quote.mark;
        if is_stock {
            stock_shares = shares;
        }
        buys.push(Purchase {
            symbol: symbol.clone(),
            shares,
            mark: quote.mark,
            limit: dollars(limit),
            mark_value_usd: dollars(bought.row.marked),
            limit_value_usd: dollars(bought.row.limit),
            commission_usd: dollars(bought.row.commission),
            spread_usd: dollars(bought.spread),
        });
    }
    let refused = screen.refused_sales(request, &sells, &sale_book.rows, &buys)?;
    if !refused.is_empty() {
        return Ok(Chosen::Refused(Refused {
            lots: refused,
            sold: sells.iter().map(|sale| sale.lot).collect(),
            exhausted: Exhausted::of(run.ran_out, bonds.ran_out),
        }));
    }
    screen.purchases_pass(request, &buys)?;
    // The cash at the close, at the limit prices: the cash after the sales
    // and their fees, less what the purchases took of the buying power.
    let (cash_raised, cash_short) = if short_of_keep {
        let after_sales = if sells.is_empty() {
            thresholds.opening
        } else {
            thresholds.protected() + least
        };
        let closing = after_sales - (funded - power);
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
    for turn in turns(request, plan, &last, &mut still)? {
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
        band_usd: from_cents(sell) + from_cents(buy_stock),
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
    Ok(Chosen::Basket(Box::new(Basket {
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
    })))
}
