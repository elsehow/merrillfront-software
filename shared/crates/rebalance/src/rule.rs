//! One basket by rule, with no search.
//!
//! What is sold, bought, exchanged and withdrawn is decided by the proved
//! `books::decide::decide`: one request has one right basket
//! (`shared/spec/Merrillfront/Simulator/Funding/HouseholdRule.lean`). This
//! module turns the request into its cents, share units and offered lots, and
//! the answer back into orders.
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
//! The rule sells in four steps, in this order. What it sells of stock is the
//! proved `books::companies::trim` (`OneBasketCompanies.lean`, beside the
//! file above):
//!
//! 1. Band. When stock is outside its band the household trades to the
//!    destination. Above the band it sells stock and buys the bond fund; below
//!    it sells bonds and buys the benchmark fund. The stock sold is what
//!    removes excess most cheaply, whatever the price, and past the last such
//!    lot the lots closest to their cost; no more than the band needs.
//! 2. Excess. More stock is sold, and the benchmark fund bought, only while a
//!    sale carries no more gain or loss per dollar of excess it removes than
//!    the stated price.
//! 3. Small orders. A security of which the steps so far sell less than an
//!    order is worth is left out, once. When the band is then short, it sells
//!    more of the securities still in the basket, chosen as in step 1; only
//!    when those run out does it sell of one other, the one that brings the
//!    most of what is missing. That order can be a small one; and when it is
//!    not enough the band stays short.
//! 4. Company limit. A company still further from its policy target than the
//!    limit, above or below, is brought back to the limit whatever the gain,
//!    the furthest first. This is the company review's own measure, so a
//!    basket that leaves no company outside the limit here passes that review
//!    at the marks. A company no offered lot can move is named, and the
//!    basket stands.
//!
//! Each of these sales is of the lot with the least gain or loss, and cost of
//! trading, per dollar it moves, so lots near their cost in the holdings
//! furthest above target go first. It moves a company by what the lot holds of
//! it beyond what the benchmark fund bought instead does. A directly held
//! stock is sold for excess no further than its company is above its target.
//! Shares are whole, but for a full exit.
//!
//! Closest to cost. A walk of the bond lots or of the stock lots reaches them in
//! one proved order (`books::choice::reached_before`): by the gain or loss at the mark, unsigned,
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
    self, Opening, SHARE_UNIT, Schedule, Securities, Sold, dollars, limit_cents, money, sale_rows,
};
use crate::gate::{self, Index, Losses, Purchases};
use crate::policy::{RebalancingRule, TAXABLE};
use books::basket::{Bought, HeldLot};
use books::broker_cash as cash;
use books::choice::{self, Raised};
use books::companies::{Companies, Terms};
use books::decide::{self, Decision, Shelter};
use chrono::{Datelike, Days, NaiveDate};
use domain::AssetClass;
use domain::currency::Currency;
use domain::symbol::Symbol;
use portfolio::units::{cents, exact_units, from_cents, shares};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tax::us::cap_gains::long_term_anniversary;
use tax_optimize::asset_location::AllocationWeight;
use tax_optimize::composition::{MarkedHolding, ProjectionRequest, project};

mod build;
#[cfg(test)]
pub(crate) mod tests;
mod walk;

pub use build::PooledHousehold;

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
    /// Whether a walk over the offered lots of stock, and of bonds, reached
    /// their end while it still looked for a lot to sell, in this basket or
    /// in the first choice the gate refused before it.
    pub exhausted: Exhausted,
    /// The securities sold of which the loss check was told that a sale could
    /// be at a loss, in US dollars and in Canadian: no other sale is booked at
    /// one.
    #[serde(skip)]
    pub could_lose: BTreeMap<String, [bool; 2]>,
    /// The lots chosen before others were: those an order of which was left out
    /// for being small, and those the first choice sold or left out, when the
    /// gate refused it and this is the second.
    #[serde(skip)]
    pub first_choice: Vec<usize>,
}

/// For each sleeve, whether a walk over its offered lots, closest to their
/// cost first, reached the end of them while it still wanted to sell: the
/// band's or the cash step's walk over the stock lots, the band's over those of
/// the securities that stay when small orders are left out, or a walk over the bond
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

impl Exhausted {
    /// The most dollars of sales a walk of each sleeve still wanted when its
    /// lots ran out, if one did.
    fn of(stock_usd: Decimal, bonds_usd: Decimal) -> Self {
        Exhausted {
            stock: !stock_usd.is_zero(),
            bonds: !bonds_usd.is_zero(),
            stock_usd,
            bonds_usd,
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
        let direct = &request.projection.book.direct;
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

/// The household's settings in the integers of the proved rule, its sheltered
/// accounts by their places in the request.
fn settings(request: &Request) -> Result<choice::Settings, String> {
    let section = &request.rebalancing_rule;
    let place = |name: &String| request.sheltered.iter().position(|a| a.name == *name);
    let order = |names: &[String]| -> Result<Vec<usize>, String> {
        let places = names.iter().map(place).collect::<Option<_>>();
        places.ok_or("a sheltered order names an account the request does not state".into())
    };
    let mut turns = section.cash_order.split(|name| name == TAXABLE);
    let mut next = || -> Vec<usize> {
        let names = turns.next().unwrap_or_default();
        names.iter().filter_map(place).collect()
    };
    let keep = cash_to_keep(section, request.cash_needed_usd)?;
    Ok(choice::Settings {
        band: section.band.millionths().ok_or(MILLIONTHS)?,
        // A run in which no cash is invested does not read the target.
        target: if section.invest_cash || request.review && !request.sheltered.is_empty() {
            millionths(section.target)?
        } else {
            0
        },
        invest_cash: section.invest_cash,
        keep: Opening::new(request.cash_usd, keep)?.reserve_ceiling,
        charges: schedule(section).charges()?,
        buy_stock_order: order(&section.sheltered.buy_stock_order)?,
        sell_stock_order: order(&section.sheltered.sell_stock_order)?,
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
    let (household, stock, _) = totals(&request.projection);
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
        for (at, trade) in plan.trades()?.iter().enumerate() {
            for fund in [0, 1] {
                if trade[fund] > 0 {
                    once(&mut bought, sheltered(at, fund));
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
        let small: BTreeSet<String> = (basket.below_minimum.drain(..))
            .chain(first.below_minimum)
            .collect();
        basket.below_minimum = small.into_iter().collect();
        let sold = first.sells.iter().map(|sale| sale.lot);
        basket.first_choice.extend(sold.chain(first.first_choice));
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
    let mut trades = plan.trades()?;
    for (account, trade) in request.sheltered.iter().zip(&trades) {
        if trade[0] != 0 {
            symbols.insert(Symbol::new(account.stock.symbol.as_str()));
        }
    }
    for lot in request.lots.iter().filter(|lot| !lot.bond) {
        symbols.insert(Symbol::new(lot.symbol.as_str()));
    }
    let look = look(&request.projection, &symbols)?;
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
    // orders of a run are numbered by security, over both. A security with a
    // lot that waits for the long-term rate is never exited.
    let mut securities = Securities::new();
    for lot in &request.lots {
        let next = securities.len();
        securities.entry(lot.symbol.as_str()).or_insert(next);
    }
    let (wait, held_back) = waiting(request)?;
    let waits = |lot: &&Lot| wait.contains(&lot.lot);
    let mut kept = kept.clone();
    kept.extend(
        request
            .lots
            .iter()
            .filter(waits)
            .map(|lot| lot.symbol.clone()),
    );
    let sleeve = |bond: bool| {
        let lots = (request.lots.iter()).filter(|lot| lot.bond == bond && !waits(lot));
        walk::offers(lots, &securities, &kept, request.as_of)
    };
    let ((bonds, bond_offers), (stocks, stock_offers)) = (sleeve(true)?, sleeve(false)?);

    // The request in the integers of the proved rule. Only a review reads the
    // companies. A fund the gate bars has no quote.
    let section = &request.rebalancing_rule;
    let (companies, account_funds) = if request.review {
        let policy = request.projection.allocation.equity.value() * household;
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
    let quoted = |symbol: &String, fund: &Quote| -> Result<Option<cash::Quote>, &str> {
        let limit = |fund: &Quote| limit_cents(fund.mark, section.fees.limit_buffer);
        let buys = barred.iter().all(|barred| barred.symbol != *symbol);
        buys.then(|| cash_rows::quote(0, fund.mark, limit(fund)?, 0))
            .transpose()
    };
    let stock_fund = quoted(&section.stock_fund, &request.stock_buy)?;
    let cash_usd = cents(request.cash_usd)?;
    let decided = decide::decide(decide::Request {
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
            cap: (request.max_company_drift_weight)
                .map(|weight| cents(weight * household))
                .transpose()?,
            buys: stock_fund.is_some(),
        },
        companies,
        stock_fund,
        bond_fund: quoted(&section.bond_fund, &request.bond_buy)?,
    });
    let Decision {
        shelter,
        opening,
        review,
        cash,
        purchases,
    } = match decided {
        decide::Answer::Basket(decision) => decision,
        decide::Answer::Charges => return Ok(Err(NoTrade::FeesAboveCash)),
        decide::Answer::Unfit => return Err("the settings or the lots are out of order".into()),
        decide::Answer::TooLarge => return Err(RANGE.into()),
    };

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
    let lots: BTreeMap<usize, &Lot> = request.lots.iter().map(|lot| (lot.lot, lot)).collect();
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
    let sale_book = sale_rows(&sold, &schedule(section))?;

    let mut fees_cents = cents(sale_book.spread)?;
    for row in &sale_book.rows {
        fees_cents += row.commission;
    }
    let mut buys = vec![];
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
    }
    let stock_shares = Decimal::from(bills.stock.map_or(0, |bought| bought.shares));
    screen.purchases_pass(request, &buys)?;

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
    let left_out = || {
        let chosen = trimmed.chosen.iter().zip(&trimmed.excess);
        (stocks.iter().zip(chosen))
            .filter(|(_, (chosen, stays))| chosen > stays)
            .map(|(lot, _)| *lot)
    };
    let small: BTreeSet<&String> = left_out().map(|lot| &lot.symbol).collect();
    // What the band sells of the securities that stay, before of another.
    let stay: BTreeSet<usize> = (stock_offers.iter().zip(&trimmed.excess))
        .filter(|(_, units)| **units > 0)
        .map(|(offer, _)| offer.security)
        .collect();
    let of_basket: Vec<u64> = (stock_offers.iter().zip(&trimmed.enough))
        .map(|(offer, units)| units * u64::from(stay.contains(&offer.security)))
        .collect();
    let beyond = look.names.iter().zip(&trimmed.beyond);
    let missing = |offers, sold, wanted, raised: &Raised| {
        let missing = walk::missing(offers, sold, wanted)?;
        Ok::<_, String>(missing.max(from_cents(raised.short)))
    };
    let basket = Basket {
        schema_version: 1,
        rebalancing_rule_sha256: request.rebalancing_rule.sha256(),
        first_choice: left_out().map(|lot| lot.lot).collect(),
        below_minimum: small.into_iter().cloned().collect(),
        outside_company_limit: (beyond.filter(|(_, beyond)| **beyond))
            .map(|(name, _)| name.clone())
            .collect(),
        exhausted: Exhausted::of(
            missing(&stock_offers, &of_basket, asked.stock, &cash.stocks)?,
            missing(&bond_offers, &review.bonds, asked.bonds, &cash.bonds)?,
        ),
        sells,
        buys,
        exchanges,
        withdrawals,
        measures,
        held_back,
        barred: barred.to_vec(),
        could_lose: BTreeMap::new(),
    };
    Ok(Ok((Box::new(basket), sale_book.rows)))
}
