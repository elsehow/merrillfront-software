//! The household's rule: one basket for one request.
//!
//! [`decide`] carries out the steps of `choice` and `companies` in the order a
//! person would: the sheltered accounts invest their cash and exchange toward
//! the band; those named first give what the taxable account lacks of the cash
//! to keep; the review sells for the band, for excess and for the cap; more is
//! sold when cash is still short; and what the review sold, with the spare
//! cash, buys the two funds. The accounts named last give what is then missing.
//! `../Merrillfront/Simulator/Funding/HouseholdRule.lean` states the rule in
//! words and in Lean, and proves that a request has one right basket;
//! `HouseholdRuleDecides.lean` beside it, that this is it.
//!
//! No function here can panic or overflow.

use crate::broker_cash::{narrow, Quote};
use crate::choice::{
    asked, book, exchange, invest, joined, purchases, raise, reached_before, sell_down, set_aside,
    shift, split_spare, turns, Asked, Bills, Offer, Raised, Settings, Sheltered, Sold, Spend, Turn,
    CENT,
};
use crate::companies::{add_part, remaining, trim, with, worth_all, Companies, Terms, Trimmed};
use crate::rounding::nearest;

/// What the household asks, in whole cents and share units.
pub struct Request {
    /// The share units in one share.
    pub unit: u64,
    pub settings: Settings,
    /// The household, its stock and the taxable account's cash.
    pub household: u64,
    pub stock: u64,
    pub cash: u64,
    /// Whether this run reviews the mix.
    pub review: bool,
    pub accounts: Vec<Sheltered>,
    /// What a dollar of each account's stock fund holds of each company, in
    /// parts of `companies::WHOLE`.
    pub account_funds: Vec<Vec<u64>>,
    /// The lots that may be sold, each sleeve's in the order of its walk.
    pub bonds: Vec<Offer>,
    pub stocks: Vec<Offer>,
    /// What a review asks, and what the stock is made of before anything moves.
    pub terms: Terms,
    pub companies: Companies,
    /// The funds the taxable account buys; none of one that a recent loss bars.
    pub stock_fund: Option<Quote>,
    pub bond_fund: Option<Quote>,
}

/// What the sheltered accounts trade among their own funds.
pub struct Shelter {
    /// What the cash of each buys, of stock and of bonds.
    pub bought: Vec<(u64, u64)>,
    /// The household's stock with it.
    pub stock: u64,
    /// The band's shift, to sell or to buy; what each account of the order
    /// exchanges toward it; and what they leave of it.
    pub sell: u64,
    pub buy: u64,
    pub exchanged: Vec<u64>,
    pub left: u64,
    /// The accounts after these trades.
    pub after: Vec<Sheltered>,
}

/// What the accounts named first give, and what that leaves: the cash that the
/// taxable account is to keep, and the cash beyond it that may be spent.
pub struct Opening {
    pub first: Vec<Turn>,
    pub keep: u64,
    pub spare: u64,
}

/// What the band asks, and what a run sells for it and for the companies.
pub struct Review {
    pub asked: Asked,
    pub bonds: Vec<u64>,
    pub stocks: Trimmed,
}

/// What is sold beyond the review for the cash to keep, and what that leaves
/// missing of what it was sold for.
pub struct Cash {
    /// The cents set aside for the review's purchase of stock.
    pub aside: u64,
    pub bonds: Raised,
    pub stocks: Raised,
    /// All that is sold of each lot.
    pub sold_bonds: Vec<u64>,
    pub sold_stocks: Vec<u64>,
}

/// What is bought, and what the accounts named last give.
pub struct Purchases {
    pub spend: Spend,
    pub bills: Bills,
    /// The cash at the close, before `last`.
    pub closing: u64,
    pub last: Vec<Turn>,
    /// The cents of the cash to keep that no account could give.
    pub short: u64,
}

/// The basket, by the steps that made it.
pub struct Decision {
    pub shelter: Shelter,
    pub opening: Opening,
    pub review: Review,
    pub cash: Cash,
    pub purchases: Purchases,
}

/// The rule's answer. It refuses a request that is not fit: one whose lots are
/// not in order, or whose settings contradict each other. There is no basket
/// when the sales' charges come to more than there is beyond the cash to keep.
/// The last is a request with a figure too large, or a name of no account.
pub enum Answer {
    /// The request as it was, and its basket.
    Basket(Request, Decision),
    Unfit,
    Charges,
    TooLarge,
}

/// Whether each of `offers` is reached before the next.
fn in_order(offers: &[Offer]) -> bool {
    let mut fine = true;
    let mut i = 1;
    while i < offers.len() {
        fine = fine && reached_before(offers[i - 1].rank, offers[i].rank);
        i += 1;
    }
    fine
}

/// Whether a request is fit to be decided.
fn fit(r: &Request) -> bool {
    let band = r.settings.band;
    r.unit > 0
        && band[0] <= band[1]
        && band[1] <= band[2]
        && band[2] <= band[3]
        && band[3] <= 1_000_000
        && r.settings.target <= 1_000_000
        && r.terms.buys == r.stock_fund.is_some()
        && in_order(&r.bonds)
        && in_order(&r.stocks)
}

/// No purchase in any account.
fn idle(accounts: &[Sheltered]) -> Vec<(u64, u64)> {
    let mut none: Vec<(u64, u64)> = Vec::new();
    let mut i = 0;
    while i < accounts.len() {
        none.push((0, 0));
        i += 1;
    }
    none
}

/// The cents that `account` gives, when each of `places` gives those of `cents`
/// beside it.
fn given_by(places: &[usize], cents: &[u64], account: usize) -> Option<u64> {
    let mut sum = 0u64;
    let mut i = 0;
    while i < places.len() && i < cents.len() {
        if places[i] == account {
            let Some(more) = sum.checked_add(cents[i]) else {
                return None;
            };
            sum = more;
        }
        i += 1;
    }
    Some(sum)
}

/// An account once its cash has `bought` stock and bonds and it has exchanged
/// `moved` cents: of stock for bonds when the band `sells`, else of bonds.
fn trades(a: Sheltered, bought: (u64, u64), sells: bool, moved: u64) -> Option<Sheltered> {
    let Some(cash) = a.cash.checked_sub(bought.0) else {
        return None;
    };
    let Some(cash) = cash.checked_sub(bought.1) else {
        return None;
    };
    let Some(stock) = a.stock.checked_add(bought.0) else {
        return None;
    };
    let Some(bond) = a.bond.checked_add(bought.1) else {
        return None;
    };
    let (from, to) = if sells { (stock, bond) } else { (bond, stock) };
    let Some(from) = from.checked_sub(moved) else {
        return None;
    };
    let Some(to) = to.checked_add(moved) else {
        return None;
    };
    let (stock, bond) = if sells { (from, to) } else { (to, from) };
    Some(Sheltered {
        cash,
        stock,
        bond,
        withheld: a.withheld,
        buys_stock: a.buys_stock,
        buys_bonds: a.buys_bonds,
    })
}

/// The accounts once each has traded.
fn traded(
    accounts: &[Sheltered],
    bought: &[(u64, u64)],
    sells: bool,
    order: &[usize],
    exchanged: &[u64],
) -> Option<Vec<Sheltered>> {
    if bought.len() != accounts.len() {
        return None;
    }
    let mut after: Vec<Sheltered> = Vec::new();
    let mut i = 0;
    while i < accounts.len() {
        let Some(moved) = given_by(order, exchanged, i) else {
            return None;
        };
        let Some(account) = trades(accounts[i], bought[i], sells, moved) else {
            return None;
        };
        after.push(account);
        i += 1;
    }
    Some(after)
}

/// What the accounts of `order` exchange toward `whole` cents of the band's
/// shift, what they leave of it, and the accounts once all have traded.
fn moves(
    accounts: &[Sheltered],
    bought: &[(u64, u64)],
    order: &[usize],
    sells: bool,
    whole: u64,
) -> Option<(Vec<u64>, u64, Vec<Sheltered>)> {
    let Some((exchanged, left)) = exchange(accounts, bought, order, sells, whole) else {
        return None;
    };
    let Some(after) = traded(accounts, bought, sells, order, &exchanged) else {
        return None;
    };
    Some((exchanged, left, after))
}

/// What the accounts' cash buys, and the household's stock with it, when it is
/// `spent`; nothing when not.
fn invested(
    settings: &Settings,
    accounts: &[Sheltered],
    household: u64,
    stock: u64,
    spent: bool,
) -> Option<(Vec<(u64, u64)>, u64)> {
    if spent {
        invest(accounts, household, stock, settings.target)
    } else {
        Some((idle(accounts), stock))
    }
}

/// What the accounts exchange toward a shift of the band, to `sell` or to `buy`.
fn exchanges(
    settings: &Settings,
    accounts: &[Sheltered],
    bought: &[(u64, u64)],
    sell: u64,
    buy: u64,
) -> Option<(Vec<u64>, u64, Vec<Sheltered>)> {
    if sell > 0 {
        moves(accounts, bought, &settings.sell_stock_order, true, sell)
    } else {
        moves(accounts, bought, &settings.buy_stock_order, false, buy)
    }
}

/// The shift the band asks of a review; none of another run.
fn shifts(settings: &Settings, household: u64, stock: u64, review: bool) -> (u64, u64) {
    if review {
        shift(settings.band, household, stock)
    } else {
        (0, 0)
    }
}

/// What the sheltered accounts trade: in a review, or when spare cash is
/// invested, their cash buys their funds; then, in a review, those of the
/// order exchange toward the band.
pub fn shelter(
    settings: &Settings,
    accounts: &[Sheltered],
    household: u64,
    before: u64,
    review: bool,
) -> Option<Shelter> {
    let spent = review || settings.invest_cash;
    let Some((bought, stock)) = invested(settings, accounts, household, before, spent) else {
        return None;
    };
    let (sell, buy) = shifts(settings, household, stock, review);
    let moved = exchanges(settings, accounts, &bought, sell, buy);
    let Some((exchanged, left, after)) = moved else {
        return None;
    };
    Some(Shelter {
        bought,
        stock,
        sell,
        buy,
        exchanged,
        left,
        after,
    })
}

/// The accounts that `places` names.
fn named(accounts: &[Sheltered], places: &[usize]) -> Option<Vec<Sheltered>> {
    let mut found: Vec<Sheltered> = Vec::new();
    let mut i = 0;
    while i < places.len() {
        if places[i] >= accounts.len() {
            return None;
        }
        found.push(accounts[places[i]]);
        i += 1;
    }
    Some(found)
}

/// What `turns` bring to the taxable account.
fn net(turns: &[Turn]) -> Option<u64> {
    let mut sum = 0u64;
    let mut i = 0;
    while i < turns.len() {
        let Some(more) = sum.checked_add(turns[i].net) else {
            return None;
        };
        sum = more;
        i += 1;
    }
    Some(sum)
}

/// What `places` of the accounts give toward `need`, and what is then missing.
fn give(after: &[Sheltered], places: &[usize], need: u64) -> Option<(Vec<Turn>, u64)> {
    let Some(accounts) = named(after, places) else {
        return None;
    };
    turns(&accounts, need)
}

/// The accounts named first give what the taxable account opens short of.
fn opens(settings: &Settings, after: &[Sheltered], cash: u64) -> Option<Opening> {
    let need = settings.keep.saturating_sub(cash);
    let Some((first, _)) = give(after, &settings.cash_first, need) else {
        return None;
    };
    let Some(arrives) = net(&first) else {
        return None;
    };
    let keep = settings.keep.saturating_sub(arrives);
    let spare = if settings.invest_cash {
        cash.saturating_sub(keep)
    } else {
        0
    };
    Some(Opening { first, keep, spare })
}

/// The stock each of `turns` sells.
fn stock_given(turns: &[Turn]) -> Vec<u64> {
    let mut all: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < turns.len() {
        all.push(turns[i].stock);
        i += 1;
    }
    all
}

/// What a cent is of company `k`, given its parts; of any stock, when `k` is
/// none.
fn part(parts: &[u64], k: Option<usize>) -> Option<u64> {
    match k {
        None => Some(1),
        Some(k) => {
            if k < parts.len() {
                Some(parts[k])
            } else {
                None
            }
        }
    }
}

/// `sums`, of what the household's sheltered accounts have and had of company
/// `k`, with account `i`: its stock as in `after`; and its stock before, with
/// what it `gave` of it since.
fn stands_with(
    r: &Request,
    after: &[Sheltered],
    gave: &[u64],
    k: Option<usize>,
    i: usize,
    sums: (u128, u128),
) -> Option<(u128, u128)> {
    if i >= after.len() || i >= r.accounts.len() || i >= r.account_funds.len() {
        return None;
    }
    let Some(weight) = part(&r.account_funds[i], k) else {
        return None;
    };
    let Some(gives) = given_by(&r.settings.cash_first, gave, i) else {
        return None;
    };
    let Some(has) = add_part(sums.0, after[i].stock, weight) else {
        return None;
    };
    let Some(had) = add_part(sums.1, r.accounts[i].stock, weight) else {
        return None;
    };
    let Some(had) = add_part(had, gives, weight) else {
        return None;
    };
    Some((has, had))
}

/// `start`, with what the sheltered accounts have of company `k` more than
/// before.
fn moved_stock(
    r: &Request,
    after: &[Sheltered],
    gave: &[u64],
    k: Option<usize>,
    start: u128,
) -> Option<u128> {
    let mut sums = (start, 0u128);
    let mut i = 0;
    while i < r.accounts.len() {
        let Some(more) = stands_with(r, after, gave, k, i, sums) else {
            return None;
        };
        sums = more;
        i += 1;
    }
    Some(sums.0.saturating_sub(sums.1))
}

/// What the household has of company `k`, or of stock, once the sheltered
/// accounts are as in `after`, those named first have given `gave` cents of
/// their stock, and `bought` cents have gone into the benchmark. It had
/// `before`.
fn stands(
    r: &Request,
    after: &[Sheltered],
    gave: &[u64],
    bought: u64,
    before: u128,
    k: Option<usize>,
) -> Option<u128> {
    let Some(weight) = part(&r.companies.benchmark, k) else {
        return None;
    };
    let Some(start) = add_part(before, bought, weight) else {
        return None;
    };
    moved_stock(r, after, gave, k, start)
}

/// What the household has of each company then.
fn each_stands(r: &Request, after: &[Sheltered], gave: &[u64], bought: u64) -> Option<Vec<u128>> {
    let mut all: Vec<u128> = Vec::new();
    let mut k = 0;
    while k < r.companies.has.len() {
        let Some(has) = stands(r, after, gave, bought, r.companies.has[k], Some(k)) else {
            return None;
        };
        all.push(has);
        k += 1;
    }
    Some(all)
}

/// Nothing sold of any lot of a sleeve.
fn nothing(offers: &[Offer]) -> Raised {
    Raised {
        sold: vec![0; offers.len()],
        short: 0,
    }
}

/// What of the band's shift the sheltered accounts moved.
fn moved(shelter: &Shelter) -> Option<u64> {
    if shelter.sell > 0 {
        shelter.sell.checked_sub(shelter.left)
    } else {
        shelter.buy.checked_sub(shelter.left)
    }
}

/// What the band asks of the taxable account.
fn asks(shelter: &Shelter, spare: u64, buys: bool) -> Option<Asked> {
    let Some(moved) = moved(shelter) else {
        return None;
    };
    asked((shelter.sell, shelter.buy), moved, spare, buys)
}

/// The bonds the band sells.
fn band_bonds(r: &Request, cents: u64) -> Option<Vec<u64>> {
    let Some(need) = (cents as u128).checked_mul(CENT) else {
        return None;
    };
    sell_down(&r.bonds, r.unit, need)
}

/// The cents the band puts into the benchmark: spare cash, and the bonds sold.
fn into_stock(r: &Request, cash: u64, bonds: &[u64]) -> Option<u64> {
    let Some(worth) = worth_all(&r.bonds, bonds) else {
        return None;
    };
    let Some(cents) = narrow(worth / CENT) else {
        return None;
    };
    cash.checked_add(cents)
}

/// The household's stock when the review reads it.
fn stock_stands(r: &Request, after: &[Sheltered], gave: &[u64], bought: u64) -> Option<u64> {
    let before = r.companies.stock as u128;
    let Some(stock) = stands(r, after, gave, bought, before, None) else {
        return None;
    };
    narrow(stock)
}

/// A request with its companies as the review finds them; and what the household
/// had of each, and of stock, before.
struct Found {
    r: Request,
    had: Vec<u128>,
    had_stock: u64,
}

/// The request as it was.
fn unread(found: Found) -> Request {
    let mut r = found.r;
    r.companies.has = found.had;
    r.companies.stock = found.had_stock;
    r
}

/// `request` with its companies as the review finds them.
fn reads(request: Request, after: &[Sheltered], first: &[Turn], bought: u64) -> Option<Found> {
    let mut r = request;
    let gave = stock_given(first);
    let Some(has) = each_stands(&r, after, &gave, bought) else {
        return None;
    };
    let Some(stock) = stock_stands(&r, after, &gave, bought) else {
        return None;
    };
    let had = r.companies.has;
    let had_stock = r.companies.stock;
    r.companies.has = has;
    r.companies.stock = stock;
    Some(Found { r, had, had_stock })
}

/// What the review sells of stock, `need` cents of it for the band; nothing in
/// another run.
fn trims(r: &Request, need: u64) -> Option<Trimmed> {
    if r.review {
        trim(&r.companies, &r.terms, &r.stocks, r.unit, need)
    } else {
        Some(Trimmed {
            band: nothing(&r.stocks).sold,
            chosen: nothing(&r.stocks).sold,
            excess: nothing(&r.stocks).sold,
            enough: nothing(&r.stocks).sold,
            sold: nothing(&r.stocks).sold,
            beyond: Vec::new(),
        })
    }
}

/// What the band asks, and what the review sells; and the request with its
/// companies as the review finds them.
fn reviews(request: Request, shelter: &Shelter, opening: &Opening) -> Option<(Found, Review)> {
    let Some(asked) = asks(shelter, opening.spare, request.stock_fund.is_some()) else {
        return None;
    };
    let Some(bonds) = band_bonds(&request, asked.bonds) else {
        return None;
    };
    let Some(bought) = into_stock(&request, asked.cash, &bonds) else {
        return None;
    };
    let Some(found) = reads(request, &shelter.after, &opening.first, bought) else {
        return None;
    };
    let Some(stocks) = trims(&found.r, asked.stock) else {
        return None;
    };
    let review = Review {
        asked,
        bonds,
        stocks,
    };
    Some((found, review))
}

/// The orders of a run, one a security, that sell so much of each lot.
pub(crate) fn orders(r: &Request, bonds: &[u64], stocks: &[u64]) -> Option<Vec<Sold>> {
    if bonds.len() != r.bonds.len() || stocks.len() != r.stocks.len() {
        return None;
    }
    let none = vec![Sold { units: 0, worth: 0 }; r.companies.of.len()];
    let Some(some) = joined(&r.bonds, bonds, &none) else {
        return None;
    };
    joined(&r.stocks, stocks, &some)
}

/// What is sold of what is left of `offers` for `cash` to reach `keep`, beside
/// `orders`; nothing when it is not `wanted`.
fn raises(
    r: &Request,
    offers: &[Offer],
    sold: &[u64],
    orders: &[Sold],
    keep: u64,
    wanted: bool,
) -> Option<Raised> {
    if !wanted {
        return Some(nothing(offers));
    }
    let Some(left) = remaining(offers, sold) else {
        return None;
    };
    raise(&left, r.unit, orders, r.cash, keep, &r.settings.charges)
}

/// What is for bonds of the stock the review sold.
fn for_bonds(r: &Request, review: &Review) -> Option<(u128, u128)> {
    let Some(sold) = worth_all(&r.stocks, &review.stocks.sold) else {
        return None;
    };
    let Some(need) = (review.asked.stock as u128).checked_mul(CENT) else {
        return None;
    };
    Some((sold, if sold < need { sold } else { need }))
}

/// What is set aside for the review's purchase of stock, when it is `wanted`.
fn asides(r: &Request, review: &Review, orders: &[Sold], wanted: bool) -> Option<u64> {
    if !wanted {
        return Some(0);
    }
    let Some((_, bonds)) = for_bonds(r, review) else {
        return None;
    };
    set_aside(orders, bonds, &r.settings.charges)
}

/// The bonds sold for the cash to keep and for the stock the review is to buy.
fn cash_bonds(r: &Request, keep: u64, review: &Review) -> Option<(u64, Raised)> {
    let short = r.cash < keep;
    let Some(orders) = orders(r, &review.bonds, &review.stocks.sold) else {
        return None;
    };
    let wanted = short && r.stock_fund.is_some();
    let Some(aside) = asides(r, review, &orders, wanted) else {
        return None;
    };
    let Some(goal) = keep.checked_add(aside) else {
        return None;
    };
    let Some(raised) = raises(r, &r.bonds, &review.bonds, &orders, goal, short) else {
        return None;
    };
    Some((aside, raised))
}

/// The cash with what `orders` bring, and the charges on them.
fn booked(r: &Request, orders: &[Sold]) -> Option<(u64, u64)> {
    let Some((brought, charged)) = book(&[], &[], orders, &r.settings.charges) else {
        return None;
    };
    let Some(have) = r.cash.checked_add(brought) else {
        return None;
    };
    Some((have, charged))
}

/// The stock then sold, when `bonds` leave the cash to keep uncovered.
fn cash_stocks(r: &Request, keep: u64, bonds: &[u64], sold: &[u64]) -> Option<Raised> {
    let Some(orders) = orders(r, bonds, sold) else {
        return None;
    };
    let Some((have, charged)) = booked(r, &orders) else {
        return None;
    };
    let Some(want) = keep.checked_add(charged) else {
        return None;
    };
    let wanted = r.cash < keep && have < want;
    raises(r, &r.stocks, sold, &orders, keep, wanted)
}

/// What is sold for the cash to keep when the taxable account is short of it:
/// bonds, for it and for the stock the review is to buy; and when they run out
/// stock, for the cash alone.
fn keeps(r: &Request, keep: u64, review: &Review) -> Option<Cash> {
    let Some((aside, bonds)) = cash_bonds(r, keep, review) else {
        return None;
    };
    let Some(sold_bonds) = with(&review.bonds, &bonds.sold) else {
        return None;
    };
    let Some(stocks) = cash_stocks(r, keep, &sold_bonds, &review.stocks.sold) else {
        return None;
    };
    let Some(sold_stocks) = with(&review.stocks.sold, &stocks.sold) else {
        return None;
    };
    Some(Cash {
        aside,
        bonds,
        stocks,
        sold_bonds,
        sold_stocks,
    })
}

/// The cash once every order is booked and charged; none when that is below the
/// cash to keep, or below the opening cash when that is lower.
enum Paid {
    After(u64),
    Charges,
    TooLarge,
}

fn pays(r: &Request, keep: u64, cash: &Cash) -> Paid {
    let Some(orders) = orders(r, &cash.sold_bonds, &cash.sold_stocks) else {
        return Paid::TooLarge;
    };
    let Some((have, charged)) = booked(r, &orders) else {
        return Paid::TooLarge;
    };
    let least = if r.cash < keep { r.cash } else { keep };
    if have < charged || have - charged < least {
        Paid::Charges
    } else {
        Paid::After(have - charged)
    }
}

/// The household's stock once the review is done, when spare cash is left.
fn stock_now(shelter: &Shelter, cash: u64, bonds: u128) -> Option<u64> {
    let Some(moved) = moved(shelter) else {
        return None;
    };
    let stock = if shelter.sell > 0 {
        shelter.stock.checked_sub(moved)
    } else {
        shelter.stock.checked_add(moved)
    };
    let Some(stock) = stock else {
        return None;
    };
    let Some(stock) = stock.checked_add(cash) else {
        return None;
    };
    let Some(bonds) = nearest(bonds, CENT) else {
        return None;
    };
    let Some(bonds) = narrow(bonds) else {
        return None;
    };
    Some(stock.saturating_sub(bonds))
}

/// The parts of the spare cash the band leaves that go to stock and to bonds.
fn spares(
    r: &Request,
    shelter: &Shelter,
    spare: u64,
    review: &Review,
    bonds: u128,
) -> Option<(u64, u64)> {
    let cash = review.asked.cash;
    if spare <= cash {
        return Some((0, 0));
    }
    let Some(stock) = stock_now(shelter, cash, bonds) else {
        return None;
    };
    Some(split_spare(
        r.household,
        stock,
        r.settings.target,
        spare - cash,
        r.stock_fund.is_some(),
        r.bond_fund.is_some(),
    ))
}

/// What is bought when `after` is the cash once every order is booked and
/// charged; and what the accounts named last give.
fn buys(
    r: &Request,
    shelter: &Shelter,
    opening: &Opening,
    review: &Review,
    aside: u64,
    after: u64,
) -> Option<Purchases> {
    let Some((stock_sold, bonds)) = for_bonds(r, review) else {
        return None;
    };
    let Some(bonds_sold) = worth_all(&r.bonds, &review.bonds) else {
        return None;
    };
    let Some((to_stock, to_bonds)) = spares(r, shelter, opening.spare, review, bonds) else {
        return None;
    };
    let Some(cash_to_stock) = review.asked.cash.checked_add(to_stock) else {
        return None;
    };
    let spend = Spend {
        stock_sold,
        bonds_sold,
        for_bonds: review.asked.stock,
        cash_to_stock,
        cash_to_bonds: to_bonds,
        power: after.saturating_sub(opening.keep),
        set_aside: aside,
    };
    let Some(bills) = purchases(spend, r.bond_fund, r.stock_fund, &r.settings.charges) else {
        return None;
    };
    let closing = after.saturating_sub(spend.power.saturating_sub(bills.left));
    let need = opening.keep.saturating_sub(closing);
    let Some((last, short)) = give(&shelter.after, &r.settings.cash_last, need) else {
        return None;
    };
    Some(Purchases {
        spend,
        bills,
        closing,
        last,
        short,
    })
}

/// The rule's one basket for `request`, or why there is none.
pub fn decide(request: Request) -> Answer {
    if !fit(&request) {
        return Answer::Unfit;
    }
    let sheltered = shelter(
        &request.settings,
        &request.accounts,
        request.household,
        request.stock,
        request.review,
    );
    let Some(shelter) = sheltered else {
        return Answer::TooLarge;
    };
    let Some(opening) = opens(&request.settings, &shelter.after, request.cash) else {
        return Answer::TooLarge;
    };
    let Some((found, review)) = reviews(request, &shelter, &opening) else {
        return Answer::TooLarge;
    };
    let Some(cash) = keeps(&found.r, opening.keep, &review) else {
        return Answer::TooLarge;
    };
    match pays(&found.r, opening.keep, &cash) {
        Paid::TooLarge => Answer::TooLarge,
        Paid::Charges => Answer::Charges,
        Paid::After(after) => {
            match buys(&found.r, &shelter, &opening, &review, cash.aside, after) {
                None => Answer::TooLarge,
                Some(purchases) => {
                    let decision = Decision {
                        shelter,
                        opening,
                        review,
                        cash,
                        purchases,
                    };
                    Answer::Basket(unread(found), decision)
                }
            }
        }
    }
}
