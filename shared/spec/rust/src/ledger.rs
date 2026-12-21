//! The integer state of a simulated household's account ledger, and the
//! phases that change it.
//!
//! The state is grouped so that a phase takes only the groups it changes: the
//! cash a phase moves, the year's tallies it records into, the owner's month.
//! A phase is one function over those groups. The shell converts every float
//! to the integers the function reads, and reports what it gives back.
//!
//! Written in the plain style of [`crate::postings`]: no closures and no
//! iterator adapters; a fault leaves a function by `?`, never from a loop.
#![allow(clippy::too_many_arguments)]

use crate::lots::Pick;
use crate::postings::{
    carry, draw, fee, grow as pay_out, index_bill, owe, part, payments, review_plan, spendable,
    trade, worth, Account, Fault, Lots, Rates, BOND, STOCK,
};
use crate::year::{
    accrue, add_canadian, add_pay, clear, credit, deflate_u, due, post_bill, tally_payouts, to_usd,
    Banks, Gains, Payouts, Rows, Weights,
};

/// The ledger's money: each account's cash and sheltered units, and the
/// assessed tax and costs not yet paid.
#[derive(Clone, Debug, Default)]
pub struct Cash {
    /// Each account's cash in nominal cents and, if sheltered, its stock and
    /// bond share units.
    pub accounts: Vec<Account>,
    /// Assessed tax and trading costs not yet paid, in nominal cents; a
    /// refund is negative.
    pub bill: i64,
    /// The already reported portion of `bill`, which no inflation indexes.
    pub overdue: u64,
}

/// This tax year's tallies and the losses carried into it.
#[derive(Clone, Debug, Default)]
pub struct Tallies {
    /// Realized gains in nominal cents.
    pub gains: Gains,
    /// Realized sales in nominal cents, one row for each.
    pub rows: Rows,
    /// Taxable payouts in real fine units.
    pub payouts: Payouts,
    /// Carried losses, nominal cents of their country.
    pub banks: Banks,
}

/// Where the ledger stands in the owners' tax year, and whose the cash
/// interest is.
#[derive(Clone, Debug, Default)]
pub struct Who {
    /// Month of the open tax balances. A close starts a new period.
    pub tax_month: usize,
    /// The last month the owners' ledger closed, once one has.
    pub last_closed: Option<usize>,
    /// The share units of each owner that divide the cash interest.
    pub cash_weights: [u64; 2],
}

/// The owners' gross pay this tax year, recorded month by month.
#[derive(Clone, Debug, Default)]
pub struct Pay {
    /// Each owner's pay, real cents: US, Canadian.
    pub total: [[u64; 2]; 2],
}

/// The year's income figures, which the ledger reconciles.
#[derive(Clone, Debug, Default)]
pub struct Annual {
    /// Each owner's benefits this tax year, real US cents: CPP, OAS, Social
    /// Security, governmental plan.
    pub benefits: [[u64; 4]; 2],
    /// Each owner's parental EI and qualifying top-up, real US cents.
    pub leave: [[u64; 2]; 2],
    /// The year's withholding, real US cents.
    pub withheld: u64,
}

/// What one owner's income facts come to in cents, each in its own currency.
#[derive(Clone, Copy, Debug, Default)]
pub struct Facts {
    pub withheld_usd: u64,
    pub withheld_cad: u64,
    pub parental_ei_cad: u64,
    pub top_up_cad: u64,
    pub cpp_cad: u64,
    pub oas_cad: u64,
    pub social_security_usd: u64,
    pub governmental_usd: u64,
}

/// Everything the ledger keeps as integers.
#[derive(Clone, Debug, Default)]
pub struct State {
    pub cash: Cash,
    pub tallies: Tallies,
    pub who: Who,
    pub pay: Pay,
    pub annual: Annual,
}

/// One month's growth: interest and payouts into the accounts, the bill
/// indexed, and the taxable account's payouts tallied for the year, deflated
/// at the level `after` the month's inflation (the cash interest at the level
/// `before`). `units` is what the taxable lots hold of each sleeve, `quote`
/// the price of a share before the month's return, and `weights` what divides
/// the payouts among the owners. The steps run in this order, and an earlier
/// step's changes stay when a later one gives out.
pub fn grow(
    cash: &mut Cash,
    tallies: &mut Tallies,
    taxable: usize,
    units: [u64; 2],
    quote: [u64; 2],
    rates: &Rates,
    weights: &Weights,
    before: u64,
    after: u64,
) -> Result<(), Fault> {
    let got = pay_out(&mut cash.accounts, taxable, units, quote, rates)?;
    cash.bill = index_bill(cash.bill, cash.overdue, rates.inflation)?;
    tally_payouts(&mut tallies.payouts, &got, weights, after, before)
}

/// A month's gross pay into the owners' totals: each owner's `[US, Canadian]`
/// cents, each currency added to the other at the exchange rate `fx`, the
/// first owner's before the second's.
pub fn record_pay(pay: &mut Pay, cents: [[u64; 2]; 2], fx: u64) -> Result<(), Fault> {
    add_pay(&mut pay.total[0], cents[0][0], cents[0][1], fx)?;
    add_pay(&mut pay.total[1], cents[1][0], cents[1][1], fx)
}

/// One owner's month of income facts into the year's figures, in this order:
/// the withholding (gives what it comes to in US cents), the leave, then
/// the benefits, both Canadian ones converted before any is added.
fn record_facts(annual: &mut Annual, who: usize, facts: Facts, fx: u64) -> Result<u64, Fault> {
    let withheld = credit(facts.withheld_usd, facts.withheld_cad, fx)?;
    accrue(&mut annual.withheld, withheld)?;
    let parental = to_usd(facts.parental_ei_cad, fx)?;
    accrue(&mut annual.leave[who][0], parental)?;
    let top_up = to_usd(facts.top_up_cad, fx)?;
    accrue(&mut annual.leave[who][1], top_up)?;
    let cpp = to_usd(facts.cpp_cad, fx)?;
    let oas = to_usd(facts.oas_cad, fx)?;
    accrue(&mut annual.benefits[who][0], cpp)?;
    accrue(&mut annual.benefits[who][1], oas)?;
    accrue(&mut annual.benefits[who][2], facts.social_security_usd)?;
    accrue(&mut annual.benefits[who][3], facts.governmental_usd)?;
    Ok(withheld)
}

/// A month's income facts into the year's figures, the first owner's before
/// the second's, at the exchange rate `fx`. Gives what each owner's
/// withholding comes to in US cents.
pub fn record_income(annual: &mut Annual, facts: [Facts; 2], fx: u64) -> Result<[u64; 2], Fault> {
    let first = record_facts(annual, 0, facts[0], fx)?;
    let second = record_facts(annual, 1, facts[1], fx)?;
    Ok([first, second])
}

/// A month's review of the allocation, in this order: the month of the open
/// tax balances is `month`; the review's plan, from the accounts and what the
/// taxable lots would pay at `quote` (`shift` cents of exchange toward stocks,
/// the cash above `floor` swept into bonds, filled in `buy_order` or
/// `sell_order`); the plan's trades; and the trading fee at `fee_rate` on what
/// the lots traded, added to the bill. Gives the fee in cents. An earlier
/// step's changes stay when a later one gives out.
pub fn review<L: Lots>(
    cash: &mut Cash,
    who: &mut Who,
    lots: &mut L,
    taxable: usize,
    month: usize,
    quote: [u64; 2],
    floor: u64,
    shift: i64,
    buy_order: &Vec<usize>,
    sell_order: &Vec<usize>,
    fee_rate: u64,
) -> Result<u64, Fault> {
    who.tax_month = month;
    let worth = [
        lots.worth(STOCK, quote[STOCK]),
        lots.worth(BOND, quote[BOND]),
    ];
    let plan = review_plan(
        &cash.accounts,
        taxable,
        worth,
        quote,
        floor,
        shift,
        buy_order,
        sell_order,
    )?;
    let traded = trade(&mut cash.accounts, taxable, lots, quote, &plan)?;
    let cost = fee(traded, fee_rate)?;
    cash.bill = owe(cash.bill, cost as i128);
    Ok(cost)
}

/// A review's order, as the household's rebalancing rule gives it.
#[derive(Clone, Debug, Default)]
pub struct Order {
    /// The net cents each sheltered account's stock and bond sleeves change,
    /// by account. The taxable account's row is zero.
    pub plan: Vec<[i64; 2]>,
    /// The taxable lots to sell, by sleeve: places in the sleeve's list, rising.
    pub sales: [Vec<Pick>; 2],
    /// The trading fee in nominal cents, paid from the taxable account's cash.
    pub fee: u64,
    /// The share units the taxable account buys, by sleeve.
    pub buys: [u64; 2],
}

/// What the taxable lots traded when an order was executed, in cents by sleeve.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Executed {
    pub sold: [u64; 2],
    pub bought: [u64; 2],
}

/// Sell a sleeve's listed lots into the taxable account's cash, and give the
/// cents they paid. (The lots are `sleeves` here: beside a `Pick` the
/// translation would read a parameter `lots` as the module.)
fn sell_picks<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    sleeves: &mut L,
    sleeve: usize,
    picks: &[Pick],
    quote: u64,
) -> Result<u64, Fault> {
    let paid = match sleeves.sell_listed(sleeve, picks, quote) {
        Some(paid) => paid,
        None => return Err(Fault::Range),
    };
    match accounts[taxable].cash.checked_add(paid) {
        Some(v) => accounts[taxable].cash = v,
        None => return Err(Fault::Range),
    }
    Ok(paid)
}

/// Buy `units` of a sleeve from the taxable account's cash, and give the
/// cents they cost: what they are `worth` at `quote`.
fn buy_whole<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: &mut L,
    sleeve: usize,
    units: u64,
    quote: u64,
) -> Result<u64, Fault> {
    if units == 0 {
        return Ok(0);
    }
    let cost = match worth(units, quote) {
        Some(cost) => cost,
        None => return Err(Fault::Range),
    };
    if accounts[taxable].cash < cost {
        return Err(Fault::Range);
    }
    match lots.buy_units(sleeve, units, quote) {
        Ok(()) => {}
        Err(why) => return Err(Fault::Lots(why)),
    }
    accounts[taxable].cash -= cost;
    Ok(cost)
}

/// A month's review of the allocation, executing the `order` the rebalancing
/// rule gave, in this order: the month of the open tax balances is `month`; a
/// plan longer than the accounts, or one that trades in the taxable account,
/// is refused; the plan's trades in the sheltered accounts; the listed lots
/// sold at `quote`, the stock's before the bond's, their cash joining the
/// taxable account's; the fee taken from that cash; and the units bought from
/// it, the bond's before the stock's, each costing what it is worth at
/// `quote`. Cash that falls short of the fee or of a purchase is refused. An
/// earlier step's changes stay when a later one gives out.
pub fn execute<L: Lots>(
    cash: &mut Cash,
    who: &mut Who,
    lots: &mut L,
    taxable: usize,
    month: usize,
    quote: [u64; 2],
    order: &Order,
) -> Result<Executed, Fault> {
    who.tax_month = month;
    if order.plan.len() > cash.accounts.len() {
        return Err(Fault::Range);
    }
    if taxable < order.plan.len()
        && (order.plan[taxable][STOCK] != 0 || order.plan[taxable][BOND] != 0)
    {
        return Err(Fault::Range);
    }
    trade(&mut cash.accounts, taxable, lots, quote, &order.plan)?;
    let stock_sold = sell_picks(
        &mut cash.accounts,
        taxable,
        lots,
        STOCK,
        &order.sales[STOCK],
        quote[STOCK],
    )?;
    let bond_sold = sell_picks(
        &mut cash.accounts,
        taxable,
        lots,
        BOND,
        &order.sales[BOND],
        quote[BOND],
    )?;
    if cash.accounts[taxable].cash < order.fee {
        return Err(Fault::Range);
    }
    cash.accounts[taxable].cash -= order.fee;
    let bond_bought = buy_whole(
        &mut cash.accounts,
        taxable,
        lots,
        BOND,
        order.buys[BOND],
        quote[BOND],
    )?;
    let stock_bought = buy_whole(
        &mut cash.accounts,
        taxable,
        lots,
        STOCK,
        order.buys[STOCK],
        quote[STOCK],
    )?;
    Ok(Executed {
        sold: [stock_sold, bond_sold],
        bought: [stock_bought, bond_bought],
    })
}

/// Why a payment gave out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The postings refused: an amount out of range, or the lots refused.
    /// The shell reports it.
    Refused(Fault),
    /// A pretax withdrawal does not fit the year's income figures, or no
    /// owner's plan covers its account. The shell does not recover from it.
    Unfit,
}

/// What taking cash from the accounts did.
#[derive(Clone, Debug)]
pub struct Taken {
    /// Cents the accounts could not supply.
    pub unfunded: u64,
    /// What was withheld from each account's withdrawal, in nominal cents,
    /// in account order; empty when a surplus was banked.
    pub withheld: Vec<u64>,
    /// The trading fee in nominal cents, added to the bill.
    pub fee: u64,
}

/// What a month's payment did.
#[derive(Clone, Debug)]
pub struct Payment {
    pub essential: u64,
    pub flexible: u64,
    pub extra: u64,
    /// Cents unpaid, once the arrears are counted.
    pub unfunded: u64,
    /// What was withheld from each account's withdrawal, in account order.
    pub withheld: Vec<u64>,
    /// The trading fee in nominal cents.
    pub fee: u64,
}

/// One pretax withdrawal into the year's income figures, in real cents: the
/// gross into the person's governmental benefits, the withholding into the
/// year's.
fn distribute(
    annual: &mut Annual,
    people: &Vec<Option<usize>>,
    level: u64,
    a: usize,
    gross: u64,
    withheld: u64,
) -> Result<(), Failure> {
    let gross = match deflate_u(gross, level) {
        Some(cents) => cents,
        None => return Err(Failure::Unfit),
    };
    let withheld = match deflate_u(withheld, level) {
        Some(cents) => cents,
        None => return Err(Failure::Unfit),
    };
    let person = match people[a] {
        Some(person) => person,
        None => return Err(Failure::Unfit),
    };
    match accrue(&mut annual.benefits[person][3], gross) {
        Ok(()) => {}
        Err(_) => return Err(Failure::Unfit),
    }
    match accrue(&mut annual.withheld, withheld) {
        Ok(()) => Ok(()),
        Err(_) => Err(Failure::Unfit),
    }
}

/// Take `need` cents from the accounts, or bank a surplus (`need` not
/// positive) as the taxable account's cash, in this order: the month of the
/// open tax balances is `month`; the surplus banked, or the need drawn
/// (`postings::draw` in `order`, withholding `withhold` from a pretax account
/// `pretax`); each pretax withdrawal into the year's income figures, at the
/// price `level`, under the person `people` names for the account; and the
/// trading fee at `fee_rate` on what the lots traded, added
/// to the bill. An earlier step's changes stay when a later one gives out.
pub fn cashflow<L: Lots>(
    cash: &mut Cash,
    who: &mut Who,
    annual: &mut Annual,
    lots: &mut L,
    taxable: usize,
    month: usize,
    need: i128,
    order: &Vec<usize>,
    pretax: &Vec<bool>,
    withhold: u64,
    quote: [u64; 2],
    level: u64,
    people: &Vec<Option<usize>>,
    fee_rate: u64,
) -> Result<Taken, Failure> {
    who.tax_month = month;
    if need <= 0 {
        let surplus = -need;
        if surplus > u64::MAX as i128 {
            return Err(Failure::Refused(Fault::Range));
        }
        match cash.accounts[taxable].cash.checked_add(surplus as u64) {
            Some(v) => cash.accounts[taxable].cash = v,
            None => return Err(Failure::Refused(Fault::Range)),
        }
        return Ok(Taken {
            unfunded: 0,
            withheld: Vec::new(),
            fee: 0,
        });
    }
    if need > u64::MAX as i128 {
        return Err(Failure::Refused(Fault::Range));
    }
    let drawn = match draw(
        &mut cash.accounts,
        taxable,
        lots,
        order,
        pretax,
        withhold,
        quote,
        need as u64,
    ) {
        Ok(d) => d,
        Err(f) => return Err(Failure::Refused(f)),
    };
    let mut withheld: Vec<u64> = Vec::new();
    let mut failure: Option<Failure> = None;
    let mut a = 0;
    while a < drawn.taken.len() {
        let gross = drawn.taken[a][0];
        let held = drawn.taken[a][1];
        withheld.push(held);
        if gross > 0 && pretax[a] {
            match distribute(annual, people, level, a, gross, held) {
                Ok(()) => {}
                Err(f) => {
                    failure = Some(f);
                    break;
                }
            }
        }
        a += 1;
    }
    if let Some(f) = failure {
        return Err(f);
    }
    let cost = match fee(drawn.traded, fee_rate) {
        Ok(c) => c,
        Err(f) => return Err(Failure::Refused(f)),
    };
    cash.bill = owe(cash.bill, cost as i128);
    Ok(Taken {
        unfunded: drawn.unfunded,
        withheld,
        fee: cost,
    })
}

/// A month's payment, in this order: the bill taken for settlement; what the
/// accounts can spend (the lots at `quote`); the payments in priority, from
/// that and `income`, of the bill and the `asked` essential, flexible and
/// extra spending; the cash taken (see [`cashflow`]); and the unpaid part of
/// the bill carried as arrears. An earlier step's changes stay when a later
/// one gives out.
pub fn pay<L: Lots>(
    cash: &mut Cash,
    who: &mut Who,
    annual: &mut Annual,
    lots: &mut L,
    taxable: usize,
    month: usize,
    income: i64,
    asked: [u64; 3],
    order: &Vec<usize>,
    pretax: &Vec<bool>,
    withhold: u64,
    quote: [u64; 2],
    level: u64,
    people: &Vec<Option<usize>>,
    fee_rate: u64,
) -> Result<Payment, Failure> {
    let settlement = cash.bill;
    cash.bill = 0;
    let worth = [
        lots.worth(STOCK, quote[STOCK]),
        lots.worth(BOND, quote[BOND]),
    ];
    let available = match spendable(&cash.accounts, taxable, worth, quote, pretax, withhold) {
        Ok(v) => v,
        Err(f) => return Err(Failure::Refused(f)),
    };
    let paid = payments(available, income, settlement, asked[0], asked[1], asked[2]);
    let taken = cashflow(
        cash, who, annual, lots, taxable, month, paid.need, order, pretax, withhold, quote, level,
        people, fee_rate,
    )?;
    let unfunded = match carry(
        &mut cash.bill,
        &mut cash.overdue,
        settlement,
        taken.unfunded,
    ) {
        Ok(v) => v,
        Err(f) => return Err(Failure::Refused(f)),
    };
    Ok(Payment {
        essential: paid.essential,
        flexible: paid.flexible,
        extra: paid.extra,
        unfunded,
        withheld: taken.withheld,
        fee: taken.fee,
    })
}

/// One withdrawal the household orders from the account `plan`, in this order:
/// skipped, with nothing changed, unless the account holds the `gross` in cash
/// (the specification makes a withdrawal only from an account that can pay its
/// gross in full); from a pretax account, what is withheld from the gross at
/// `withhold` worked out, from any other account nothing; refused if that is
/// more than the gross; the gross taken from the account's cash; the rest, the
/// net, added to the taxable account's cash; and, from a pretax account only,
/// the withdrawal into the year's income figures, as a payment's withdrawals
/// are, at the price `level` under the person `people` names for the plan.
/// From any other account it is a plain move of cash. Gives what was withheld,
/// or nothing if the withdrawal was skipped. An earlier step's changes stay
/// when a later one gives out.
pub fn withdraw(
    cash: &mut Cash,
    annual: &mut Annual,
    taxable: usize,
    plan: usize,
    gross: u64,
    pretax: &Vec<bool>,
    withhold: u64,
    level: u64,
    people: &Vec<Option<usize>>,
) -> Result<Option<u64>, Failure> {
    if cash.accounts[plan].cash < gross {
        return Ok(None);
    }
    if !pretax[plan] {
        return match move_cash(cash, taxable, plan, gross, gross) {
            Ok(()) => Ok(Some(0)),
            Err(fault) => Err(Failure::Refused(fault)),
        };
    }
    let withheld = match part(gross, withhold) {
        Some(cents) => cents,
        None => return Err(Failure::Refused(Fault::Range)),
    };
    if withheld > gross {
        return Err(Failure::Refused(Fault::Range));
    }
    if let Err(fault) = move_cash(cash, taxable, plan, gross, gross - withheld) {
        return Err(Failure::Refused(fault));
    }
    distribute(annual, people, level, plan, gross, withheld)?;
    Ok(Some(withheld))
}

/// The `gross` taken from the cash of the account `from`, which holds it, and
/// `net` added to the cash of the account `to`; refused if that does not fit,
/// the gross gone.
fn move_cash(cash: &mut Cash, to: usize, from: usize, gross: u64, net: u64) -> Result<(), Fault> {
    cash.accounts[from].cash -= gross;
    match cash.accounts[to].cash.checked_add(net) {
        Some(v) => {
            cash.accounts[to].cash = v;
            Ok(())
        }
        None => Err(Fault::Range),
    }
}

/// What a month's payment from cash did, in cents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spent {
    pub essential: u64,
    pub flexible: u64,
    pub extra: u64,
    /// Cents unpaid, once the arrears are counted.
    pub unfunded: u64,
}

/// The cash of the accounts `order` lists that are not pretax, added up.
fn cash_in(accounts: &Vec<Account>, order: &Vec<usize>, pretax: &Vec<bool>) -> Result<u64, Fault> {
    let mut total = 0u64;
    let mut fault: Option<Fault> = None;
    let mut i = 0;
    while i < order.len() {
        let a = order[i];
        if !pretax[a] {
            match total.checked_add(accounts[a].cash) {
                Some(v) => total = v,
                None => {
                    fault = Some(Fault::Range);
                    break;
                }
            }
        }
        i += 1;
    }
    if let Some(f) = fault {
        return Err(f);
    }
    Ok(total)
}

/// Take `need` cents from the cash of the accounts `order` lists, but for the
/// pretax ones: each in turn gives all its cash or what is still needed,
/// whichever is less. Gives what is still needed.
fn take_cash(
    accounts: &mut Vec<Account>,
    order: &Vec<usize>,
    pretax: &Vec<bool>,
    need: u64,
) -> u64 {
    let mut need = need;
    let mut i = 0;
    while i < order.len() {
        let a = order[i];
        if !pretax[a] {
            let held = accounts[a].cash;
            let take = if held < need { held } else { need };
            accounts[a].cash = held - take;
            need -= take;
        }
        i += 1;
    }
    need
}

/// Bank a surplus (`need` not positive) as the taxable account's cash, or take
/// `need` cents from the cash of the accounts `order` lists that are not
/// pretax (see [`take_cash`]). Gives the cents still needed.
fn bank_or_take(
    accounts: &mut Vec<Account>,
    taxable: usize,
    need: i128,
    order: &Vec<usize>,
    pretax: &Vec<bool>,
) -> Result<u64, Fault> {
    if need <= 0 {
        let surplus = -need;
        if surplus > u64::MAX as i128 {
            return Err(Fault::Range);
        }
        match accounts[taxable].cash.checked_add(surplus as u64) {
            Some(v) => accounts[taxable].cash = v,
            None => return Err(Fault::Range),
        }
        return Ok(0);
    }
    if need > u64::MAX as i128 {
        return Err(Fault::Range);
    }
    Ok(take_cash(accounts, order, pretax, need as u64))
}

/// A month's payment from cash alone, in this order: the bill taken for
/// settlement; what can be spent, the cash of the accounts in the spending
/// `order` that are not pretax; the payments in priority, from that and
/// `income`, of the bill and the `asked` essential, flexible and extra
/// spending; the month of the open tax balances is `month`; a surplus banked
/// as the taxable account's cash, or what is needed taken from the accounts'
/// cash in the `order`, the pretax ones skipped (see [`bank_or_take`]); and the
/// unpaid part of the bill carried as arrears. Nothing is sold, charged or
/// withheld. An earlier step's changes stay when a later one gives out.
pub fn pay_cash(
    cash: &mut Cash,
    who: &mut Who,
    taxable: usize,
    month: usize,
    income: i64,
    asked: [u64; 3],
    order: &Vec<usize>,
    pretax: &Vec<bool>,
) -> Result<Spent, Fault> {
    let settlement = cash.bill;
    cash.bill = 0;
    let available = cash_in(&cash.accounts, order, pretax)?;
    let paid = payments(available, income, settlement, asked[0], asked[1], asked[2]);
    who.tax_month = month;
    let short = bank_or_take(&mut cash.accounts, taxable, paid.need, order, pretax)?;
    let unfunded = carry(&mut cash.bill, &mut cash.overdue, settlement, short)?;
    Ok(Spent {
        essential: paid.essential,
        flexible: paid.flexible,
        extra: paid.extra,
        unfunded,
    })
}

/// One share, in share units.
pub const WHOLE: u64 = 100_000_000;

/// The owner who died this month and whether Canada deems their lots sold.
#[derive(Clone, Copy, Debug)]
pub struct Death {
    /// The decedent, by index.
    pub decedent: usize,
    /// Whether Canada deems the decedent's lots sold.
    pub deemed: bool,
}

/// The taxable lots at a death, behind the ledger's seam.
pub trait Bequest {
    /// Pass the sleeve's lots at `quote` from the decedent `died` to the
    /// other owner, with a deemed sale for Canada when `deemed`, and give the
    /// Canadian gain of that sale in nominal Canadian cents.
    fn pass(&mut self, sleeve: usize, died: usize, deemed: bool, quote: u64) -> i64;
}

/// A month's close of the owners' ledger, in this order: the month is the
/// last closed; then, if `death` is given, each sleeve's lots passed at its
/// `quote` from the decedent to the survivor (the lots decide what the US
/// steps up and what Canada deems sold) with the deemed gain added to the
/// decedent's Canadian gain, the stock's before the bond's; and all the cash
/// interest to the survivor.
pub fn pass<B: Bequest>(
    who: &mut Who,
    gains: &mut Gains,
    lots: &mut B,
    month: usize,
    death: Option<Death>,
    quote: [u64; 2],
) {
    who.last_closed = Some(month);
    let event = match death {
        Some(event) => event,
        None => return,
    };
    let mut sleeve = 0;
    while sleeve < 2 {
        let gain = lots.pass(sleeve, event.decedent, event.deemed, quote[sleeve]);
        add_canadian(gains, event.decedent, gain);
        sleeve += 1;
    }
    let mut weights = [0; 2];
    weights[1 - event.decedent] = WHOLE;
    who.cash_weights = weights;
}

/// What a year's return assessed, in real cents, and the losses it carries
/// out in nominal cents of their country.
#[derive(Clone, Copy, Debug)]
pub struct Tax {
    /// The tax the gains add.
    pub gains: i64,
    /// The whole return's tax.
    pub total: i64,
    /// The losses the return carries forward.
    pub banks: Banks,
}

/// The tax engine, behind the ledger's seam.
pub trait Assessor {
    /// Assess the year from the ledger's `state` and the `gains` to count
    /// (the state's, or the state's with a deemed disposition added), at the
    /// price `level` and the exchange rate `fx`; `estate` asks for the
    /// return of a death in the year instead of the living return.
    fn assess(&self, estate: bool, state: &State, gains: &Gains, level: u64, fx: u64) -> Tax;
}

/// What a year's close came to, in real cents.
#[derive(Clone, Copy, Debug)]
pub struct Closed {
    /// The tax the household owes for the year, before the prepayments.
    pub liability: i64,
    /// What remains due after the prepayments: a refund if negative.
    pub due: i64,
    /// The tax the gains add.
    pub gains: i64,
    /// What would remain due if the owners died this year, when asked.
    pub death: Option<i64>,
}

/// The close of the tax year that ends in `month`, in this order: the year
/// assessed at the price `level` and the exchange rate `fx`; its liability
/// and what remains due after the prepayments, the year's withholding;
/// if `estate_marks` is given (each owner's Canadian gain on a deemed
/// disposition, nominal Canadian cents), the return of a death in the year,
/// with those gains added, and what remains due on it; the due amount into
/// the bill; the carried losses; the year's income figures, gains, sales,
/// payouts and pay cleared; and the next month the open tax balances.
pub fn close<A: Assessor>(
    st: &mut State,
    a: &A,
    month: usize,
    level: u64,
    fx: u64,
    estate_marks: Option<[i64; 2]>,
) -> Result<Closed, Fault> {
    let assessed = a.assess(false, &*st, &st.tallies.gains, level, fx);
    let prepayments = st.annual.withheld;
    let owed = assessed.total;
    let remaining = due(owed, prepayments);
    let mut death = None;
    if let Some(marks) = estate_marks {
        let mut gains = st.tallies.gains;
        add_canadian(&mut gains, 0, marks[0]);
        add_canadian(&mut gains, 1, marks[1]);
        let dying = a.assess(true, &*st, &gains, level, fx);
        death = Some(due(dying.total, prepayments));
    }
    st.cash.bill = post_bill(st.cash.bill, remaining, level)?;
    st.tallies.banks = assessed.banks;
    st.annual = Annual {
        benefits: [[0; 4]; 2],
        leave: [[0; 2]; 2],
        withheld: 0,
    };
    clear(&mut st.tallies.gains, &mut st.tallies.rows);
    st.tallies.payouts = [[0; 2]; 2];
    st.pay.total = [[0; 2]; 2];
    st.who.tax_month = month + 1;
    Ok(Closed {
        liability: owed,
        due: remaining,
        gains: assessed.gains,
        death,
    })
}
