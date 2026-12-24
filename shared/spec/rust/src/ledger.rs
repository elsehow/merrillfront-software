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

use crate::lots::{self, Held, Index, Inherit, Intake, Pick, PoolBook, SaleBook, Sleeve, Step};
use crate::paying::{self, share_of, Paying, ASSESSED_IN, CANADA, US};
use crate::postings::{
    carry, cost_of_a_share, grow as pay_out, owe, part, payments, trade, worth, Account, Fault,
    Lots, Rates, BOND, RATE, STOCK,
};
use crate::year::{
    self, accrue, add_canadian, add_pay, clamp, clear, credit, deemed, deemed_gain, due, post_bill,
    tally_payouts, to_usd, Banks, Gains, Payouts, Rows, Weights,
};
use crate::Books;
use taxes::returns::sales::Sale;

/// The ledger's money: each account's cash and sheltered units, and the tax
/// fallen due and costs not yet paid.
#[derive(Clone, Debug, Default)]
pub struct Cash {
    /// Each account's cash in nominal cents and, if sheltered, its stock and
    /// bond share units.
    pub accounts: Vec<Account>,
    /// Tax fallen due and not yet paid, in nominal cents, each amount as it
    /// was demanded; a refund is negative.
    pub bill: i64,
    /// The portion of `bill` already reported unpaid.
    pub overdue: u64,
}

/// This tax year's tallies and the losses carried into it.
#[derive(Clone, Debug, Default)]
pub struct Tallies {
    /// Realized gains in nominal cents.
    pub gains: Gains,
    /// Realized sales in nominal cents, one row for each.
    pub rows: Rows,
    /// Taxable payouts in nominal fine units.
    pub payouts: Payouts,
    /// Carried losses, nominal cents of their country.
    pub banks: Banks,
    /// Each owner's net tax owing to Canada for the year before, nominal US
    /// cents, which the threshold of the next year's instalments reads.
    pub canada_owing: [u64; 2],
    /// The tax year's price level, over `RATE`: the level at its first month,
    /// which deflates every nominal amount of its return, once.
    pub level: u64,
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
    /// The month each owner died in, if they did.
    pub died: [Option<usize>; 2],
}

/// The dates a run is fixed by.
#[derive(Clone, Copy, Debug)]
pub struct Calendar {
    /// The run's first month, in months from January of year 0.
    pub start: u64,
    /// Each owner's date of birth.
    pub born: [taxes::Date; 2],
}

/// The first day of the run's month `month`.
pub fn day_of(calendar: &Calendar, month: usize) -> taxes::Date {
    let months = calendar.start as u128 + month as u128;
    taxes::Date {
        year: months / 12,
        month: months % 12 + 1,
        day: 1,
    }
}

/// The calendar month (1 to 12) of the run's month `month`.
pub fn month_of(calendar: &Calendar, month: usize) -> u32 {
    day_of(calendar, month).month as u32
}

/// Whether the run's month `month` is the last of its tax year.
pub fn closes_year(calendar: &Calendar, month: usize) -> bool {
    month_of(calendar, month) == 12
}

/// The day count of the first of `month` (1 to 12) of `year`, from 1 January
/// of year 0 (`Date.days`), refused past the largest `u64`.
pub(crate) fn first_of(year: u128, month: u128) -> Result<u64, Fault> {
    if year > u32::MAX as u128 {
        return Err(Fault::Range);
    }
    let mut days = 365 * year + (year + 3) / 4 - (year + 99) / 100 + (year + 399) / 400;
    let mut m: u128 = 1;
    while m < month {
        days += taxes::holding::days_in(year, m);
        m += 1;
    }
    Ok(days as u64)
}

/// The day a death in the month `died` is dated, if there was one.
fn death_day(calendar: &Calendar, died: Option<usize>) -> Option<taxes::Date> {
    match died {
        Some(month) => Some(day_of(calendar, month)),
        None => None,
    }
}

/// The day each owner died, if they did.
pub fn deaths(calendar: &Calendar, who: &Who) -> [Option<taxes::Date>; 2] {
    [
        death_day(calendar, who.died[0]),
        death_day(calendar, who.died[1]),
    ]
}

/// The owners' gross pay this tax year, recorded month by month.
#[derive(Clone, Debug, Default)]
pub struct Pay {
    /// Each owner's pay, nominal cents: US, Canadian.
    pub total: [[u64; 2]; 2],
}

/// The year's income figures, which the ledger reconciles.
#[derive(Clone, Debug, Default)]
pub struct Annual {
    /// Each owner's benefits this tax year, nominal US cents: CPP, OAS,
    /// Social Security, governmental plan.
    pub benefits: [[u64; 4]; 2],
    /// Each owner's parental EI and qualifying top-up, nominal US cents.
    pub leave: [[u64; 2]; 2],
    /// Each owner's withholding this tax year, toward the US and toward
    /// Canada, nominal US cents.
    pub withheld: [[u64; 2]; 2],
}

/// What one owner's income facts come to in nominal cents, each in its own
/// currency: what was withheld toward the US and toward Canada, each of US
/// and of Canadian dollars, and the leave and the benefits.
#[derive(Clone, Copy, Debug, Default)]
pub struct Facts {
    pub withheld: [[u64; 2]; 2],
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
    pub owing: Owing,
    /// The household's estimate of each country's tax on the open year, on
    /// the footing of its instalment base, as the last month in which an
    /// instalment of it falls began ([`estimate_ahead`]).
    pub estimate: [u64; 2],
}

/// The first death: its month, who dies, and whether the representative elects
/// out of the spouse's rollover.
#[derive(Clone, Copy, Debug)]
pub struct FirstDeath {
    pub month: usize,
    pub dead: usize,
    pub elects_out: bool,
}

/// What is fixed of the months to come: the first death; the month of the
/// last, which ends the run; and the run's last month otherwise.
#[derive(Clone, Copy, Debug)]
pub struct Schedule {
    pub first: Option<FirstDeath>,
    pub last: Option<usize>,
    pub end: Option<usize>,
}

/// What of the [`Schedule`] falls in a month: the first death, who dies and
/// whether their representative elects out; the last death; the run's end.
#[derive(Clone, Copy, Debug)]
pub struct Events {
    pub first_death: Option<(usize, bool)>,
    pub last_death: bool,
    pub last: bool,
}

/// The ledger of a run: its integer state, the taxable lots with what an order
/// and a death read beside them, by account the last day an order raised its
/// stock and bond units, the price of a share of each sleeve and the price level,
/// over `RATE`, at the last close, and what is fixed of the months to come. The
/// exchange rate of the last close is `held.fx`.
#[derive(Clone, Debug)]
pub struct Ledger<S> {
    pub state: State,
    pub held: Held<S>,
    pub bought: Vec<[Option<u64>; 2]>,
    pub quote: [u64; 2],
    pub level: u64,
    pub schedule: Schedule,
}

/// The month the run is at: the one after the last it closed.
pub fn month_at(who: &Who) -> usize {
    match who.last_closed {
        Some(month) => month + 1,
        None => 0,
    }
}

/// State the deaths of the months not yet run, instead of those stated before:
/// the `first`, unless one has passed, and the month of the `last`, none if an
/// owner is alive when the run ends.
pub fn state_deaths(
    who: &Who,
    schedule: &mut Schedule,
    first: Option<FirstDeath>,
    last: Option<usize>,
) -> Result<(), Fault> {
    let next = month_at(who);
    let passed = who.died[0].is_some() || who.died[1].is_some();
    let (begun, owner) = match first {
        Some(event) => (event.month, event.dead),
        None => (next, 0),
    };
    if owner > 1 || begun < next || passed && first.is_some() {
        return Err(Fault::Lots(
            "the first death is an owner's, in a month to come, and stated once",
        ));
    }
    let end = match last {
        Some(month) => month,
        None => begun,
    };
    if end < begun
        || last.is_some() && !passed && first.is_none()
        || who.died[0].is_some() && who.died[1].is_some()
    {
        return Err(Fault::Lots(
            "the last death is in the first's month or after it, and stated before it passes",
        ));
    }
    schedule.first = first;
    schedule.last = last;
    Ok(())
}

/// Whether `stated` is `month`.
fn is_at(stated: Option<usize>, month: usize) -> bool {
    match stated {
        Some(at) => at == month,
        None => false,
    }
}

/// What of the `schedule` falls in `month`.
pub fn events_of(schedule: &Schedule, month: usize) -> Events {
    let first_death = match schedule.first {
        Some(event) => {
            if event.month == month {
                Some((event.dead, event.elects_out))
            } else {
                None
            }
        }
        None => None,
    };
    let last_death = is_at(schedule.last, month);
    Events {
        first_death,
        last_death,
        last: last_death || is_at(schedule.end, month),
    }
}

/// A tax year's tax once the year is closed, nominal US cents: each country's
/// tax less what it refunds and what was withheld toward it, what was
/// withheld toward each, and each country's base of the next year's
/// instalments (`Assessment`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Closing {
    pub left: [i64; 2],
    pub withheld: [u64; 2],
    pub next: [u64; 2],
}

/// What of a tax year's tax has fallen due, nominal US cents (`Household.assessed`,
/// `Household.demanded`, `Household.owed`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Dues {
    /// Each country's base of the year's instalments: the year before's, once
    /// that is assessed.
    pub base: [u64; 2],
    /// What each country's instalments have demanded toward the year.
    pub demanded: [u64; 2],
    /// The year's tax, once the year is closed.
    pub closed: Option<Closing>,
    /// Whether the year is assessed: from the February after it.
    pub assessed: bool,
    /// Whether each country's balance has fallen due.
    pub settled: [bool; 2],
}

/// A tax year's dues before anything of it has fallen due: no base, nothing
/// demanded, not closed, assessed or settled. Spelled out rather than
/// `Dues::default()`, whose `Option` default has no translation.
const EMPTY_DUES: Dues = Dues {
    base: [0; 2],
    demanded: [0; 2],
    closed: None,
    assessed: false,
    settled: [false; 2],
};

/// The two tax years whose tax can still fall due: the year before's and
/// this year's.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Owing {
    pub before: Dues,
    pub this: Dues,
}

/// The household's tax position as the run opens, each country's, nominal
/// US cents: the year before the opening year, closed, as its close would
/// leave it (`Closing`), and what was paid toward each year.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Position {
    /// The year before's tax less what it refunds, a net refund negative:
    /// as assessed, or for an opening in January or February, as February
    /// will assess it.
    pub tax: [i64; 2],
    /// What was withheld toward the year before.
    pub withheld: [u64; 2],
    /// What its instalments paid toward the year before.
    pub paid: [u64; 2],
    /// The base of the opening year's instalments the year before makes
    /// (`Closing.next`).
    pub next: [u64; 2],
    /// The base of the year before's own instalments, which the year before
    /// it made (`Dues.base`).
    pub base: [u64; 2],
    /// What was already paid toward the opening year on account of its
    /// instalments, any overpayment of the year before applied to them
    /// included.
    pub paid_this_year: [u64; 2],
}

/// A country's tax of the year before less what was withheld toward it
/// (`Closing.left`), refused unless the tax is above the least `i64`, as a
/// close's is, it less what was withheld, and that less what was `paid`
/// toward it, fit `i64`, and the base `next` makes fits `i64`.
fn opening_left(tax: i64, withheld: u64, paid: u64, next: u64) -> Result<i64, Fault> {
    let left = tax as i128 - withheld as i128;
    let balance = left - paid as i128;
    if tax == i64::MIN
        || left < i64::MIN as i128
        || left > i64::MAX as i128
        || balance < i64::MIN as i128
        || balance > i64::MAX as i128
        || next > i64::MAX as u64
    {
        return Err(Fault::Range);
    }
    Ok(left as i64)
}

/// **The tax owing as the run opens**, in `month` of the calendar (1 to 12),
/// one rule for every month: the year before is closed (`position`); it is
/// assessed from March, `ASSESSED_IN` having passed, its base then this
/// year's; each country's balance of it has fallen due once it is assessed
/// and the balance's month has passed. In January the owing is as December
/// left it, the year before still this year's, for January to turn; so
/// nothing can have been paid toward the opening year. Refused for a month
/// outside the calendar, figures that do not fit (see [`opening_left`]), or
/// a January opening with something paid toward its year.
pub fn opening_owing(month: u32, position: &Position) -> Result<Owing, Fault> {
    if month < 1 || month > 12 {
        return Err(Fault::Range);
    }
    let us = opening_left(
        position.tax[US],
        position.withheld[US],
        position.paid[US],
        position.next[US],
    )?;
    let canada = opening_left(
        position.tax[CANADA],
        position.withheld[CANADA],
        position.paid[CANADA],
        position.next[CANADA],
    )?;
    let assessed = month > ASSESSED_IN;
    let before = Dues {
        base: position.base,
        demanded: position.paid,
        closed: Some(Closing {
            left: [us, canada],
            withheld: position.withheld,
            next: position.next,
        }),
        assessed,
        settled: [
            assessed && month > paying::of(US).due.month,
            assessed && month > paying::of(CANADA).due.month,
        ],
    };
    let this = Dues {
        base: if assessed { position.next } else { [0; 2] },
        demanded: position.paid_this_year,
        closed: None,
        assessed: false,
        settled: [false; 2],
    };
    if month == 1 {
        if position.paid_this_year[US] != 0 || position.paid_this_year[CANADA] != 0 {
            return Err(Fault::Range);
        }
        return Ok(Owing {
            before: EMPTY_DUES,
            this: before,
        });
    }
    Ok(Owing { before, this })
}

/// One Canadian identical-property pool as the opening states it: the sleeve
/// its security is of, stock (0) or bond (1), and the price of a share in
/// ticks, hundredths of a cent.
#[derive(Clone, Copy, Debug)]
pub struct Pool {
    pub sleeve: usize,
    pub ticks: u64,
}

/// One taxable lot as the opening states it: its pool, the one of a sleeve's
/// holdings its owner's lots are in, the day its US holding period starts, its
/// ten-thousandths of a share, and its whole cost in US and in Canadian cents.
#[derive(Clone, Copy, Debug)]
pub struct Lot {
    pub pool: usize,
    pub holding: usize,
    pub acquired: taxes::Date,
    pub parts: u64,
    pub basis: [u64; 2],
}

/// The household as a run opens, in `month` of the calendar: its accounts, the
/// year's figures before the opening, its tax position, and its taxable lots
/// with the pools they are of, the pool each sleeve's purchases join, who owns
/// each of a sleeve's holdings and the exchange rate over `RATE`.
#[derive(Clone, Debug)]
pub struct Opening {
    pub month: u32,
    pub accounts: Vec<Account>,
    pub tallies: Tallies,
    pub pay: Pay,
    pub annual: Annual,
    pub cash_weights: [u64; 2],
    pub position: Position,
    pub pools: Vec<Pool>,
    pub purchase: [usize; 2],
    pub titles: [Title; 3],
    pub lots: Vec<Lot>,
    pub fx: u64,
}

/// Receive one opening lot: a sleeve unit is worth a hundred-millionth of a
/// dollar at the opening, so a ten-thousandth of a share holds as many units
/// as its pool's price has ticks.
fn receive_lot<S: PoolBook + Intake>(
    held: &mut Held<S>,
    pools: &Vec<Pool>,
    lot: &Lot,
) -> Result<(), Fault> {
    if lot.pool >= pools.len() || lot.holding > lots::PURCHASE_HOLDING {
        return Err(Fault::Lots("a lot names no pool or no owner"));
    }
    let pool = pools[lot.pool];
    let Some(units) = lot.parts.checked_mul(pool.ticks) else {
        return Err(Fault::Quantity);
    };
    let Some(cost) = cost_of_a_share(lot.basis[0], units) else {
        return Err(Fault::Quantity);
    };
    let day = first_of(lot.acquired.year, lot.acquired.month)? + (lot.acquired.day as u64 - 1);
    let sleeve = &mut held.pair[pool.sleeve];
    let (index, shards) = (&mut sleeve.index, &mut sleeve.shards);
    match lots::receive(
        index,
        shards,
        lot.holding,
        lot.pool,
        day,
        units,
        lot.basis,
        cost,
    ) {
        Ok(()) => Ok(()),
        Err(why) => Err(Fault::Lots(why)),
    }
}

/// Receive the opening's lots in turn, up to the first refused.
fn receive_lots<S: PoolBook + Intake>(
    held: &mut Held<S>,
    pools: &Vec<Pool>,
    stated: &Vec<Lot>,
) -> Result<(), Fault> {
    let mut fault: Option<Fault> = None;
    let mut i = 0;
    while i < stated.len() {
        if let Err(f) = receive_lot(held, pools, &stated[i]) {
            fault = Some(f);
            break;
        }
        i += 1;
    }
    if let Some(f) = fault {
        return Err(f);
    }
    Ok(())
}

/// The price of a share of a sleeve at the opening: a dollar.
pub const PAR: u64 = 10_000_000_000;

/// **The ledger as a run opens**: nothing billed or overdue, the tax owing as
/// [`opening_owing`] makes it of the household's position, no one dead, and
/// each lot received into its pool's sleeve. Refused if a figure does not fit,
/// a lot is refused or a purchase pool is not of its sleeve.
pub fn open<S: From<Books> + PoolBook + Intake>(opening: Opening) -> Result<Ledger<S>, Fault> {
    let owing = opening_owing(opening.month, &opening.position)?;
    let titles = opening.titles;
    let units = [titles[0].units, titles[1].units, titles[2].units];
    let n = opening.pools.len();
    let Some(stock) = lots::open(n, opening.purchase[STOCK], &units) else {
        return Err(Fault::Lots(
            "the holdings have no owner or purchases no pool",
        ));
    };
    let Some(bond) = lots::open(n, opening.purchase[BOND], &units) else {
        return Err(Fault::Lots(
            "the holdings have no owner or purchases no pool",
        ));
    };
    if opening.pools[opening.purchase[STOCK]].sleeve != STOCK
        || opening.pools[opening.purchase[BOND]].sleeve != BOND
    {
        return Err(Fault::Lots("a purchase pool is of the other sleeve"));
    }
    let bought = no_days(opening.accounts.len());
    let mut held = Held {
        pair: [stock, bond],
        titles,
        steps: [None, None, None],
        fx: opening.fx,
        day: 0,
        gains: [[0; 3]; 2],
        rows: no_rows(),
    };
    receive_lots(&mut held, &opening.pools, &opening.lots)?;
    let state = State {
        cash: Cash {
            accounts: opening.accounts,
            bill: 0,
            overdue: 0,
        },
        tallies: opening.tallies,
        who: Who {
            tax_month: 0,
            last_closed: None,
            cash_weights: opening.cash_weights,
            died: [None, None],
        },
        pay: opening.pay,
        annual: opening.annual,
        owing,
        estimate: [0; 2],
    };
    Ok(Ledger {
        state,
        held,
        bought,
        quote: [PAR; 2],
        level: RATE as u64,
        schedule: Schedule {
            first: None,
            last: None,
            end: None,
        },
    })
}

/// No purchase yet, for each of `accounts` accounts.
fn no_days(accounts: usize) -> Vec<[Option<u64>; 2]> {
    let mut days = Vec::with_capacity(accounts);
    let mut a = 0;
    while a < accounts {
        days.push([None, None]);
        a += 1;
    }
    days
}

/// One month's growth: interest and payouts into the accounts, and the
/// taxable account's payouts tallied for the year in nominal cents. `units`
/// is what the taxable lots hold of each sleeve, `quote`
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
) -> Result<(), Fault> {
    let got = pay_out(&mut cash.accounts, taxable, units, quote, rates)?;
    tally_payouts(&mut tallies.payouts, &got, weights)
}

/// A month's gross pay into the owners' totals: each owner's `[US, Canadian]`
/// cents, each currency added to the other at the exchange rate `fx`, the
/// first owner's before the second's.
pub fn record_pay(pay: &mut Pay, cents: [[u64; 2]; 2], fx: u64) -> Result<(), Fault> {
    add_pay(&mut pay.total[0], cents[0][0], cents[0][1], fx)?;
    add_pay(&mut pay.total[1], cents[1][0], cents[1][1], fx)
}

/// One owner's month of income facts into the year's figures, in this order:
/// the withholding toward the US, then toward Canada, each in US cents (gives
/// the two added up), the leave, then the benefits, both Canadian ones
/// converted before any is added.
fn record_facts(annual: &mut Annual, who: usize, facts: Facts, fx: u64) -> Result<u64, Fault> {
    let us = credit(facts.withheld[US][0], facts.withheld[US][1], fx)?;
    let canada = credit(facts.withheld[CANADA][0], facts.withheld[CANADA][1], fx)?;
    accrue(&mut annual.withheld[who][US], us)?;
    accrue(&mut annual.withheld[who][CANADA], canada)?;
    let mut withheld = us;
    accrue(&mut withheld, canada)?;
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

/// A review's order, as the household's rebalancing rule gives it.
#[derive(Clone, Debug, Default)]
pub struct Order {
    /// The net cents each sheltered account's stock and bond sleeves change,
    /// by account. The taxable account's row is zero.
    pub plan: Vec<[i64; 2]>,
    /// The taxable lots to sell, by sleeve: places in the sleeve's list, rising.
    pub sales: [Vec<Pick>; 2],
    /// The trading fee in nominal cents, paid from the taxable account's cash:
    /// what the trades do not bear of their charges.
    pub fee: u64,
    /// The share units the taxable account buys, by sleeve, and the charge on
    /// each purchase in cents: the broker's commission and the spread.
    pub buys: [u64; 2],
    pub charges: [u64; 2],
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
/// cents they cost: what they are `worth` at `quote` and the `charge`.
fn buy_whole<L: Lots>(
    accounts: &mut Vec<Account>,
    taxable: usize,
    lots: &mut L,
    sleeve: usize,
    units: u64,
    quote: u64,
    charge: u64,
) -> Result<u64, Fault> {
    if units == 0 {
        return Ok(0);
    }
    let cost = match worth(units, quote) {
        Some(worth) => match worth.checked_add(charge) {
            Some(cost) => cost,
            None => return Err(Fault::Range),
        },
        None => return Err(Fault::Range),
    };
    if accounts[taxable].cash < cost {
        return Err(Fault::Range);
    }
    match lots.buy_units(sleeve, units, quote, charge) {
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
/// taxable account's, each pool's less its charge; the fee taken from that
/// cash; and the units bought from it, the bond's before the stock's, each
/// costing what it is worth at `quote` and its charge. Cash that falls short
/// of the fee or of a purchase is refused. An earlier step's changes stay when
/// a later one gives out.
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
    trade(&mut cash.accounts, quote, &order.plan)?;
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
        order.charges[BOND],
    )?;
    let stock_bought = buy_whole(
        &mut cash.accounts,
        taxable,
        lots,
        STOCK,
        order.buys[STOCK],
        quote[STOCK],
        order.charges[STOCK],
    )?;
    Ok(Executed {
        sold: [stock_sold, bond_sold],
        bought: [stock_bought, bond_bought],
    })
}

/// Each account's stock and bond units.
fn units_held(accounts: &Vec<Account>) -> Vec<[u64; 2]> {
    let mut units = Vec::new();
    let mut a = 0;
    while a < accounts.len() {
        units.push(accounts[a].units);
        a += 1;
    }
    units
}

/// `today` where the units rose from `before` to `after`, else `last`.
fn rose(before: u64, after: u64, last: Option<u64>, today: u64) -> Option<u64> {
    if after > before {
        Some(today)
    } else {
        last
    }
}

/// Date each account's sleeves whose units rose since `before` as bought
/// `today`.
fn note_bought(
    bought: &mut Vec<[Option<u64>; 2]>,
    before: &Vec<[u64; 2]>,
    accounts: &Vec<Account>,
    today: u64,
) {
    let mut a = 0;
    while a < before.len() && a < accounts.len() && a < bought.len() {
        let (was, is, last) = (before[a], accounts[a].units, bought[a]);
        bought[a] = [
            rose(was[STOCK], is[STOCK], last[STOCK], today),
            rose(was[BOND], is[BOND], last[BOND], today),
        ];
        a += 1;
    }
}

/// No sales.
fn no_rows() -> Rows {
    [[Vec::new(), Vec::new()], [Vec::new(), Vec::new()]]
}

/// **A month's order carried out on what the household holds** (see
/// [`execute`]): the lots traded at the exchange rate `fx` on the month's first
/// day, their gains and sales realized into the year's tallies, each pool sold
/// at a loss and each sheltered sleeve bought dated that day.
pub fn carry_out<S: SaleBook<Receipt = crate::Sale> + PoolBook + Intake>(
    run: &mut Ledger<S>,
    calendar: &Calendar,
    taxable: usize,
    month: usize,
    quote: [u64; 2],
    fx: u64,
    order: &Order,
) -> Result<Executed, Fault> {
    let (st, held) = (&mut run.state, &mut run.held);
    let day = day_of(calendar, month);
    held.day = first_of(day.year, day.month)?;
    held.fx = fx;
    held.gains = st.tallies.gains;
    held.rows = core::mem::replace(&mut st.tallies.rows, no_rows());
    let before = units_held(&st.cash.accounts);
    let done = execute(
        &mut st.cash,
        &mut st.who,
        held,
        taxable,
        month,
        quote,
        order,
    );
    st.tallies.gains = held.gains;
    st.tallies.rows = core::mem::replace(&mut held.rows, no_rows());
    note_bought(&mut run.bought, &before, &st.cash.accounts, held.day);
    done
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
    /// The account, by index, holds less than a withdrawal of the month.
    Short(usize),
}

/// The person a withdrawal from the account `plan` is the income of: the owner
/// of the plan that covers it, or the survivor once that owner has died; none
/// for an account no plan covers.
fn payee(plans: &Vec<Option<usize>>, died: &[Option<usize>; 2], plan: usize) -> Option<usize> {
    match plans[plan] {
        Some(owner) => {
            if died[owner].is_some() {
                Some(1 - owner)
            } else {
                Some(owner)
            }
        }
        None => None,
    }
}

/// One pretax withdrawal into the year's income figures, in nominal cents:
/// the gross into the `payee`'s governmental benefits, the withholding into
/// theirs toward the country `toward`.
fn distribute(
    annual: &mut Annual,
    payee: Option<usize>,
    gross: u64,
    withheld: u64,
    toward: usize,
) -> Result<(), Failure> {
    if toward > CANADA {
        return Err(Failure::Unfit);
    }
    let person = match payee {
        Some(person) => person,
        None => return Err(Failure::Unfit),
    };
    match accrue(&mut annual.benefits[person][3], gross) {
        Ok(()) => {}
        Err(_) => return Err(Failure::Unfit),
    }
    match accrue(&mut annual.withheld[person][toward], withheld) {
        Ok(()) => Ok(()),
        Err(_) => Err(Failure::Unfit),
    }
}

/// One withdrawal the household orders from the account `plan`, in this order:
/// skipped, with nothing changed, unless the account holds the `gross` in cash
/// (the specification makes a withdrawal only from an account that can pay its
/// gross in full); from a pretax account, what is withheld from the gross at
/// `withhold` worked out, from any other account nothing; refused if that is
/// more than the gross; the gross taken from the account's cash; the rest, the
/// net, added to the taxable account's cash; and, from a pretax account only,
/// the withdrawal into the year's income figures, as a payment's withdrawals
/// are, under the owner `plans` names for the account or the survivor of the
/// `died` ([`payee`]), withheld toward the country `toward`.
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
    plans: &Vec<Option<usize>>,
    died: &[Option<usize>; 2],
    toward: usize,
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
    distribute(annual, payee(plans, died, plan), gross, withheld, toward)?;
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
/// last closed; then, if `death` is given, the decedent dead in the month;
/// each sleeve's lots passed at its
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
    who.died[event.decedent] = Some(month);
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

/// Who owns a holding of the taxable lots: each owner's share units of
/// `WHOLE`, and whether the spouses hold it as joint tenants, or tenants by
/// the entirety, with no one else (26 USC 2040(b)(2)).
#[derive(Clone, Copy, Debug)]
pub struct Title {
    pub units: [u64; 2],
    pub joint: bool,
}

/// What the US steps up of a holding at the death of `decedent`, over `RATE`
/// (26 USC 1014(b)): the whole once the other owner is dead, `alone`, whose
/// share the decedent took; half of the spouses' joint holding (2040(b)(1));
/// otherwise the decedent's own share.
fn counted(title: &Title, decedent: usize, alone: bool) -> u64 {
    if alone {
        RATE as u64
    } else if title.joint {
        RATE as u64 / 2
    } else {
        title.units[decedent] * (RATE as u64 / WHOLE)
    }
}

/// A holding's step-up of `share`, none of nothing.
fn step_of(share: u64, start_day: u64) -> Option<Step> {
    if share == 0 {
        None
    } else {
        Some(Step { share, start_day })
    }
}

/// What the US steps up in each holding at a death on the first of `month`
/// (1 to 12) of `year` (see [`counted`]): held, for a sale's term, from the
/// day before that day a year earlier (26 USC 1223(9)).
pub fn steps_at(
    titles: &[Title; 3],
    decedent: usize,
    alone: bool,
    year: u128,
    month: u128,
) -> Result<[Option<Step>; 3], Fault> {
    if year < 2 {
        return Err(Fault::Range);
    }
    let start = first_of(year - 1, month)? - 1;
    Ok([
        step_of(counted(&titles[0], decedent, alone), start),
        step_of(counted(&titles[1], decedent, alone), start),
        step_of(counted(&titles[2], decedent, alone), start),
    ])
}

/// **The end of a month for the owners** (see [`pass`]), at the exchange rate
/// `fx`: with an owner `died`, and whether their representative elects out of
/// the spouse's rollover, the US steps up what it counts as theirs
/// ([`steps_at`]), and Canada deems their lots sold if the other owner is dead
/// or on the election (ITA 70(5), 70(6), 70(6.2)).
pub fn end_month<S: Inherit + PoolBook>(
    run: &mut Ledger<S>,
    calendar: &Calendar,
    month: usize,
    died: Option<(usize, bool)>,
    quote: [u64; 2],
    fx: u64,
) -> Result<(), Fault> {
    let (st, held) = (&mut run.state, &mut run.held);
    held.fx = fx;
    let death = match died {
        Some((decedent, elects_out)) => {
            let alone = st.who.died[1 - decedent].is_some();
            let day = day_of(calendar, month);
            held.steps = steps_at(&held.titles, decedent, alone, day.year, day.month)?;
            Some(Death {
                decedent,
                deemed: alone || elects_out,
            })
        }
        None => None,
    };
    pass(
        &mut st.who,
        &mut st.tallies.gains,
        held,
        month,
        death,
        quote,
    );
    Ok(())
}

/// An owner's Canadian gain, in Canadian cents, were their holding of a
/// sleeve sold at `quote` and the exchange rate `fx` (see [`deemed`]).
fn unrealized_in(index: &Index, owner: usize, quote: u64, fx: u64) -> Result<i64, Fault> {
    let (units, cost) = index.totals[owner];
    match deemed(units, quote, fx) {
        Some(value) => Ok(deemed_gain(value, cost)),
        None => Err(Fault::Range),
    }
}

/// **Each owner's unrealized Canadian gain** on the taxable lots, both
/// sleeves', in nominal Canadian cents: what the return of a death now adds
/// ([`close`]).
pub fn unrealized<S>(pair: &[Sleeve<S>; 2], quote: [u64; 2], fx: u64) -> Result<[i64; 2], Fault> {
    let (stock, bond) = (&pair[STOCK].index, &pair[BOND].index);
    let first = unrealized_in(stock, 0, quote[STOCK], fx)? as i128
        + unrealized_in(bond, 0, quote[BOND], fx)? as i128;
    let second = unrealized_in(stock, 1, quote[STOCK], fx)? as i128
        + unrealized_in(bond, 1, quote[BOND], fx)? as i128;
    Ok([clamp(first), clamp(second)])
}

/// What a year's return assessed, in real cents, and the losses it carries
/// out in nominal cents of their country.
#[derive(Clone, Copy, Debug)]
pub struct Tax {
    /// The tax the gains add.
    pub gains: i64,
    /// Each country's tax for the year less what it refunds (`Assessment`).
    pub due: [i64; 2],
    /// Each country's base of the next year's instalments (`Assessment.base`).
    pub base: [u64; 2],
    /// Each owner's net tax owing to Canada for the year (`Carry.owing`),
    /// nominal cents.
    pub owing: [u64; 2],
    /// The losses the return carries forward.
    pub banks: Banks,
}

/// The tax engine at a year's tables (`taxes::account::assess`): none if it
/// does not take the owners' figures. The one thing the ledger is given.
pub trait Engine {
    fn assess(&self, year: &taxes::account::Year) -> Option<taxes::account::Assessment>;
}

/// **The tax `engine` assesses on a year of the ledger**, refused if the
/// engine does not take its figures.
pub fn assess<E: Engine>(engine: &E, r: &Return) -> Result<Tax, Fault> {
    let year = account_year(r)?;
    match engine.assess(&year) {
        Some(assessed) => tax_of(&assessed, r.level),
        None => Err(Fault::Range),
    }
}

/// **The tax of the tax year of the run's month `month` as the state holds
/// it** ([`year_return`]): the state's figures, with the `gains` to count, at
/// the exchange rate `fx`; for an `estate`, the return of a death.
pub fn assess_year<E: Engine>(
    engine: &E,
    calendar: &Calendar,
    st: &State,
    month: usize,
    estate: bool,
    gains: &Gains,
    fx: u64,
) -> Result<Tax, Fault> {
    let r = year_return(calendar, st, month, estate, gains, fx)?;
    assess(engine, &r)
}

/// What a year's close came to, in nominal cents.
#[derive(Clone, Copy, Debug)]
pub struct Closed {
    /// The tax the household owes for the year, before the prepayments.
    pub liability: i64,
    /// What remains due after the year's withholding: a refund if negative.
    pub due: i64,
    /// The tax the gains add.
    pub gains: i64,
    /// What would remain due if the owners died this year, when asked: the
    /// return of a death, less the year's withholding and instalments.
    pub death: Option<i64>,
}

/// Each owner's withholding this year toward each country, added up.
fn withheld_toward(annual: &Annual) -> Result<[u64; 2], Fault> {
    let us = annual.withheld[0][US] as u128 + annual.withheld[1][US] as u128;
    let ca = annual.withheld[0][CANADA] as u128 + annual.withheld[1][CANADA] as u128;
    if us > u64::MAX as u128 || ca > u64::MAX as u128 {
        return Err(Fault::Range);
    }
    Ok([us as u64, ca as u64])
}

/// Real cents of the year's assessment as nominal cents at the price `level`.
fn nominal(real: i64, level: u64) -> Result<i64, Fault> {
    post_bill(0, real, level)
}

/// Each country's tax of an assessment, nominal at the price `level`, less
/// what was `withheld` toward it.
fn left_of(tax: &Tax, withheld: [u64; 2], level: u64) -> Result<[i64; 2], Fault> {
    Ok([
        due(nominal(tax.due[US], level)?, withheld[US]),
        due(nominal(tax.due[CANADA], level)?, withheld[CANADA]),
    ])
}

/// The close of the tax year that ends in `month`, in this order: the year
/// assessed at its price level (`Tallies.level`) and the exchange rate `fx`,
/// and its tax taken as nominal cents at that level; its liability and what remains due
/// of each country's tax after what was withheld toward it; if
/// `estate_marks` is given (each owner's Canadian gain on a deemed
/// disposition, nominal Canadian cents), the return of a death in the year,
/// with those gains added, and what remains due on it after the withholding
/// and the year's instalments; the year's tax and each country's base of
/// the next year's instalments kept until they fall due (see [`fall_due`]);
/// the carried losses and Canadian net tax owing; the year's income figures,
/// gains, sales, payouts and pay cleared; the next tax year's price level
/// `level`, the level at its first month; and the next month the open tax
/// balances.
pub fn close<E: Engine>(
    st: &mut State,
    engine: &E,
    calendar: &Calendar,
    month: usize,
    level: u64,
    fx: u64,
    estate_marks: Option<[i64; 2]>,
) -> Result<Closed, Fault> {
    let next_level = level;
    let level = st.tallies.level;
    let assessed = assess_year(engine, calendar, st, month, false, &st.tallies.gains, fx)?;
    let withheld = withheld_toward(&st.annual)?;
    let owed = nominal(
        clamp(assessed.due[US] as i128 + assessed.due[CANADA] as i128),
        level,
    )?;
    let left = left_of(&assessed, withheld, level)?;
    let remaining = clamp(left[US] as i128 + left[CANADA] as i128);
    let gains = nominal(assessed.gains, level)?;
    let next = [
        nominal(assessed.base[US] as i64, level)?,
        nominal(assessed.base[CANADA] as i64, level)?,
    ];
    let mut death = None;
    if let Some(marks) = estate_marks {
        let mut deemed = st.tallies.gains;
        add_canadian(&mut deemed, 0, marks[0]);
        add_canadian(&mut deemed, 1, marks[1]);
        let dying = assess_year(engine, calendar, st, month, true, &deemed, fx)?;
        let dead = left_of(&dying, withheld, level)?;
        let paid = st.owing.this.demanded[US] as i128 + st.owing.this.demanded[CANADA] as i128;
        death = Some(clamp(dead[US] as i128 + dead[CANADA] as i128 - paid));
    }
    st.owing.this.closed = Some(Closing {
        left,
        withheld,
        next: [
            if next[US] < 0 { 0 } else { next[US] as u64 },
            if next[CANADA] < 0 {
                0
            } else {
                next[CANADA] as u64
            },
        ],
    });
    st.tallies.banks = assessed.banks;
    st.tallies.canada_owing = assessed.owing;
    st.annual = Annual {
        benefits: [[0; 4]; 2],
        leave: [[0; 2]; 2],
        withheld: [[0; 2]; 2],
    };
    clear(&mut st.tallies.gains, &mut st.tallies.rows);
    st.tallies.payouts = [[0; 2]; 2];
    st.pay.total = [[0; 2]; 2];
    st.tallies.level = next_level;
    st.who.tax_month = month + 1;
    Ok(Closed {
        liability: owed,
        due: remaining,
        gains,
        death,
    })
}

/// A sum of dues, refused if it leaves the range of the bill.
fn fits(total: i128) -> Result<i64, Fault> {
    if total > i64::MAX as i128 || total < i64::MIN as i128 {
        return Err(Fault::Range);
    }
    Ok(total as i64)
}

/// The instalments of a country's tax for the year of `dues` whose day is in
/// `month` of the year (`next` false) or of the year after (`next` true)
/// (`Paying.owing`): each the shares of the base up to its day, never more
/// than the household's estimate `cap` of the year's tax so far on the
/// base's footing, less what was demanded toward the year before the month
/// and, if the law counts it, what was `withheld` toward the country by the
/// day; never below nothing. Each is demanded toward the year. Gives them
/// added up.
fn instalments(
    dues: &mut Dues,
    law: &Paying,
    country: usize,
    next: bool,
    month: u32,
    withheld: u64,
    cap: u64,
) -> i128 {
    let credited = dues.demanded[country] as i128
        + if law.counts_withheld {
            withheld as i128
        } else {
            0
        };
    let mut shares: i128 = 0;
    let mut total: i128 = 0;
    let mut i = 0;
    while i < 4 {
        let instalment = law.instalments[i];
        shares += share_of(instalment.share, dues.base[country]) as i128;
        let paid = if shares < cap as i128 {
            shares
        } else {
            cap as i128
        };
        if instalment.day.next == next && instalment.day.month == month && paid > credited {
            total += paid - credited;
        }
        i += 1;
    }
    let demanded = dues.demanded[country] as i128 + total;
    dues.demanded[country] = if demanded > u64::MAX as i128 {
        u64::MAX
    } else {
        demanded as u64
    };
    total
}

/// **The month's fresh dues** (`Laws.dues`), nominal cents, each fixed as
/// it is demanded, in `month` of the calendar (1 to 12), in this order: in
/// January the year turns, this year's becoming the year before's; in
/// February (`ASSESSED_IN`) the year before is assessed, if it was closed,
/// and its bases become this year's; each country's instalments whose day is
/// in the month, toward the year before and toward this year (see
/// [`instalments`]), with what was withheld toward the country in that year
/// so far, the month's own withholding, recorded before its payment,
/// included, each capped at the household's estimate of that year's tax on
/// the base's footing: this year's, `estimate`, from the year's figures as
/// the month began ([`estimate_ahead`]); the year before's, once closed, its
/// closing's tax, `left` with its withholding if the law counts it, never
/// below nothing, and without a cap while it is not closed; and each
/// country's balance of the year before, once assessed,
/// in the month of its due day or the first after: its tax less its refund
/// and withholding (`Closing.left`) less what its instalments demanded, a
/// refund if negative, demanded once. Gives them added up, a refund
/// negative.
pub fn fall_due(
    owing: &mut Owing,
    annual: &Annual,
    month: u32,
    estimate: [u64; 2],
) -> Result<i64, Fault> {
    if month == 1 {
        owing.before = owing.this;
        owing.this = EMPTY_DUES;
    }
    if month == ASSESSED_IN && !owing.before.assessed {
        if let Some(closing) = owing.before.closed {
            owing.before.assessed = true;
            owing.this.base = closing.next;
        }
    }
    let withheld = withheld_toward(annual)?;
    let mut total: i128 = 0;
    let mut country = 0;
    while country < 2 {
        let law = paying::of(country);
        let (earlier, closed_cap) = match owing.before.closed {
            Some(closing) => (
                closing.withheld[country],
                estimate_of(&law, closing.left[country], closing.withheld[country]),
            ),
            None => (0, u64::MAX),
        };
        total += instalments(
            &mut owing.before,
            &law,
            country,
            true,
            month,
            earlier,
            closed_cap,
        );
        total += instalments(
            &mut owing.this,
            &law,
            country,
            false,
            month,
            withheld[country],
            estimate[country],
        );
        if owing.before.assessed && !owing.before.settled[country] && month >= law.due.month {
            if let Some(closing) = owing.before.closed {
                total += closing.left[country] as i128 - owing.before.demanded[country] as i128;
                owing.before.settled[country] = true;
            }
        }
        country += 1;
    }
    fits(total)
}

/// A closed year's tax on its instalment base's footing: what its close left
/// to pay, `left`, with what was `withheld` toward it if the law counts the
/// withholding as paid on account, never below nothing.
fn estimate_of(law: &Paying, left: i64, withheld: u64) -> u64 {
    let tax = left as i128
        + if law.counts_withheld {
            withheld as i128
        } else {
            0
        };
    if tax < 0 {
        0
    } else if tax > u64::MAX as i128 {
        u64::MAX
    } else {
        tax as u64
    }
}

/// The month's fresh dues (see [`fall_due`]) into the bill. Gives them.
pub fn post_dues(
    cash: &mut Cash,
    owing: &mut Owing,
    annual: &Annual,
    month: u32,
    estimate: [u64; 2],
) -> Result<i64, Fault> {
    let dues = fall_due(owing, annual, month, estimate)?;
    cash.bill = owe(cash.bill, dues as i128);
    Ok(dues)
}

/// What of a year's closed tax has not fallen due: each country's balance
/// not yet demanded.
fn left_over(dues: &Dues) -> i128 {
    let mut total: i128 = 0;
    if let Some(closing) = dues.closed {
        let mut country = 0;
        while country < 2 {
            if !dues.settled[country] {
                total += closing.left[country] as i128 - dues.demanded[country] as i128;
            }
            country += 1;
        }
    }
    total
}

/// What of the closed years' tax has not fallen due, nominal cents, a refund
/// negative: the balances of the year before and of this year not yet
/// demanded.
pub fn outstanding(owing: &Owing) -> Result<i64, Fault> {
    fits(left_over(&owing.before) + left_over(&owing.this))
}

/// **The end of a horizon** (`ending`): every closed year's balance not yet
/// demanded falls due (see [`outstanding`]), into the bill. Gives it.
pub fn settle_up(cash: &mut Cash, owing: &mut Owing) -> Result<i64, Fault> {
    let left = outstanding(owing)?;
    if owing.before.closed.is_some() {
        owing.before.settled = [true; 2];
    }
    if owing.this.closed.is_some() {
        owing.this.settled = [true; 2];
    }
    cash.bill = owe(cash.bill, left as i128);
    Ok(left)
}

/// One country's footing of the open year's estimate: the tax `owed` where
/// the law counts the withholding as paid on account, what is `left` after
/// it otherwise, never less than nothing.
fn footing(law: &Paying, owed: i64, left: i64) -> u64 {
    let tax = if law.counts_withheld { owed } else { left };
    if tax > 0 {
        tax as u64
    } else {
        0
    }
}

/// **The household's estimate of the open year's tax**, from `tax`, the open
/// year's assessment, at the year's price level: the year so far, what both
/// countries' returns leave after the year's withholding less what their
/// instalments demanded toward the year unless it is closed; and each
/// country's footing of the estimate.
pub fn estimate_open(tax: &Tax, state: &State) -> Result<(i64, [u64; 2]), Fault> {
    let level = state.tallies.level;
    let withheld = withheld_toward(&state.annual)?;
    let left = left_of(tax, withheld, level)?;
    let owed = [
        nominal(tax.due[US], level)?,
        nominal(tax.due[CANADA], level)?,
    ];
    let demanded = if state.owing.this.closed.is_none() {
        state.owing.this.demanded
    } else {
        [0, 0]
    };
    let total =
        left[US] as i128 - demanded[US] as i128 + left[CANADA] as i128 - demanded[CANADA] as i128;
    let estimate = [
        footing(&paying::of(US), owed[US], left[US]),
        footing(&paying::of(CANADA), owed[CANADA], left[CANADA]),
    ];
    Ok((fits(total)?, estimate))
}

/// Whether the instalment `i` of a year falls in the calendar month `month`
/// of the year itself.
fn falls(law: &Paying, i: usize, month: u32) -> bool {
    let day = law.instalments[i].day;
    !day.next && day.month == month
}

/// Whether an instalment of a year falls in the calendar month `month` of the
/// year itself (`Paying.fallsIn`).
fn instalment_in(law: &Paying, month: u32) -> bool {
    falls(law, 0, month) || falls(law, 1, month) || falls(law, 2, month) || falls(law, 3, month)
}

/// The estimate a month begins with, before anything of it: when an instalment of
/// the open year falls in it, in either country, the household's estimate of
/// the year's tax is made from the year's figures as they stand, as a close
/// now would assess them with no unrealized gain, at the exchange rate `fx`.
pub fn estimate_ahead<E: Engine>(
    st: &mut State,
    engine: &E,
    calendar: &Calendar,
    month: usize,
    fx: u64,
) -> Result<(), Fault> {
    let now = month_of(calendar, month);
    if instalment_in(&paying::of(US), now) || instalment_in(&paying::of(CANADA), now) {
        let tax = assess_year(engine, calendar, st, month, false, &st.tallies.gains, fx)?;
        let (_, estimate) = estimate_open(&tax, st)?;
        st.estimate = estimate;
    }
    Ok(())
}

/// What a run is fixed by: its dates, the taxable account, which accounts are
/// pretax, the owner of the plan that covers each account, what each
/// account's withdrawals are withheld at, over `RATE`, and the country
/// toward, the order payments take cash in, and the month's rates.
#[derive(Clone, Debug)]
pub struct Terms {
    pub calendar: Calendar,
    pub taxable: usize,
    pub pretax: Vec<bool>,
    pub plans: Vec<Option<usize>>,
    pub withheld: Vec<(u64, usize)>,
    pub cash_order: Vec<usize>,
    pub rates: Rates,
}

/// What a month is told, once its order is chosen.
#[derive(Clone, Debug)]
pub struct Told {
    /// The order, none if it trades nothing, and the withdrawals after it,
    /// each the account and the gross.
    pub order: Option<Order>,
    pub withdrawals: Vec<(usize, u64)>,
    /// The price of a share of each sleeve and the exchange rate, over
    /// `RATE`, at the month's close. Those of the month are the last close's,
    /// which the ledger holds.
    pub closing_quote: [u64; 2],
    pub closing_fx: u64,
    /// The price level the month closes at.
    pub level: u64,
    pub wages: [[u64; 2]; 2],
    pub facts: [Facts; 2],
    pub income: i64,
    pub asked: [u64; 3],
}

/// What a month did.
#[derive(Clone, Debug)]
pub struct Done {
    /// What the order sold and bought, and each account's cash after it.
    pub executed: Option<Executed>,
    pub cash: Vec<u64>,
    /// What each withdrawal had withheld, in turn.
    pub withheld: Vec<u64>,
    pub rest: Rest,
}

/// What a month did after its order and withdrawals.
#[derive(Clone, Copy, Debug)]
pub struct Rest {
    /// What each owner's income had withheld, US cents.
    pub credits: [u64; 2],
    pub spent: Spent,
    /// The bill and the closed years' balances as the year's close begins, at a
    /// width no sum of them leaves.
    pub pending: i128,
    /// The year's close, if the month closes one.
    pub closed: Option<Closed>,
}

/// The cash the household needs in a month: the bill, the tax falling due with
/// the month's own withholding still to come, and the spending `asked`, less
/// the income `expected`, never negative.
fn cash_needed(st: &State, now: u32, asked: [u64; 3], expected: i64) -> Result<u64, Fault> {
    let mut owing = st.owing;
    let falling = fall_due(&mut owing, &st.annual, now, st.estimate)?;
    let need = st.cash.bill as i128
        + falling as i128
        + asked[0] as i128
        + asked[1] as i128
        + asked[2] as i128
        - expected as i128;
    if need <= 0 {
        return Ok(0);
    }
    if need > u64::MAX as i128 {
        return Err(Fault::Range);
    }
    Ok(need as u64)
}

/// The month's withdrawals in turn (see [`withdraw`]), up to the first that
/// fails; one from an account that holds less than its gross fails.
pub fn withdraw_each(
    st: &mut State,
    terms: &Terms,
    asked: &Vec<(usize, u64)>,
) -> Result<Vec<u64>, Failure> {
    let mut held = Vec::with_capacity(asked.len());
    let mut failure: Option<Failure> = None;
    let mut i = 0;
    while i < asked.len() {
        let (plan, gross) = asked[i];
        let (rate, toward) = terms.withheld[plan];
        match withdraw(
            &mut st.cash,
            &mut st.annual,
            terms.taxable,
            plan,
            gross,
            &terms.pretax,
            rate,
            &terms.plans,
            &st.who.died,
            toward,
        ) {
            Ok(Some(cents)) => held.push(cents),
            Ok(None) => {
                failure = Some(Failure::Short(plan));
                break;
            }
            Err(why) => {
                failure = Some(why);
                break;
            }
        }
        i += 1;
    }
    match failure {
        Some(why) => Err(why),
        None => Ok(held),
    }
}

/// The month's deaths in turn, the first then the last; a month with none
/// still closes for the owners. No spouse survives the last, whose decedent is
/// the one still living: the other's place takes the lots, for the heirs.
pub fn pass_deaths<S: Inherit + PoolBook>(
    run: &mut Ledger<S>,
    calendar: &Calendar,
    month: usize,
    events: Events,
    quote: [u64; 2],
    fx: u64,
) -> Result<(), Fault> {
    if events.first_death.is_some() || !events.last_death {
        end_month(run, calendar, month, events.first_death, quote, fx)?;
    }
    if events.last_death {
        let living = if run.state.who.died[0].is_none() {
            0
        } else {
            1
        };
        end_month(run, calendar, month, Some((living, false)), quote, fx)?;
    }
    Ok(())
}

/// Whether an owner is paid nothing: no pay and no income facts.
fn unpaid(wages: [u64; 2], facts: &Facts) -> bool {
    let withheld = facts.withheld;
    wages[0] == 0
        && wages[1] == 0
        && withheld[0][0] == 0
        && withheld[0][1] == 0
        && withheld[1][0] == 0
        && withheld[1][1] == 0
        && facts.parental_ei_cad == 0
        && facts.top_up_cad == 0
        && facts.cpp_cad == 0
        && facts.oas_cad == 0
        && facts.social_security_usd == 0
        && facts.governmental_usd == 0
}

/// Refuse a month after the last death, and pay or benefits to the dead.
fn paid_living(died: &[Option<usize>; 2], told: &Told) -> Result<(), Fault> {
    if died[0].is_some() && died[1].is_some() {
        return Err(Fault::Lots("a month after the last death"));
    }
    if died[0].is_some() && !unpaid(told.wages[0], &told.facts[0])
        || died[1].is_some() && !unpaid(told.wages[1], &told.facts[1])
    {
        return Err(Fault::Lots("pay or benefits after a death"));
    }
    Ok(())
}

/// The month's pay and income into the year's figures, the tax falling due,
/// then the month's spending from cash. Gives what each owner's income had
/// withheld and what was paid.
pub fn receive_and_pay(
    st: &mut State,
    terms: &Terms,
    month: usize,
    fx: u64,
    told: &Told,
) -> Result<([u64; 2], Spent), Fault> {
    paid_living(&st.who.died, told)?;
    record_pay(&mut st.pay, told.wages, fx)?;
    let credits = record_income(&mut st.annual, told.facts, fx)?;
    let now = month_of(&terms.calendar, month);
    post_dues(&mut st.cash, &mut st.owing, &st.annual, now, st.estimate)?;
    let spent = pay_cash(
        &mut st.cash,
        &mut st.who,
        terms.taxable,
        month,
        told.income,
        told.asked,
        &terms.cash_order,
        &terms.pretax,
    )?;
    Ok((credits, spent))
}

/// The month's growth on what the lots hold (see [`grow`]).
pub fn grow_held<S>(run: &mut Ledger<S>, terms: &Terms, quote: [u64; 2]) -> Result<(), Fault> {
    let stock = lots::owned(&run.held.pair[STOCK].index);
    let bond = lots::owned(&run.held.pair[BOND].index);
    let weights = Weights {
        stock,
        bond,
        cash: run.state.who.cash_weights,
    };
    let units = [stock[0] + stock[1], bond[0] + bond[1]];
    let State { cash, tallies, .. } = &mut run.state;
    grow(
        cash,
        tallies,
        terms.taxable,
        units,
        quote,
        &terms.rates,
        &weights,
    )
}

/// The year's close at the month's end, if the month closes one or is the
/// run's `last`, when every closed year's balance also falls due.
pub fn close_year<S, E: Engine>(
    run: &mut Ledger<S>,
    terms: &Terms,
    engine: &E,
    month: usize,
    last: bool,
    told: &Told,
) -> Result<Option<Closed>, Fault> {
    if !last && !closes_year(&terms.calendar, month) {
        return Ok(None);
    }
    let died = run.state.who.died;
    let marks = if last && (died[0].is_none() || died[1].is_none()) {
        Some(unrealized(
            &run.held.pair,
            told.closing_quote,
            told.closing_fx,
        )?)
    } else {
        None
    };
    let closed = close(
        &mut run.state,
        engine,
        &terms.calendar,
        month,
        told.level,
        told.closing_fx,
        marks,
    )?;
    if last {
        settle_up(&mut run.state.cash, &mut run.state.owing)?;
    }
    Ok(Some(closed))
}

/// **The start of a month**: the household's estimate of the open year's tax,
/// in a month an instalment of it falls (see [`estimate_ahead`]), at the rate
/// the last month closed at; and the cash the month needs (see
/// [`cash_needed`]), which the month's order is chosen for.
pub fn begin_month<S, E: Engine>(
    run: &mut Ledger<S>,
    terms: &Terms,
    engine: &E,
    asked: [u64; 3],
    expected: i64,
) -> Result<u64, Fault> {
    let month = month_at(&run.state.who);
    let fx = run.held.fx;
    estimate_ahead(&mut run.state, engine, &terms.calendar, month, fx)?;
    cash_needed(
        &run.state,
        month_of(&terms.calendar, month),
        asked,
        expected,
    )
}

/// Each account's cash.
fn cash_of(accounts: &Vec<Account>) -> Vec<u64> {
    let mut cash = Vec::with_capacity(accounts.len());
    let mut a = 0;
    while a < accounts.len() {
        cash.push(accounts[a].cash);
        a += 1;
    }
    cash
}

/// The month from the owners' income to the year's close, once its order and
/// withdrawals are made, at the last close's exchange rate `fx`: see
/// [`finish_month`].
fn close_month<S: Inherit + PoolBook, E: Engine>(
    run: &mut Ledger<S>,
    terms: &Terms,
    engine: &E,
    month: usize,
    fx: u64,
    told: &Told,
) -> Result<Rest, Fault> {
    let events = events_of(&run.schedule, month);
    let (credits, spent) = receive_and_pay(&mut run.state, terms, month, fx, told)?;
    let quote = run.quote;
    grow_held(run, terms, quote)?;
    let (quote, fx) = (told.closing_quote, told.closing_fx);
    pass_deaths(run, &terms.calendar, month, events, quote, fx)?;
    let owing = &run.state.owing;
    let left = left_over(&owing.before) + left_over(&owing.this);
    let pending = run.state.cash.bill as i128 + left;
    let closed = close_year(run, terms, engine, month, events.last, told)?;
    run.quote = quote;
    run.level = told.level;
    Ok(Rest {
        credits,
        spent,
        pending,
        closed,
    })
}

/// **A month once its order is chosen**, the one after the last closed, at that
/// close's quotes and exchange rate, in this order: the order carried out
/// on the taxable lots ([`carry_out`]), if it trades something; its
/// withdrawals ([`withdraw`]); the owners' pay and income facts into the
/// year's figures; the tax that falls due into the bill, and the bill and the
/// spending from cash; the growth; the deaths ([`end_month`]); and, when the
/// month closes a tax year or the run is over, the close ([`close`],
/// [`settle_up`]).
pub fn finish_month<S: SaleBook<Receipt = crate::Sale> + PoolBook + Intake + Inherit, E: Engine>(
    run: &mut Ledger<S>,
    terms: &Terms,
    engine: &E,
    told: &Told,
) -> Result<Done, Failure> {
    let (month, quote, fx) = (month_at(&run.state.who), run.quote, run.held.fx);
    let executed = match &told.order {
        Some(order) => {
            let (calendar, taxable) = (&terms.calendar, terms.taxable);
            match carry_out(run, calendar, taxable, month, quote, fx, order) {
                Ok(executed) => Some(executed),
                Err(fault) => return Err(Failure::Refused(fault)),
            }
        }
        None => None,
    };
    let cash = cash_of(&run.state.cash.accounts);
    let withheld = withdraw_each(&mut run.state, terms, &told.withdrawals)?;
    match close_month(run, terms, engine, month, fx, told) {
        Ok(rest) => Ok(Done {
            executed,
            cash,
            withheld,
            rest,
        }),
        Err(fault) => Err(Failure::Refused(fault)),
    }
}

/// One year of the ledger for the tax engine, every amount nominal cents of
/// the year's price `level` (`gains`, `banks`, `owing`, `pay` and `annual` as
/// the ledger tallies them, `payouts` in fine units), at the exchange rate `fx`
/// over `RATE`, with each owner's date of birth, the day each died, if they
/// did, and the day of an estate's quote, if the year is one.
#[derive(Clone, Debug)]
pub struct Return {
    pub year: u128,
    pub born: [taxes::Date; 2],
    pub died: [Option<taxes::Date>; 2],
    pub terminal: Option<taxes::Date>,
    pub gains: Gains,
    pub sales: [Vec<Sale>; 2],
    pub payouts: Payouts,
    pub banks: Banks,
    pub owing: [u64; 2],
    pub pay: [[u64; 2]; 2],
    pub annual: Annual,
    pub level: u64,
    pub fx: u64,
}

/// **The tax year of the run's month `month` as the ledger's state holds
/// it**: its figures and its sales, the `gains` to count, each owner's birth
/// and death, the year's price level and the exchange rate `fx`; for an
/// `estate`, the return of a death on the month's first day.
pub fn year_return(
    calendar: &Calendar,
    st: &State,
    month: usize,
    estate: bool,
    gains: &Gains,
    fx: u64,
) -> Result<Return, Fault> {
    let level = st.tallies.level;
    let sales = year::real_sales(&st.tallies.rows, level, fx)?;
    let day = day_of(calendar, month);
    Ok(Return {
        year: day.year,
        born: calendar.born,
        died: deaths(calendar, &st.who),
        terminal: if estate { Some(day) } else { None },
        gains: *gains,
        sales,
        payouts: st.tallies.payouts,
        banks: st.tallies.banks,
        owing: st.tallies.canada_owing,
        pay: st.pay.total,
        annual: Annual {
            benefits: st.annual.benefits,
            leave: st.annual.leave,
            withheld: st.annual.withheld,
        },
        level,
        fx,
    })
}

/// Real unsigned cents of the year: deflated once by its level.
fn real_of(cents: u64, level: u64) -> Result<u128, Fault> {
    match year::deflate_u(cents, level) {
        Some(real) => Ok(real as u128),
        None => Err(Fault::Range),
    }
}

/// Real signed cents of the year: deflated once by its level.
fn real_gain(cents: i64, level: u64) -> Result<i128, Fault> {
    match year::deflate(cents, level) {
        Some(real) => Ok(real as i128),
        None => Err(Fault::Range),
    }
}

/// A payout of fine units as real cents in both currencies: US, Canadian.
fn payout_of(fine: u64, level: u64, fx: u64) -> Result<(u128, u128), Fault> {
    let usd = match year::deflate_u(fine, level) {
        Some(real) => year::whole(real),
        None => return Err(Fault::Range),
    };
    let cad = year::to_cad(usd, fx)?;
    Ok((usd as u128, cad as u128))
}

/// One owner's sales, copied.
fn copy_sales(v: &Vec<Sale>) -> Vec<Sale> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < v.len() {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// Owner `i`'s year as the engine reads it: each amount deflated once, the
/// payouts and the wages in both currencies.
fn account_owner(r: &Return, i: usize) -> Result<taxes::account::Owner, Fault> {
    let level = r.level;
    let gains = r.gains[i];
    let banks = r.banks[i];
    let benefits = r.annual.benefits[i];
    let leave = r.annual.leave[i];
    Ok(taxes::account::Owner {
        born: r.born[i],
        died: r.died[i],
        wages: (real_of(r.pay[i][0], level)?, real_of(r.pay[i][1], level)?),
        interest: payout_of(r.payouts[i][1], level, r.fx)?,
        dividends: payout_of(r.payouts[i][0], level, r.fx)?,
        parental_ei: real_of(leave[0], level)?,
        top_up: real_of(leave[1], level)?,
        social_security: real_of(benefits[2], level)?,
        cpp: real_of(benefits[0], level)?,
        oas: real_of(benefits[1], level)?,
        governmental: real_of(benefits[3], level)?,
        us_short: real_gain(gains[0], level)?,
        us_long: real_gain(gains[1], level)?,
        canada_gain: real_gain(gains[2], level)?,
        short_loss: real_of(banks[0], level)?,
        long_loss: real_of(banks[1], level)?,
        canada_loss: real_of(banks[2], level)?,
        withheld: real_of(r.annual.withheld[i][CANADA], level)?,
        owing: real_of(r.owing[i], level)?,
        sales: copy_sales(&r.sales[i]),
    })
}

/// **The ledger's year as the tax engine is given it**: both owners' figures
/// as real cents.
pub fn account_year(r: &Return) -> Result<taxes::account::Year, Fault> {
    let mut owners = Vec::new();
    let mut i = 0;
    while i < 2 {
        let o = account_owner(r, i)?;
        owners.push(o);
        i += 1;
    }
    Ok(taxes::account::Year {
        year: r.year,
        owners,
        terminal: r.terminal,
        fx: r.fx as u128,
        per: RATE,
    })
}

/// A signed engine figure as the ledger's cents.
pub(crate) fn signed(cents: i128) -> Result<i64, Fault> {
    if cents < i64::MIN as i128 || cents > i64::MAX as i128 {
        Err(Fault::Range)
    } else {
        Ok(cents as i64)
    }
}

/// An unsigned engine figure as the ledger's cents.
fn unsigned(cents: u128) -> Result<u64, Fault> {
    if cents > u64::MAX as u128 {
        Err(Fault::Range)
    } else {
        Ok(cents as u64)
    }
}

/// A carry out of real cents in nominal cents: indexed back by the `level`.
fn carried(real: u128, level: u64) -> Result<u64, Fault> {
    year::carry_us(unsigned(real)?, level)
}

/// **The engine's assessment as the ledger's tax**: the figures in real cents,
/// what each owner carries out indexed back to nominal cents by the `level`.
pub fn tax_of(a: &taxes::account::Assessment, level: u64) -> Result<Tax, Fault> {
    let first = a.kept[0];
    let second = a.kept[1];
    Ok(Tax {
        gains: signed(a.gains)?,
        due: [signed(a.us)?, signed(a.canada)?],
        base: [unsigned(a.us_base)?, unsigned(a.canada_base)?],
        owing: [carried(first.owing, level)?, carried(second.owing, level)?],
        banks: [
            [
                carried(first.short, level)?,
                carried(first.long, level)?,
                carried(first.canada, level)?,
            ],
            [
                carried(second.short, level)?,
                carried(second.long, level)?,
                carried(second.canada, level)?,
            ],
        ],
    })
}
