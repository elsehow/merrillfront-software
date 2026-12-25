//! What is due (`Facts.law`): each year's payments and sales, assessed by the
//! statutes' engine. Nothing else here builds what the engine is given.
use crate::act::{country, unit};
use crate::figures::figures;
use crate::rule::{larger, smaller};
use crate::*;
use taxes::paying::{self, Payday, Paying};
use taxes::returns::{self, assess, net_due, past59, sales, wrapper, Assessed, GiftClaim, Input};
use taxes::schedule::rate_of;
use taxes::{loss, shelters, signed, to_nat, Flow, Legal, Realized, CANADA_SHELTERS, US_SHELTERS};

/// What one of an asset fetched when something last happened in a year
/// (`prices`).
pub fn price(h: &Household, f: &Facts, year: u32, x: Asset) -> u128 {
    match &h.years[(year - f.first) as usize].prices {
        Some(prices) => prices[x],
        None => h.market.sell[x],
    }
}

/// `n` times `x / y`, rounded down.
fn floor(n: i128, x: u128, y: u128) -> i128 {
    if n < 0 {
        0 - signed((loss(n) * x + (y - 1)) / y)
    } else {
        signed(to_nat(n) * x / y)
    }
}

fn first_day(month: Month) -> Date {
    Date {
        year: (month / 12) as u128,
        month: (month % 12 + 1) as u128,
        day: 1,
    }
}

/// Whether someone died before a year.
fn died(h: &Household, who: Person, year: u32) -> bool {
    match h.died[who] {
        Some(month) => month / 12 < year,
        None => false,
    }
}

/// Whether Canada lets a spouse inherit at cost (`Canada.rollsOver`), as the
/// page assumes.
pub fn rolls_over(who: &Status, spouse: &Status) -> bool {
    who.resident_in_canada && !who.elects_out_of_rollover && spouse.resident_in_canada
}

fn roth(w: Wrapper) -> bool {
    match w {
        Wrapper::Roth => true,
        _ => false,
    }
}

/// Whether an account pays today what the engine takes it to pay: a Roth IRA,
/// only qualified distributions (`Wrapper::Roth`). They are once its owner is
/// 59½ or has died (§ 408A(d)(2)(A)). That five years have passed since the
/// first contribution is given.
pub fn may_pay(h: &Household, f: &Facts, a: Account) -> bool {
    let who = h.owner[a];
    !roth(f.wrapper[a]) || h.died[who].is_some() || past59(&f.born[who], &first_day(h.month))
}

/// Whether someone who lives in Canada puts money into a Roth IRA, which the
/// engine takes never to happen.
fn into_roth(f: &Facts, p: &Payment) -> bool {
    let comes = match p.flow {
        Flow::Contributed => true,
        Flow::Income(_) => true,
        _ => false,
    };
    comes && roth(f.wrapper[p.account]) && f.status[p.person].resident_in_canada
}

fn check(f: &Facts, paid: &Vec<Payment>) {
    let mut i = 0;
    while i < paid.len() {
        assert!(!into_roth(f, &paid[i]));
        i += 1;
    }
}

fn facts(h: &Household, f: &Facts, year: u32, who: Person) -> taxes::Facts {
    let spouse = match f.spouse[who] {
        Some(s) => {
            assert!(rolls_over(&f.status[who], &f.status[s]));
            if died(h, who, year) || died(h, s, year) {
                None
            } else {
                Some(s)
            }
        }
        None => None,
    };
    taxes::Facts {
        member: !died(h, who, year + 1),
        spouse,
        status: f.status[who],
    }
}

/// What each country reads of a person (`US.view`, `Canada.view`).
fn us_view(p: &taxes::Facts) -> Legal {
    let spouse = if p.status.common_law { None } else { p.spouse };
    Legal {
        taxes: p.status.us_citizen || p.status.elects_us_residence && spouse.is_some(),
        spouse,
    }
}

fn canada_view(p: &taxes::Facts) -> Legal {
    Legal {
        taxes: p.status.resident_in_canada,
        spouse: p.spouse,
    }
}

fn realized(s: &Sale, gain: i128) -> Realized {
    Realized {
        date: first_day(s.month),
        account: s.account,
        gain,
    }
}

/// Someone's long-term gains, for the US.
fn long_gains(all: &Vec<Sale>, who: Person) -> Vec<Realized> {
    let mut gains = Vec::new();
    let mut i = 0;
    while i < all.len() {
        if all[i].who == who && all[i].long {
            gains.push(realized(&all[i], counted(&all[i], all[i].us)));
        }
        i += 1;
    }
    gains
}

/// Someone's short-term gains, for the US, added up.
fn short_gain(f: &Facts, all: &Vec<Sale>, who: Person) -> i128 {
    let mut gain = 0;
    let mut i = 0;
    while i < all.len() {
        if all[i].who == who && !all[i].long {
            gain += taxed(&US_SHELTERS, f, &all[i], counted(&all[i], all[i].us));
        }
        i += 1;
    }
    gain
}

/// A gain, if a country taxes it as it is made.
fn taxed(s: &taxes::Shelters, f: &Facts, sale: &Sale, gain: i128) -> i128 {
    if shelters(s, wrapper(&f.wrapper, sale.account)) {
        0
    } else {
        gain
    }
}

/// What counts of a sale's gain in Canada, in US cents.
fn canadian(s: &Sale, loonie: u128) -> i128 {
    floor(counted(s, s.canada), loonie, SCALE)
}

/// Someone's gains, for Canada, in US cents.
fn canada_gains(all: &Vec<Sale>, who: Person, loonie: u128) -> Vec<Realized> {
    let mut gains = Vec::new();
    let mut i = 0;
    while i < all.len() {
        if all[i].who == who {
            gains.push(realized(&all[i], canadian(&all[i], loonie)));
        }
        i += 1;
    }
    gains
}

/// Someone's sales, both countries' gains side by side (`StockSales.residual`).
fn residuals(f: &Facts, all: &Vec<Sale>, who: Person, loonie: u128) -> Vec<sales::Sale> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let s = &all[i];
        let american = taxed(&US_SHELTERS, f, s, counted(s, s.us));
        let canadian = taxed(&CANADA_SHELTERS, f, s, canadian(s, loonie));
        if s.who == who && (american != 0 || canadian != 0) {
            let long = if s.long { american } else { 0 };
            out.push(sales::Sale::projection(american, canadian, long));
        }
        i += 1;
    }
    out
}

fn narrow(n: u128) -> u64 {
    assert!(n <= u64::MAX as u128);
    n as u64
}

fn person(h: &Household, f: &Facts, y: usize, who: Person, carried: Carry) -> returns::Person {
    let year = f.first + y as u32;
    let sales = &h.years[y].sales;
    let facts = facts(h, f, year, who);
    let short = short_gain(f, sales, who);
    returns::Person {
        born: f.born[who],
        us_view: us_view(&facts),
        canada_view: canada_view(&facts),
        facts,
        us_gains: long_gains(sales, who),
        us_short_gain: narrow(to_nat(short)),
        us_short_loss: narrow(loss(short)),
        us_currency_gain: 0,
        us_currency_loss: 0,
        canada_gains: canada_gains(sales, who, price(h, f, year, LOONIE)),
        carried,
        withheld: h.years[y].held[paying::CANADA][who],
        claim: GiftClaim {
            claimed_by: None,
            up_to: None,
        },
    }
}

fn people(h: &Household, f: &Facts, y: usize) -> Vec<returns::Person> {
    let mut people = Vec::new();
    let mut who = 0;
    while who < f.spouse.len() {
        people.push(person(h, f, y, who, carried(h, f, y, who)));
        who += 1;
    }
    people
}

/// Everyone's sales, by person.
fn dispositions(h: &Household, f: &Facts, y: usize) -> Vec<Vec<sales::Sale>> {
    let loonie = price(h, f, f.first + y as u32, LOONIE);
    let mut sales = Vec::new();
    let mut who = 0;
    while who < f.spouse.len() {
        sales.push(residuals(f, &h.years[y].sales, who, loonie));
        who += 1;
    }
    sales
}

/// **A year's returns** (`Facts.returns`, `Facts.carried`), and what follows from
/// them. Of the years before it, it reads only what they closed with.
fn returns_of(h: &Household, f: &Facts, y: usize) -> Assessed {
    let year = f.first + y as u32;
    check(f, &h.years[y].payments);
    let (us_figures, canada_rates) = figures(h, f, year);
    assess(&Input {
        year: year as u128,
        people: people(h, f, y),
        wrappers: f.wrapper.clone(),
        joint: f.joint,
        joint_before: f.joint,
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures,
        canada_rates,
        paid: h.years[y].payments.clone(),
        investment: investment(h, f, y),
        sales: dispositions(h, f, y),
    })
}

/// What someone carries into a year.
fn carried(h: &Household, f: &Facts, y: usize, who: Person) -> Carry {
    if y == 0 {
        f.before[who].clone()
    } else {
        closed(&h.years[y - 1]).carried[who].clone()
    }
}

/// The investment in each account's contract as a year begins.
fn investment(h: &Household, f: &Facts, y: usize) -> Vec<u128> {
    if y == 0 {
        f.investment.clone()
    } else {
        closed(&h.years[y - 1]).investment.clone()
    }
}

/// What a country's instalments for a year are figured on (`Facts.base`).
fn base(h: &Household, f: &Facts, c: usize, y: usize) -> u128 {
    if y == 0 {
        f.last_year[c]
    } else {
        closed(&h.years[y - 1]).base[c]
    }
}

fn closed(year: &Year) -> &Closed {
    match &year.closed {
        Some(closed) => closed,
        None => panic!(),
    }
}

/// When a country's tax is paid (`paying`).
fn law(c: Country) -> Paying {
    paying::of(country(c))
}

/// The month a day of a year's is in (`index`).
fn month_of(d: Payday, year: u32) -> Month {
    12 * (if d.next { year + 1 } else { year }) + (d.month - 1)
}

/// Whether an instalment for a year falls in a month.
fn falls(c: Country, year: u32, month: Month) -> bool {
    let pays = law(c);
    let mut any = false;
    let mut i = 0;
    while i < pays.instalments.len() {
        if month_of(pays.instalments[i].day, year) == month {
            any = true;
        }
        i += 1;
    }
    any
}

/// The instalments for a year that have fallen by this month (`share`). The US
/// counts what is held back toward them.
fn share(h: &Household, f: &Facts, c: Country, y: usize) -> i128 {
    let pays = law(c);
    let sum = fallen(
        &pays,
        base(h, f, country(c), y),
        f.first + y as u32,
        h.month,
    );
    if pays.counts_withheld {
        signed(sum) - signed(held(h, f, c, y))
    } else {
        signed(sum)
    }
}

/// The parts of a base that have fallen due by a month.
fn fallen(pays: &Paying, base: u128, year: u32, month: Month) -> u128 {
    let mut sum = 0;
    let mut i = 0;
    while i < pays.instalments.len() {
        if month_of(pays.instalments[i].day, year) <= month {
            sum += rate_of(pays.instalments[i].share as u128, base);
        }
        i += 1;
    }
    sum
}

/// What has been held back toward a country's tax for a year.
fn held(h: &Household, f: &Facts, c: Country, y: usize) -> u128 {
    let year = &h.years[y];
    let mut sum = 0;
    let mut who = 0;
    while who < f.spouse.len() {
        sum += match c {
            Country::Us => year.held[paying::US][who],
            Country::Canada => year.held[paying::CANADA][who] + year.premiums[who],
        };
        who += 1;
    }
    sum
}

/// **What is due so far toward a year's tax** (`Facts.due`).
fn due(h: &Household, f: &Facts, c: Country, y: usize) -> Bill {
    let year = f.first + y as u32;
    let amount = if month_of(law(c).due, year) <= h.month {
        let whole = closed(&h.years[y]).tax[country(c)] - signed(held(h, f, c, y));
        in_its_money(h, f, c, year, whole)
    } else {
        so_far(h.years[y].paid[country(c)], h.years[y].asked[country(c)])
    };
    Bill {
        word: Word::Tax(c, year),
        asset: unit(c),
        amount,
    }
}

/// Before a year's returns are due: its instalments so far, in the month of one.
fn so_far(paid: i128, asked: Option<i128>) -> i128 {
    match asked {
        Some(asked) => larger(paid, asked),
        None => paid,
    }
}

/// The instalments so far for a year, by country, if one falls this month.
/// `arrive` asks before anything happens in the month, so they are figured on
/// the months before it. Only then is a year assessed before it is over.
pub fn asked(h: &Household, f: &Facts, y: usize) -> [Option<i128>; 2] {
    let year = f.first + y as u32;
    if falls(Country::Us, year, h.month) || falls(Country::Canada, year, h.month) {
        let a = returns_of(h, f, y);
        let (american, canadian) = net_due(&a.year, a.refund);
        [
            instalments(h, f, Country::Us, y, american),
            instalments(h, f, Country::Canada, y, canadian),
        ]
    } else {
        [None, None]
    }
}

/// Their share of the base, or of the tax so far if that is less.
fn instalments(h: &Household, f: &Facts, c: Country, y: usize, tax: i128) -> Option<i128> {
    let year = f.first + y as u32;
    if falls(c, year, h.month) {
        let whole = larger(0, tax - signed(held(h, f, c, y)));
        let least = smaller(share(h, f, c, y), whole);
        Some(in_its_money(h, f, c, year, least))
    } else {
        None
    }
}

/// US cents in a country's own, at a year's rate.
fn in_its_money(h: &Household, f: &Facts, c: Country, year: u32, n: i128) -> i128 {
    match c {
        Country::Us => n,
        Country::Canada => floor(n, SCALE, price(h, f, year, LOONIE)),
    }
}

/// **The law of the US and Canada**: every year's bill so far.
pub fn bills(h: &Household, f: &Facts) -> Vec<Bill> {
    let mut bills = Vec::new();
    let mut y = 0;
    while y < h.years.len() {
        bills.push(due(h, f, Country::Us, y));
        bills.push(due(h, f, Country::Canada, y));
        y += 1;
    }
    bills
}

/// What follows from the returns of the year before this one. `arrive` asks
/// as February begins, before anything happens in it. Something happened in
/// that year, or its prices would be today's for ever.
pub fn close(h: &Household, f: &Facts) -> Closed {
    let y = h.years.len() - 2;
    assert!(h.years[y].prices.is_some());
    let a = returns_of(h, f, y);
    let (american, canadian) = net_due(&a.year, a.refund);
    Closed {
        tax: [american, canadian],
        base: [a.us_base, a.canada_base],
        carried: a.carried,
        investment: a.year.investment,
    }
}
