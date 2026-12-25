//! The ledger's year (`AccountYear`): two owners' real figures in whole
//! cents, who of them files, the engine's input (`AccountYear.input`), and
//! the year's tax with and without its gains and carried losses.
//!
//! US amounts are US cents. Each owner's Canadian wages, payouts and gain,
//! and the Canadian loss they carry, are Canadian cents, at `fx` over `per`
//! US cents a Canadian cent: the income and the gain to the nearest cent, a
//! half to the even one (`currency::at_rate`); the carried loss a half up,
//! both ways (`currency::half_up`). Canada's figures are its table's at the
//! rate (`currency::canada_at`).
//!
//! Every payment and gain is dated the year's last day. Each person who
//! files is given one account of each wrapper in [`WRAPPERS`]: the cents both
//! countries read go to the ordinary account; what only the US reads, to the
//! TFSA, which Canada shelters; what only Canada reads, to the HSA, which the
//! US shelters. Each carries nothing in but their capital losses and last
//! year's Canadian net tax owing.

use crate::canada::Rates;
use crate::currency::{at_rate, canada_at, half_up};
use crate::returns::{self, carry_none, sales::Sale, GiftClaim, Input, Person, Returns};
use crate::us::{owed_total, Figures};
use crate::{loss, min, sub, to_nat, Date, Facts, Flow, Item, Legal, Payment, Program};
use crate::{Realized, Shelters, Status, Wrapper};

/// One owner's year, in real cents.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Owner {
    pub born: Date,
    /// The day they died, if they have.
    pub died: Option<Date>,
    /// Wages, interest and dividends: US cents, and Canadian cents for
    /// Canada's return.
    pub wages: (u128, u128),
    pub interest: (u128, u128),
    pub dividends: (u128, u128),
    /// Canadian maternity and parental EI, and the employer's qualifying
    /// top-up, US cents.
    pub parental_ei: u128,
    pub top_up: u128,
    /// Social security, CPP and OAS, and the governmental plan's fully
    /// taxable withdrawals, US cents.
    pub social_security: u128,
    pub cpp: u128,
    pub oas: u128,
    pub governmental: u128,
    /// The US short-term and long-term nets, US cents, and the Canadian net
    /// gain, Canadian cents; a loss below nothing.
    pub us_short: i128,
    pub us_long: i128,
    pub canada_gain: i128,
    /// The US short-term and long-term losses carried in, US cents, and the
    /// Canadian net capital loss, Canadian cents.
    pub short_loss: u128,
    pub long_loss: u128,
    pub canada_loss: u128,
    /// Tax withheld toward Canada in the year, and the Canadian net tax
    /// owing of the year before, US cents.
    pub withheld: u128,
    pub owing: u128,
    /// The year's sale rows, in the cents of the two books.
    pub sales: Vec<Sale>,
}

/// A year of the ledger: its owners in household order, two spouses; the
/// day every owner who files is taken to die on, if the year is an estate's
/// quote; and the rate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Year {
    pub year: u128,
    pub owners: Vec<Owner>,
    pub terminal: Option<Date>,
    pub fx: u128,
    pub per: u128,
}

/// What an owner carries out of the year: the Canadian net tax owing, US
/// cents; the US short-term and long-term capital losses, US cents; and the
/// Canadian net capital loss, Canadian cents. Nothing for an owner who has
/// died or does not file.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Kept {
    pub owing: u128,
    pub short: u128,
    pub long: u128,
    pub canada: u128,
}

/// The year's tax, US cents: each country's, the US's less what it refunds
/// of the year before's; what the gains, sales and carried losses add to the
/// two; the bases of the next year's instalments; and what each owner keeps,
/// in household order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assessment {
    pub us: i128,
    pub canada: i128,
    pub gains: i128,
    pub us_base: u128,
    pub canada_base: u128,
    pub kept: Vec<Kept>,
}

/// Each person's accounts, in order.
pub const WRAPPERS: [Wrapper; 7] = [
    Wrapper::Ordinary,
    Wrapper::Rrsp,
    Wrapper::Tfsa,
    Wrapper::Ira,
    Wrapper::Elective,
    Wrapper::Governmental,
    Wrapper::Hsa,
];

/// The places among them of the accounts payments go to.
const ORDINARY: usize = 0;
const TFSA: usize = 2;
const GOVERNMENTAL: usize = 5;
const HSA: usize = 6;

/// What the US shelters: its own plans, a [`Wrapper::Roth`] among them, an RRSP
/// under Rev. Proc. 2014-55, a 529 plan and an HSA; not a TFSA.
pub const US_SHELTERS: Shelters = Shelters {
    ordinary: false,
    rrsp: true,
    tfsa: false,
    ira: true,
    plan529: true,
    hsa: true,
    elective: true,
    governmental: true,
    roth: true,
};

/// What Canada shelters: its own plans, and a US plan under the treaty's
/// Art. XVIII(7), a [`Wrapper::Roth`] among them; not a 529 plan or an HSA.
pub const CANADA_SHELTERS: Shelters = Shelters {
    ordinary: false,
    rrsp: true,
    tfsa: true,
    ira: true,
    plan529: false,
    hsa: false,
    elective: true,
    governmental: true,
    roth: true,
};

/// The most a short-term net may be either way, in cents: 2⁵⁰ dollars.
pub const SHORT_BOUND: u128 = 112_589_990_684_262_400;

/// The most the year's sale rows may come to, every gain and loss of both
/// books counted: 2⁵⁰ cents.
pub const SALES_BOUND: u128 = 1_125_899_906_842_624;

/// Whether an owner files for `year`: alive at its start.
pub fn files(died: Option<Date>, year: u128) -> bool {
    match died {
        None => true,
        Some(d) => d.year >= year,
    }
}

/// The day an owner who files is taken to have died: their own, or the
/// estate's quote.
fn died_on(o: &Owner, terminal: Option<Date>) -> Option<Date> {
    match o.died {
        Some(d) => Some(d),
        None => terminal,
    }
}

/// Whether a death came in a year before `year`.
fn before(died: Option<Date>, year: u128) -> bool {
    match died {
        None => false,
        Some(d) => d.year < year,
    }
}

/// Whether an owner died in the year before `year`.
fn died_last_year(owners: &Vec<Owner>, year: u128) -> bool {
    let mut k = 0;
    while k < owners.len() {
        match owners[k].died {
            None => {}
            Some(d) => {
                if d.year + 1 == year {
                    return true;
                }
            }
        }
        k += 1;
    }
    false
}

/// A net gain at the rate, to the nearest cent, a half to the even one, a
/// loss as its size is.
pub fn gain_at(gain: i128, num: u128, den: u128) -> i128 {
    if gain < 0 {
        0 - at_rate(loss(gain), num, den) as i128
    } else {
        at_rate(to_nat(gain), num, den) as i128
    }
}

/// A gain's size, a loss's as a gain's.
fn size(gain: i128) -> u128 {
    to_nat(gain) + loss(gain)
}

fn push_payment(
    paid: &mut Vec<Payment>,
    p: usize,
    date: Date,
    at: usize,
    amount: u128,
    flow: Flow,
) {
    if amount > 0 {
        paid.push(Payment {
            person: p,
            date,
            account: p * 7 + at,
            amount,
            flow,
        });
    }
}

/// Income both countries read: the cents both do to the ordinary account,
/// the rest to the account the other country shelters.
fn push_income(paid: &mut Vec<Payment>, p: usize, date: Date, item: Item, us: u128, ca: u128) {
    let both = min(us, ca);
    push_payment(paid, p, date, ORDINARY, both, Flow::Income(item, None));
    push_payment(paid, p, date, TFSA, sub(us, both), Flow::Earned(item));
    push_payment(paid, p, date, HSA, sub(ca, both), Flow::Earned(item));
}

/// A net gain in the ordinary account, dated `date`: nothing if none.
fn record(gain: i128, p: usize, date: Date) -> Vec<Realized> {
    let mut out = Vec::new();
    if gain != 0 {
        out.push(Realized {
            date,
            account: p * 7 + ORDINARY,
            gain,
        });
    }
    out
}

/// A copy of the year's sale rows.
fn copy_sales(v: &Vec<Sale>) -> Vec<Sale> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < v.len() {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// The `p`th of the `n` people who file, owner `o`, whose spouse is owner
/// `other` if two file.
fn person(y: &Year, o: &Owner, other: &Owner, p: usize, n: usize, date: Date) -> Person {
    let died = died_on(o, y.terminal);
    let spouse = if n == 2 && !before(died_on(other, y.terminal), y.year) && !before(died, y.year) {
        Some(1 - p)
    } else {
        None
    };
    let member = match died {
        None => true,
        Some(d) => d.year > y.year,
    };
    let mut carried = carry_none(n * 7);
    carried.us_losses.short = o.short_loss;
    carried.us_losses.long = o.long_loss;
    carried.canada_losses = half_up(o.canada_loss, y.fx, y.per);
    carried.owing = o.owing;
    Person {
        facts: Facts {
            member,
            spouse,
            status: Status {
                us_citizen: true,
                resident_in_canada: true,
                elects_out_of_rollover: false,
                elects_us_residence: false,
                common_law: false,
            },
        },
        born: o.born,
        us_view: Legal {
            taxes: true,
            spouse,
        },
        canada_view: Legal {
            taxes: true,
            spouse,
        },
        us_gains: record(o.us_long, p, date),
        us_short_gain: to_nat(o.us_short) as u64,
        us_short_loss: loss(o.us_short) as u64,
        us_currency_gain: 0,
        us_currency_loss: 0,
        canada_gains: record(gain_at(o.canada_gain, y.fx, y.per), p, date),
        carried,
        withheld: o.withheld,
        claim: GiftClaim {
            claimed_by: None,
            up_to: None,
        },
    }
}

/// The payments of the `p`th person who files, owner `o`.
fn pay(paid: &mut Vec<Payment>, y: &Year, o: &Owner, p: usize, date: Date) {
    let interest = at_rate(o.interest.1, y.fx, y.per);
    push_income(paid, p, date, Item::Interest(false), o.interest.0, interest);
    let dividends = at_rate(o.dividends.1, y.fx, y.per);
    let qualified = Item::Dividends(true, false, true);
    push_income(paid, p, date, qualified, o.dividends.0, dividends);
    let wages = at_rate(o.wages.1, y.fx, y.per);
    push_income(paid, p, date, Item::Wages(false, false), o.wages.0, wages);
    let ei = Flow::Income(Item::ParentalEi, None);
    push_payment(paid, p, date, ORDINARY, o.parental_ei, ei);
    let top_up = Flow::Income(Item::QualifyingTopUp, None);
    push_payment(paid, p, date, ORDINARY, o.top_up, top_up);
    let ss = Flow::Income(Item::Benefits(Program::SocialSecurity), None);
    push_payment(paid, p, date, ORDINARY, o.social_security, ss);
    let cpp = Flow::Income(Item::Benefits(Program::Cpp), None);
    push_payment(paid, p, date, ORDINARY, o.cpp, cpp);
    let oas = Flow::Income(Item::Benefits(Program::Oas), None);
    push_payment(paid, p, date, ORDINARY, o.oas, oas);
    let withdrawn = Flow::Withdrawn(o.governmental);
    push_payment(paid, p, date, GOVERNMENTAL, o.governmental, withdrawn);
}

/// Whether the engine takes a sale row: a projection, with a loss rule of at
/// most 100%.
fn projection(s: &Sale) -> bool {
    match s.paid_us {
        Some(_) => false,
        None => s.loss_rule.highest_rate_ppm <= 1_000_000,
    }
}

/// `total` and the gains and losses of both books on the rows: none past
/// the bound, or at a row the engine does not take.
fn rows_total(rows: &Vec<Sale>, total: u128) -> Option<u128> {
    let mut total = total;
    let mut j = 0;
    while j < rows.len() {
        let s = &rows[j];
        if !projection(s) {
            return None;
        }
        total += size(s.us);
        if total > SALES_BOUND {
            return None;
        }
        total += size(s.canada);
        if total > SALES_BOUND {
            return None;
        }
        total += size(s.long);
        if total > SALES_BOUND {
            return None;
        }
        j += 1;
    }
    Some(total)
}

/// Whether the engine takes the figures of the owners who file: a quote of
/// something over something, each short-term net within its bound, and
/// sale rows it takes coming to at most their bound.
pub fn takes(y: &Year, filing: &Vec<usize>) -> bool {
    if y.fx == 0 || y.per == 0 {
        return false;
    }
    let mut total = 0;
    let mut i = 0;
    while i < filing.len() {
        let o = &y.owners[filing[i]];
        if size(o.us_short) > SHORT_BOUND {
            return false;
        }
        match rows_total(&o.sales, total) {
            Some(t) => total = t,
            None => return false,
        }
        i += 1;
    }
    true
}

/// The places of the owners who file for the year, in household order.
pub fn filing(y: &Year) -> Vec<usize> {
    let mut out = Vec::new();
    let mut k = 0;
    while k < y.owners.len() {
        if files(y.owners[k].died, y.year) {
            out.push(k);
        }
        k += 1;
    }
    out
}

/// **The engine's input for the year** (`AccountYear.input`), for the
/// owners in `filing`, one or two, with the US's figures.
pub fn input(y: &Year, filing: &Vec<usize>, us_figures: Figures, canada: &Rates) -> Input {
    let date = Date {
        year: y.year,
        month: 12,
        day: 31,
    };
    let n = filing.len();
    let mut people = Vec::new();
    let mut wrappers = Vec::new();
    let mut paid = Vec::new();
    let mut sales = Vec::new();
    let mut p = 0;
    while p < n {
        let o = &y.owners[filing[p]];
        let other = &y.owners[filing[n - 1 - p]];
        people.push(person(y, o, other, p, n, date));
        let mut w = 0;
        while w < 7 {
            wrappers.push(WRAPPERS[w]);
            w += 1;
        }
        pay(&mut paid, y, o, p, date);
        sales.push(copy_sales(&o.sales));
        p += 1;
    }
    Input {
        year: y.year,
        people,
        wrappers,
        joint: n == 2,
        joint_before: n == 2 || died_last_year(&y.owners, y.year),
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures,
        canada_rates: canada_at(canada, y.fx, y.per),
        paid,
        sales,
    }
}

/// Each country's tax on the returns, the US's less what they refund of the
/// year before's.
pub fn net_due(r: &Returns) -> (i128, i128) {
    let mut owed = 0;
    let mut i = 0;
    while i < r.us.len() {
        owed += owed_total(&r.us[i].owed);
        i += 1;
    }
    let mut canadian = 0;
    let mut j = 0;
    while j < r.canada.len() {
        let c = &r.canada[j];
        canadian += c.federal + c.provincial + c.recovery + c.contributions;
        j += 1;
    }
    (owed as i128 - returns::refund(r) as i128, canadian as i128)
}

/// The input without its gains, sales and carried capital losses, and
/// whether it had any.
fn clear_capital(x: &mut Input) -> bool {
    let mut had = false;
    let mut p = 0;
    while p < x.people.len() {
        let q = &mut x.people[p];
        if q.us_gains.len() > 0
            || q.canada_gains.len() > 0
            || q.us_short_gain != 0
            || q.us_short_loss != 0
            || q.carried.us_losses.short != 0
            || q.carried.us_losses.long != 0
            || q.carried.canada_losses != 0
        {
            had = true;
        }
        q.us_gains = Vec::new();
        q.canada_gains = Vec::new();
        q.us_short_gain = 0;
        q.us_short_loss = 0;
        q.carried.us_losses.short = 0;
        q.carried.us_losses.long = 0;
        q.carried.canada_losses = 0;
        p += 1;
    }
    let mut s = 0;
    while s < x.sales.len() {
        if x.sales[s].len() > 0 {
            had = true;
        }
        s += 1;
    }
    x.sales = Vec::new();
    had
}

/// Nothing kept, for `n` owners.
fn none_kept(n: usize) -> Vec<Kept> {
    let mut kept = Vec::new();
    let mut k = 0;
    while k < n {
        kept.push(Kept {
            owing: 0,
            short: 0,
            long: 0,
            canada: 0,
        });
        k += 1;
    }
    kept
}

/// Whether an owner has not died.
fn alive(o: &Owner) -> bool {
    match o.died {
        None => true,
        Some(_) => false,
    }
}

/// What the `p`th person who files carries out of the assessed year, their
/// Canadian loss back in Canadian cents.
fn kept_of(y: &Year, settled: &returns::Assessed, p: usize) -> Kept {
    let c = &settled.year.carried[p];
    Kept {
        owing: settled.carried[p].owing,
        short: c.us_losses.short,
        long: c.us_losses.long,
        canada: half_up(c.canada_losses, y.per, y.fx),
    }
}

/// What each owner keeps of the assessed year: what the people who file and
/// have not died carry out, nothing for the rest.
fn keep(y: &Year, filing: &Vec<usize>, settled: &returns::Assessed) -> Vec<Kept> {
    let mut kept = none_kept(y.owners.len());
    let mut p = 0;
    while p < filing.len() && p < settled.year.carried.len() && p < settled.carried.len() {
        if alive(&y.owners[filing[p]]) {
            kept[filing[p]] = kept_of(y, settled, p);
        }
        p += 1;
    }
    kept
}

/// Each country's tax without the input's gains, sales and carried capital
/// losses: `due` if it has none.
fn without_capital(x: &mut Input, due: (i128, i128)) -> (i128, i128) {
    if clear_capital(x) {
        net_due(&returns::assemble(x))
    } else {
        due
    }
}

/// The year's tax for the owners in `filing`, which the engine takes.
fn tax(y: &Year, filing: &Vec<usize>, us_figures: Figures, canada: &Rates) -> Assessment {
    let mut x = input(y, filing, us_figures, canada);
    let settled = returns::assess(&x);
    let due = net_due(&settled.year);
    let kept = keep(y, filing, &settled);
    let base = without_capital(&mut x, due);
    Assessment {
        us: due.0,
        canada: due.1,
        gains: due.0 + due.1 - base.0 - base.1,
        us_base: settled.us_base,
        canada_base: settled.canada_base,
        kept,
    }
}

/// **The year's tax** (`AccountYear.assess`), with the US's figures and
/// Canada's table in Canadian cents:
/// nothing if no owner files; else the engine's assessment, and the same
/// without gains, sales or carried losses, whose difference is what they
/// add; and what each owner who files and has not died keeps. None if the
/// engine does not take the owners' figures.
pub fn assess(y: &Year, us_figures: Figures, canada: &Rates) -> Option<Assessment> {
    let filing = filing(y);
    if filing.len() == 0 {
        Some(Assessment {
            us: 0,
            canada: 0,
            gains: 0,
            us_base: 0,
            canada_base: 0,
            kept: none_kept(y.owners.len()),
        })
    } else if takes(y, &filing) {
        Some(tax(y, &filing, us_figures, canada))
    } else {
        None
    }
}
