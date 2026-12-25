//! The treaty between the two countries' returns (`Law/Treaty/Year.lean`).
use crate::canada;
use crate::treaty::{self, Item};
use crate::us;
use crate::us::rates::{Figures, Filing};
use crate::us::tax_return::Totals;
use crate::{contains, no_income, pick, same_kind, Income, Kind, PerKind, PerSource};

/// What the US tells Canada of a person (`CanadaUS.FromUS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FromUs {
    pub tax: PerKind<u128>,
    pub if_not_citizen: PerKind<u128>,
}

/// What Canada tells the US of a person (`CanadaUS.FromCanada`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FromCanada {
    pub tax: Income,
    pub deduction: PerKind<u128>,
}

/// What the treaty reads of everyone, each by person (`CanadaUS.Resident`):
/// their year as each country reads it, the items that arise in the US, and
/// whether they are married.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Residents {
    pub american: Vec<us::year::Member>,
    pub canadian: Vec<Option<canada::year::Member>>,
    pub arising: Vec<Vec<(u128, Item)>>,
    pub married: Vec<bool>,
}

/// A year's returns (`CanadaUS.Year`), Canada's by person.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Year {
    pub us: Vec<us::year::Assessed>,
    pub canada: Vec<Option<canada::year::Assessed>>,
}

/// The first return with `p` on it.
fn group_of(returns: &Vec<(Vec<usize>, Filing)>, p: usize) -> Option<&(Vec<usize>, Filing)> {
    let mut i = 0;
    while i < returns.len() {
        if contains(&returns[i].0, p) {
            return Some(&returns[i]);
        }
        i += 1;
    }
    None
}

/// The items of a kind.
fn of_kind(items: &Vec<(u128, Item)>, k: Kind) -> Vec<(u128, Item)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < items.len() {
        if same_kind(treaty::kind(items[i].1), k) {
            out.push(items[i]);
        }
        i += 1;
    }
    out
}

/// What the US would tax a non-citizen on each kind arising in the US.
fn if_not_citizen(y: &Figures, married: bool, items: &Vec<(u128, Item)>) -> PerKind<u128> {
    PerKind {
        wages: treaty::non_citizen_tax(y, married, &of_kind(items, Kind::Wages)),
        interest: treaty::non_citizen_tax(y, married, &of_kind(items, Kind::Interest)),
        dividends: treaty::non_citizen_tax(y, married, &of_kind(items, Kind::Dividends)),
        gains: treaty::non_citizen_tax(y, married, &of_kind(items, Kind::Gains)),
        pensions: treaty::non_citizen_tax(y, married, &of_kind(items, Kind::Pensions)),
        benefits: treaty::non_citizen_tax(y, married, &of_kind(items, Kind::Benefits)),
    }
}

/// What everyone's year adds to a US return.
fn all_totals(of: &Vec<us::year::Member>) -> Vec<Totals> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < of.len() {
        out.push(us::tax_return::member_totals(&of[p].received));
        p += 1;
    }
    out
}

/// The US tax on what `p` was paid in the US, on the return they are on.
fn home_tax(
    y: &Figures,
    returns: &Vec<(Vec<usize>, Filing)>,
    of: &Residents,
    each: &Vec<Totals>,
    p: usize,
) -> PerKind<u128> {
    match group_of(returns, p) {
        None => crate::no_kind(),
        Some(g) => us::year::home_tax(y, g.1, &pick(each, &g.0), &of.american[p].received),
    }
}

/// `CanadaUS.fromUS`, of everyone.
fn from_us(y: &Figures, returns: &Vec<(Vec<usize>, Filing)>, of: &Residents) -> Vec<FromUs> {
    let each = all_totals(&of.american);
    let mut out = Vec::new();
    let mut p = 0;
    while p < of.american.len() {
        out.push(FromUs {
            tax: home_tax(y, returns, of, &each, p),
            if_not_citizen: if_not_citizen(y, of.married[p], &of.arising[p]),
        });
        p += 1;
    }
    out
}

/// A person's Canadian return, if Canada taxes them (`CanadaUS.canadian`).
fn canadian(
    r: &canada::income_tax::Rates,
    x: &Option<canada::year::Member>,
    us: &FromUs,
) -> Option<canada::year::Assessed> {
    match x {
        None => None,
        Some(x) => {
            let foreign = canada::year::Foreign {
                paid: us.tax,
                most: us.if_not_citizen,
            };
            Some(canada::year::assess(r, x, &foreign))
        }
    }
}

/// Everyone's.
fn all_canadian(
    r: &canada::income_tax::Rates,
    of: &Residents,
    us: &Vec<FromUs>,
) -> Vec<Option<canada::year::Assessed>> {
    let mut out = Vec::new();
    let mut p = 0;
    while p < of.canadian.len() {
        out.push(canadian(r, &of.canadian[p], &us[p]));
        p += 1;
    }
    out
}

/// `CanadaUS.fromCanada`.
fn from_canada(c: &Option<canada::year::Assessed>) -> FromCanada {
    match c {
        None => FromCanada {
            tax: no_income(),
            deduction: crate::no_kind(),
        },
        Some(c) => FromCanada {
            tax: canada::year::bears(c),
            deduction: c.credited,
        },
    }
}

/// The credit the US allows on a person's income arising in the US
/// (`CanadaUS.credit`).
fn credit(us: &FromUs, canada: &FromCanada) -> u128 {
    let (u, n, c, d) = (&us.tax, &us.if_not_citizen, &canada.tax, &canada.deduction);
    treaty::us_credit(u.wages, n.wages, c.wages.us, d.wages)
        + treaty::us_credit(u.interest, n.interest, c.interest.us, d.interest)
        + treaty::us_credit(u.dividends, n.dividends, c.dividends.us, d.dividends)
        + treaty::us_credit(u.gains, n.gains, c.gains.us, d.gains)
        + treaty::us_credit(u.pensions, n.pensions, c.pensions.us, d.pensions)
        + treaty::us_credit(u.benefits, n.benefits, c.benefits.us, d.benefits)
}

/// What is left of Canada's tax on one kind (`CanadaUS.left`).
fn left_on(us: u128, not: u128, canada: &PerSource<u128>, deduction: u128) -> PerSource<u128> {
    PerSource {
        us: treaty::leftover(us, not, canada.us, deduction),
        ..*canada
    }
}

/// On each.
fn left(us: &FromUs, canada: &FromCanada) -> Income {
    let (u, n, c, d) = (&us.tax, &us.if_not_citizen, &canada.tax, &canada.deduction);
    Income {
        wages: left_on(u.wages, n.wages, &c.wages, d.wages),
        interest: left_on(u.interest, n.interest, &c.interest, d.interest),
        dividends: left_on(u.dividends, n.dividends, &c.dividends, d.dividends),
        gains: left_on(u.gains, n.gains, &c.gains, d.gains),
        pensions: left_on(u.pensions, n.pensions, &c.pensions, d.pensions),
        benefits: left_on(u.benefits, n.benefits, &c.benefits, d.benefits),
    }
}

/// Everyone's tax left to Canada, and the credit besides.
fn relief(
    us: &Vec<FromUs>,
    returned: &Vec<Option<canada::year::Assessed>>,
) -> (Vec<Income>, Vec<u128>) {
    let mut paid = Vec::new();
    let mut treaty = Vec::new();
    let mut p = 0;
    while p < us.len() {
        let c = from_canada(&returned[p]);
        paid.push(left(&us[p], &c));
        treaty.push(credit(&us[p], &c));
        p += 1;
    }
    (paid, treaty)
}

/// **A year under both countries' law, in the treaty's order**
/// (`CanadaUS.year`).
pub fn year(
    y: &Figures,
    r: &canada::income_tax::Rates,
    returns: &Vec<(Vec<usize>, Filing)>,
    of: &Residents,
) -> Year {
    let told = from_us(y, returns, of);
    let canada = all_canadian(r, of, &told);
    let (paid, treaty) = relief(&told, &canada);
    let mut out = Vec::new();
    let mut i = 0;
    while i < returns.len() {
        let g = &returns[i];
        out.push(us::year::assess(y, g.1, &g.0, &of.american, &paid, &treaty));
        i += 1;
    }
    Year { us: out, canada }
}
