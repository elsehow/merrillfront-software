//! A Canadian return for a year (`Law/Canada/Year.lean`).
use crate::canada::{
    additional_tax, capital, carry_room, contributions, deduction, federal, loss_deduction,
    losses_out, new_room, non_business_income_tax, over_fifteen, provincial, recovery, return_tax,
    total_gifts, Income, Rates, Return,
};
use crate::schedule::{forward_year, share, Moved};
use crate::{
    copy_list, income_total, kinds_total, list_sum, min, nothing, sub, zeros, Kind, PerKind,
    PerSource,
};

/// What one person carries from year to year in Canada, each list from the
/// earliest year (`Canada.Carry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carry {
    pub minimum: Vec<u128>,
    pub rrsp_room: u128,
    pub losses: u128,
    pub gifts: Vec<u128>,
    pub owing: u128,
}

/// Nothing carried (`Canada.Carry.none`).
pub fn carry_none() -> Carry {
    Carry {
        minimum: zeros(7),
        rrsp_room: 0,
        losses: 0,
        gifts: zeros(5),
        owing: 0,
    }
}

/// A copy of what is carried.
pub fn copy_carry(c: &Carry) -> Carry {
    Carry {
        minimum: copy_list(&c.minimum),
        gifts: copy_list(&c.gifts),
        ..*c
    }
}

/// One person's year as Canada reads it (`Canada.Member`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub income: Income,
    /// What is taxed of it, but for gains.
    pub arising: crate::Income,
    pub aged: bool,
    pub death_year: bool,
    pub given: u128,
    pub premiums: u128,
    pub withheld: u128,
    pub carried: Carry,
}

/// Tax another country charges on the income arising there
/// (`Canada.Foreign`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Foreign {
    pub paid: PerKind<u128>,
    /// The most Canada need credit of it.
    pub most: PerKind<u128>,
}

/// A Canadian return for the year (`Canada.Assessed`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assessed {
    pub filed: Return,
    pub federal: u128,
    pub provincial: u128,
    pub recovery: u128,
    pub contributions: u128,
    /// The tax before the credit for foreign tax, and what it is on.
    pub before: u128,
    pub base: crate::Income,
    /// That credit, on each kind of income.
    pub credited: PerKind<u128>,
    pub minimum: Moved,
    pub gifts: Moved,
    pub carries: Carry,
}

/// What the return owes for the year (`Assessed.due`).
pub fn due(a: &Assessed) -> u128 {
    a.federal + a.provincial + a.recovery + a.contributions
}

/// The tax each kind of income from each source bears (`Assessed.bears`).
pub fn bears(a: &Assessed) -> crate::Income {
    let (t, b) = (a.before, &a.base);
    let all = income_total(b);
    crate::Income {
        wages: shares(t, &b.wages, all),
        interest: shares(t, &b.interest, all),
        dividends: shares(t, &b.dividends, all),
        gains: shares(t, &b.gains, all),
        pensions: shares(t, &b.pensions, all),
        benefits: shares(t, &b.benefits, all),
    }
}

fn shares(amount: u128, x: &PerSource<u128>, all: u128) -> PerSource<u128> {
    PerSource {
        us: share(amount, x.us, all),
        canada: share(amount, x.canada, all),
        resourced: share(amount, x.resourced, all),
    }
}

/// The income arising in the other country, by kind.
fn from_abroad(x: &crate::Income) -> PerKind<u128> {
    PerKind {
        wages: x.wages.us,
        interest: x.interest.us,
        dividends: x.dividends.us,
        gains: x.gains.us,
        pensions: x.pensions.us,
        benefits: x.benefits.us,
    }
}

/// s. 20(11)'s deduction (`Member.deducted`).
fn deducted(from: &PerKind<u128>, paid: &PerKind<u128>) -> u128 {
    kinds_total(&PerKind {
        wages: over_fifteen(Kind::Wages, from.wages, paid.wages),
        interest: over_fifteen(Kind::Interest, from.interest, paid.interest),
        dividends: over_fifteen(Kind::Dividends, from.dividends, paid.dividends),
        gains: over_fifteen(Kind::Gains, from.gains, paid.gains),
        pensions: over_fifteen(Kind::Pensions, from.pensions, paid.pensions),
        benefits: over_fifteen(Kind::Benefits, from.benefits, paid.benefits),
    })
}

/// What may be credited of the tax on one kind (`Member.creditable`).
fn creditable_on(k: Kind, from: u128, paid: u128, most: u128) -> u128 {
    min(non_business_income_tax(k, from, paid), most)
}

fn creditable(from: &PerKind<u128>, f: &Foreign) -> PerKind<u128> {
    let (t, m) = (&f.paid, &f.most);
    PerKind {
        wages: creditable_on(Kind::Wages, from.wages, t.wages, m.wages),
        interest: creditable_on(Kind::Interest, from.interest, t.interest, m.interest),
        dividends: creditable_on(Kind::Dividends, from.dividends, t.dividends, m.dividends),
        gains: creditable_on(Kind::Gains, from.gains, t.gains, m.gains),
        pensions: creditable_on(Kind::Pensions, from.pensions, t.pensions, m.pensions),
        benefits: creditable_on(Kind::Benefits, from.benefits, t.benefits, m.benefits),
    }
}

/// The return (`Member.filed`).
fn filed(x: &Member, foreign: u128, deducted: u128, foreign_tax: u128) -> Return {
    Return {
        income: Income {
            interest: sub(x.income.interest, deducted),
            ..x.income
        },
        aged: x.aged,
        rrsp_deduction: deduction(x.premiums, x.premiums, x.carried.rrsp_room),
        foreign,
        foreign_tax,
        carried: list_sum(&x.carried.minimum, 0),
        net_capital_losses: x.carried.losses,
        gifts: list_sum(&x.carried.gifts, 0) + x.given,
        death_year: x.death_year,
    }
}

/// What is taxed (`Member.base`).
fn base(x: &Member, f: &Return, deducted: u128) -> crate::Income {
    crate::Income {
        gains: PerSource {
            canada: sub(capital(&f.income), loss_deduction(f)),
            ..nothing()
        },
        dividends: PerSource {
            us: sub(x.arising.dividends.us, deducted),
            ..x.arising.dividends
        },
        ..x.arising
    }
}

/// `amount` on each kind, in proportion to `x`.
pub fn by_kind(amount: u128, x: &PerKind<u128>, all: u128) -> PerKind<u128> {
    PerKind {
        wages: share(amount, x.wages, all),
        interest: share(amount, x.interest, all),
        dividends: share(amount, x.dividends, all),
        gains: share(amount, x.gains, all),
        pensions: share(amount, x.pensions, all),
        benefits: share(amount, x.benefits, all),
    }
}

/// A Canadian return for the year (`Canada.assess`).
pub fn assess(r: &Rates, x: &Member, foreign: &Foreign) -> Assessed {
    let from = from_abroad(&x.arising);
    let deducted = deducted(&from, &foreign.paid);
    let creditable = creditable(&from, foreign);
    let f = filed(
        x,
        sub(kinds_total(&from), deducted),
        deducted,
        kinds_total(&creditable),
    );
    let before = return_tax(
        r,
        &Return {
            foreign_tax: 0,
            ..f
        },
    );
    let (federal, provincial, recovery) = (federal(r, &f), provincial(r, &f), recovery(r, &f));
    let after = federal + provincial + recovery;
    let (minimum_left, minimum) =
        forward_year(&x.carried.minimum, carry_room(r, &f), additional_tax(r, &f));
    let (gifts_left, gifts) = forward_year(&x.carried.gifts, total_gifts(r, &f), x.given);
    let wages = f.income.employment;
    Assessed {
        filed: f,
        federal,
        provincial,
        recovery,
        contributions: contributions(&r.payroll, wages, f.income.top_up),
        before,
        base: base(x, &f, deducted),
        credited: by_kind(sub(before, after), &creditable, f.foreign_tax),
        minimum,
        gifts,
        carries: Carry {
            minimum: minimum_left,
            rrsp_room: sub(x.carried.rrsp_room, f.rrsp_deduction)
                + new_room(r.rrsp_limit, wages, 0),
            losses: losses_out(&f),
            gifts: gifts_left,
            owing: sub(after, x.withheld),
        },
    }
}
