//! The treaty's ordering of the two credits for a US citizen resident in
//! Canada (`Law/Treaty/CanadaUS.lean`).

use crate::currency::{convert, Quote};
use crate::schedule::{rate_of, share, tax};
use crate::us::{filed, sale_at_home, Figures, Filing};
use crate::{max, min, sub, Kind, Source};

/// Under whose legislation a social security benefit is paid
/// (`CanadaUS.Benefit`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Benefit {
    Us,
    Canadian,
}

/// An item of income as the treaty describes it (`CanadaUS.Item`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    Wages(bool, bool),
    Interest(bool),
    Dividends(bool),
    Gains(u128),
    Pensions(bool, bool),
    Benefits(Benefit),
}

/// Whether two benefits are under the same legislation.
pub fn same_benefit(a: Benefit, b: Benefit) -> bool {
    match a {
        Benefit::Us => match b {
            Benefit::Us => true,
            Benefit::Canadian => false,
        },
        Benefit::Canadian => match b {
            Benefit::Us => false,
            Benefit::Canadian => true,
        },
    }
}

/// Whether two items are the same.
pub fn same_item(a: Item, b: Item) -> bool {
    match a {
        Item::Wages(x, y) => match b {
            Item::Wages(u, v) => x == u && y == v,
            _ => false,
        },
        Item::Interest(x) => match b {
            Item::Interest(u) => x == u,
            _ => false,
        },
        Item::Dividends(x) => match b {
            Item::Dividends(u) => x == u,
            _ => false,
        },
        Item::Gains(x) => match b {
            Item::Gains(u) => x == u,
            _ => false,
        },
        Item::Pensions(x, y) => match b {
            Item::Pensions(u, v) => x == u && y == v,
            _ => false,
        },
        Item::Benefits(x) => match b {
            Item::Benefits(u) => same_benefit(x, u),
            _ => false,
        },
    }
}

/// `Item.kind`.
pub fn kind(i: Item) -> Kind {
    match i {
        Item::Wages(_, _) => Kind::Wages,
        Item::Interest(_) => Kind::Interest,
        Item::Dividends(_) => Kind::Dividends,
        Item::Gains(_) => Kind::Gains,
        Item::Pensions(_, _) => Kind::Pensions,
        Item::Benefits(_) => Kind::Benefits,
    }
}

/// Whether the US may tax an item of a resident of Canada who is not a
/// citizen (`CanadaUS.usMayTax`).
pub fn us_may_tax(gross: u128, i: Item) -> bool {
    match i {
        Item::Wages(in_us, brief) => in_us && !(gross <= 1000000 || brief),
        Item::Interest(_) => false,
        Item::Dividends(us_payer) => us_payer,
        Item::Gains(_) => false,
        Item::Pensions(us_plan, _) => us_plan,
        Item::Benefits(_) => false,
    }
}

/// Whether the US's own rules source an item at home (`CanadaUS.atHome`).
pub fn at_home(home_abroad: bool, gross: u128, i: Item) -> bool {
    match i {
        Item::Wages(in_us, _) => in_us,
        Item::Interest(us_payer) => us_payer,
        Item::Dividends(us_payer) => us_payer,
        Item::Gains(canada_tax) => sale_at_home(true, home_abroad, gross, canada_tax),
        Item::Pensions(us_plan, _) => us_plan,
        Item::Benefits(b) => match b {
            Benefit::Us => true,
            Benefit::Canadian => false,
        },
    }
}

/// Where an item arises (`CanadaUS.source`).
pub fn source(home_abroad: bool, gross: u128, i: Item) -> Source {
    if us_may_tax(gross, i) {
        Source::Us
    } else if at_home(home_abroad, gross, i) {
        Source::Resourced
    } else {
        Source::Canada
    }
}

/// A nonresident alien's filing (`US.nonresidentFiling`).
pub fn nonresident_filing(married: bool) -> Filing {
    if married {
        Filing::Separate
    } else {
        Filing::Other
    }
}

/// The fixed-rate tax on the items the US may tax, from the `i`th on.
fn fixed_from(items: &Vec<(u128, Item)>, i: usize) -> u128 {
    if i < items.len() {
        let (gross, item) = items[i];
        let here = if us_may_tax(gross, item) {
            match item {
                Item::Dividends(_) => min(rate_of(300000, gross), rate_of(150000, gross)),
                Item::Pensions(_, periodic) => {
                    if periodic {
                        min(rate_of(300000, gross), rate_of(150000, gross))
                    } else {
                        rate_of(300000, gross)
                    }
                }
                _ => 0,
            }
        } else {
            0
        };
        here + fixed_from(items, i + 1)
    } else {
        0
    }
}

/// The wages the US may tax, from the `i`th on.
fn wages_from(items: &Vec<(u128, Item)>, i: usize) -> u128 {
    if i < items.len() {
        let (gross, item) = items[i];
        let here = if us_may_tax(gross, item) {
            match item {
                Item::Wages(_, _) => gross,
                _ => 0,
            }
        } else {
            0
        };
        here + wages_from(items, i + 1)
    } else {
        0
    }
}

/// What the US would tax a resident of Canada who is not a citizen on the
/// items, each with its gross (`CanadaUS.nonCitizenTax`).
pub fn non_citizen_tax(rates: &Figures, married: bool, items: &Vec<(u128, Item)>) -> u128 {
    fixed_from(items, 0)
        + tax(
            filed(&rates.ordinary, nonresident_filing(married)),
            wages_from(items, 0),
        )
}

/// How the US includes a social security benefit (`CanadaUS.Included`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Included {
    Exempt,
    SocialSecurity,
    Annuity,
}

/// `CanadaUS.benefit`.
pub fn benefit(resident_in_canada: bool, b: Benefit) -> Included {
    match b {
        Benefit::Us => {
            if resident_in_canada {
                Included::Exempt
            } else {
                Included::SocialSecurity
            }
        }
        Benefit::Canadian => {
            if resident_in_canada {
                Included::Annuity
            } else {
                Included::SocialSecurity
            }
        }
    }
}

/// The US's credit under XXIV(4)(b), (5)(c) (`CanadaUS.usCredit`).
pub fn us_credit(us_tax: u128, at_source: u128, canada: u128, credited: u128) -> u128 {
    let floor = max(at_source, credited);
    min(sub(us_tax, floor), sub(canada, floor))
}

/// What is left of Canada's tax for §904 (`CanadaUS.leftover`).
pub fn leftover(us_tax: u128, at_source: u128, canada: u128, credited: u128) -> u128 {
    sub(
        sub(canada, credited),
        us_credit(us_tax, at_source, canada, credited),
    )
}

/// The §20(11) deduction and creditable foreign tax, in CAD. Both the
/// regular US tax and the non-citizen ceiling arrive in nominal USD.
#[allow(clippy::question_mark)] // Aeneas translates the explicit Option matches.
pub fn canada_credit_at(
    kind: Kind,
    income_cad: u64,
    us_tax_usd: u64,
    at_source_usd: u64,
    usd_to_cad: Quote,
) -> Option<(u128, u128)> {
    let Some(paid_cad) = convert(us_tax_usd, usd_to_cad.numerator, usd_to_cad.denominator) else {
        return None;
    };
    let Some(ceiling_cad) = convert(at_source_usd, usd_to_cad.numerator, usd_to_cad.denominator)
    else {
        return None;
    };
    let income = income_cad as u128;
    Some((
        crate::canada::over_fifteen(kind, income, paid_cad),
        min(
            crate::canada::non_business_income_tax(kind, income, paid_cad, 0),
            ceiling_cad,
        ),
    ))
}

/// The cents in one allocation's numerator and denominator. As in the
/// return, a zero denominator allocates nothing and a part is capped at whole.
#[derive(Clone, Copy)]
pub struct TaxShare {
    pub part: u64,
    pub whole: u64,
}

/// Allocate in the paying country's currency, then translate the allocated
/// cents. A share is at most the original tax, hence fits in the same width.
pub fn tax_share_at(tax: u64, weight: TaxShare, quote: Quote) -> Option<u128> {
    let allocated = share(tax as u128, weight.part as u128, weight.whole as u128);
    convert(allocated as u64, quote.numerator, quote.denominator)
}

/// The treaty credit and the Canadian tax left for §904 on one kind of
/// US-source income, in USD. The two Canadian tax totals are CAD, as are the
/// weights used to apportion Canadian tax and Canada's actual credit.
#[allow(clippy::question_mark)] // Aeneas translates the explicit Option matches.
pub fn us_credit_at(
    us_tax_usd: u64,
    at_source_usd: u64,
    canada_before_cad: u64,
    canada_after_cad: u64,
    income_weight: TaxShare,
    credit_weight: TaxShare,
    cad_to_usd: Quote,
) -> Option<(u128, u128)> {
    let Some(canada_on) = tax_share_at(canada_before_cad, income_weight, cad_to_usd) else {
        return None;
    };
    let allowed_cad = sub(canada_before_cad as u128, canada_after_cad as u128);
    let Some(credited) = tax_share_at(allowed_cad as u64, credit_weight, cad_to_usd) else {
        return None;
    };
    Some((
        us_credit(
            us_tax_usd as u128,
            at_source_usd as u128,
            canada_on,
            credited,
        ),
        leftover(
            us_tax_usd as u128,
            at_source_usd as u128,
            canada_on,
            credited,
        ),
    ))
}
