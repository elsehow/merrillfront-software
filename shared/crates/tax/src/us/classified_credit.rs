//! Regular US foreign tax credit on already classified, eligible current-year groups.

use super::annual_elections::Filing;
use crate::engine::{EngineError, figures};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use taxes::us::{self, Baskets, PerCategory};
use taxes::{PerSource, us_elections};

const BOUND: u128 = 1 << 50;

#[derive(Debug, thiserror::Error)]
pub enum CreditLimitError {
    #[error(
        "the classified credit assessment uses tax-year {0} figures",
        figures::YEAR
    )]
    Year,
    #[error("assessment amounts exceed the supported whole-cent bound")]
    Amount,
    #[error("classified income exceeds the corresponding worldwide taxable amount")]
    Income,
    #[error(transparent)]
    Engine(#[from] EngineError),
}

#[derive(Debug, Deserialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
pub enum Category {
    Passive,
    General,
}

#[derive(Debug, Deserialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
pub enum Source {
    Us,
    Canada,
    TreatyResourced,
}

/// One statutory limitation group after sourcing, allocation of expenses
/// and losses, and treaty and credit eligibility adjustments.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CreditGroup {
    pub category: Category,
    pub source: Source,
    pub ordinary_cents: u64,
    pub preferred_cents: u64,
    pub paid_cents: u64,
}

/// The relevant worldwide taxable amounts and classified groups in nominal USD
/// cents. Preferred income is the amount eligible for ordinary §1(h) rates
/// (0, 15 and 20 percent). No §911 exclusion or other regular-rate adjustment
/// applies. The calculation covers the regular current-year limit.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClassifiedYear {
    pub year: i32,
    pub filing: Filing,
    pub worldwide_ordinary_cents: u64,
    pub worldwide_preferred_cents: u64,
    /// The caller attests to an eligible, effective election out if true.
    #[serde(default)]
    pub elect_out: bool,
    pub groups: Vec<CreditGroup>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RegularCreditLimit {
    pub regular_tax_cents: u128,
    pub adjusted_worldwide_cents: u128,
    pub current_year_credit_cents: u128,
}

#[derive(Clone, Copy, Default)]
struct Basis {
    ordinary: u128,
    preferred: u128,
    paid: u128,
}

fn empty_sources() -> PerSource<Basis> {
    PerSource {
        us: Basis::default(),
        canada: Basis::default(),
        resourced: Basis::default(),
    }
}

fn read_baskets(bases: &PerCategory<PerSource<Basis>>, read: impl Fn(Basis) -> u128) -> Baskets {
    let each = |source: &PerSource<Basis>| PerSource {
        us: read(source.us),
        canada: read(source.canada),
        resourced: read(source.resourced),
    };
    PerCategory {
        passive: each(&bases.passive),
        general: each(&bases.general),
    }
}

/// IRC § 904(a), (b) and (d), and Treas. Reg. §§ 1.904(b)-1 and 1.904-4(c).
/// Returns the regular current-year credit. AMT, carryovers, determination
/// of eligible groups and treaty allocations require separate evidence.
pub fn assess(year: &ClassifiedYear) -> Result<RegularCreditLimit, CreditLimitError> {
    if year.year != figures::YEAR {
        return Err(CreditLimitError::Year);
    }
    let below = u128::from(year.worldwide_ordinary_cents);
    let gain = u128::from(year.worldwide_preferred_cents);
    let taxable = below + gain;
    if taxable > BOUND {
        return Err(CreditLimitError::Amount);
    }
    let y = figures::us_figures(year.year, Decimal::ONE)?;
    let filing = year.filing.into();
    let ordinary = us::filed(&y.ordinary, filing);
    let capital = us::filed(&y.capital_gains, filing);
    let top = ordinary.top;
    let mut bases = PerCategory {
        passive: empty_sources(),
        general: empty_sources(),
    };
    let mut available_ordinary = below;
    let mut available_preferred = gain;
    let mut available_paid = BOUND;
    for row in &year.groups {
        let basis = Basis {
            ordinary: row.ordinary_cents.into(),
            preferred: row.preferred_cents.into(),
            paid: row.paid_cents.into(),
        };
        available_ordinary = available_ordinary
            .checked_sub(basis.ordinary)
            .ok_or(CreditLimitError::Income)?;
        available_preferred = available_preferred
            .checked_sub(basis.preferred)
            .ok_or(CreditLimitError::Income)?;
        available_paid = available_paid
            .checked_sub(basis.paid)
            .ok_or(CreditLimitError::Amount)?;
        let source = if matches!(row.category, Category::Passive)
            && !us_elections::high_tax_group(top, basis.ordinary, basis.preferred, basis.paid)
        {
            &mut bases.passive
        } else {
            &mut bases.general
        };
        let bucket = match row.source {
            Source::Us => &mut source.us,
            Source::Canada => &mut source.canada,
            Source::TreatyResourced => &mut source.resourced,
        };
        bucket.ordinary += basis.ordinary;
        bucket.preferred += basis.preferred;
        bucket.paid += basis.paid;
    }
    let differential =
        us_elections::apply_differential(ordinary, capital, below, gain, year.elect_out);
    let count = |part| {
        if differential {
            us_elections::counted_gain(top, capital, below, gain, part)
        } else {
            part
        }
    };
    let regular_tax = us::gains_tax(ordinary, capital, taxable, gain);
    let whole = below + count(gain);
    let foreign = read_baskets(&bases, |basis| basis.ordinary + count(basis.preferred));
    let paid = read_baskets(&bases, |basis| basis.paid);
    Ok(RegularCreditLimit {
        regular_tax_cents: regular_tax,
        adjusted_worldwide_cents: whole,
        current_year_credit_cents: us::credit_on(regular_tax, whole, &foreign, &paid),
    })
}
