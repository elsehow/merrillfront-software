//! A 2026 US assessment before foreign credits, from supplied election facts.

use crate::engine::{EngineError, figures};
use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};
use taxes::{us, us_elections};

#[derive(Debug, thiserror::Error)]
pub enum ElectionError {
    #[error("the election assessment uses tax-year {0} figures", figures::YEAR)]
    Year,
    #[error("assessment amounts exceed the supported whole-cent bound")]
    Amount,
    #[error("aged filer count exceeds the number of people on the return")]
    Aged,
    #[error(
        "the foreign-earned income election requires at most 365 days and qualifying wages within total wages"
    )]
    ForeignEarnings,
    #[error(transparent)]
    Engine(#[from] EngineError),
}

#[derive(Debug, Deserialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
pub enum Filing {
    Single,
    Joint,
    Separate,
}

impl From<Filing> for us::Filing {
    fn from(filing: Filing) -> Self {
        match filing {
            Filing::Single => Self::Other,
            Filing::Joint => Self::Joint,
            Filing::Separate => Self::Separate,
        }
    }
}

/// One eligible worker's effective §911 election.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ForeignEarnings {
    pub qualifying_wages_cents: u64,
    pub qualifying_days: u16,
}

/// Allowed itemized deductions after applicable limits, with charitable
/// gifts already included and the separate minimum-tax adjustment made.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Itemized {
    pub regular_cents: u64,
    pub minimum_cents: u64,
}

/// US annual amounts in nominal cents. Investment income consists of
/// taxable interest, qualified dividends and standard-rate long-term
/// securities gains, with no allocable deductions. Salary includes the
/// qualifying wages of the one worker making the exclusion election.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElectedYear {
    pub year: i32,
    pub filing: Filing,
    pub aged_filers: u8,
    pub wages_cents: u64,
    #[serde(default)]
    pub interest_cents: u64,
    #[serde(default)]
    pub qualified_dividends_cents: u64,
    #[serde(default)]
    pub long_term_gains_cents: u64,
    #[serde(default)]
    pub qualifying_cash_gifts_cents: u64,
    pub itemized: Option<Itemized>,
    pub foreign_earnings: Option<ForeignEarnings>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AssessedElection {
    pub excluded_cents: u128,
    pub adjusted_gross_income_cents: u128,
    pub taxable_cents: u128,
    pub minimum_tax_excess_cents: u128,
    pub regular_cents: u128,
    pub tentative_minimum_tax_cents: u128,
    pub niit_cents: u128,
    pub tax_before_foreign_credits_cents: u128,
}

/// IRC § 63 and IRC § 911 election assessment, before the IRC § 911(d)(6)
/// allocation for foreign tax credits.
pub fn assess(year: &ElectedYear) -> Result<AssessedElection, ElectionError> {
    if year.year != figures::YEAR {
        return Err(ElectionError::Year);
    }
    let filing = year.filing.into();
    if year.aged_filers
        > if matches!(filing, us::Filing::Joint) {
            2
        } else {
            1
        }
    {
        return Err(ElectionError::Aged);
    }
    let itemized = year.itemized.as_ref();
    let size: u128 = [
        year.wages_cents,
        year.interest_cents,
        year.qualified_dividends_cents,
        year.long_term_gains_cents,
        year.qualifying_cash_gifts_cents,
        itemized.map_or(0, |d| d.regular_cents),
        itemized.map_or(0, |d| d.minimum_cents),
    ]
    .into_iter()
    .map(u128::from)
    .sum();
    if size > 1 << 50 {
        return Err(ElectionError::Amount);
    }
    let excluded = match &year.foreign_earnings {
        None => 0,
        Some(evidence) => {
            if evidence.qualifying_days > 365 || evidence.qualifying_wages_cents > year.wages_cents
            {
                return Err(ElectionError::ForeignEarnings);
            }
            us_elections::excluded_2026(
                evidence.qualifying_wages_cents.into(),
                evidence.qualifying_days.into(),
            )
        }
    };
    let mut totals = us::zero();
    totals.wages = year.wages_cents.into();
    totals.ordinary = year.interest_cents.into();
    totals.qualified = year.qualified_dividends_cents.into();
    totals.capital.long_gain = year.long_term_gains_cents.into();
    totals.investment = totals.ordinary + totals.qualified + totals.capital.long_gain;
    totals.aged = year.aged_filers.into();
    totals.cash = year.qualifying_cash_gifts_cents.into();
    let y = figures::us_figures(year.year, Decimal::ONE)?;
    let deductions = match itemized {
        None => us_elections::Deductions::Standard,
        Some(d) => us_elections::Deductions::Itemized {
            regular: d.regular_cents.into(),
            minimum: d.minimum_cents.into(),
        },
    };
    let (taxable, excess) = us_elections::bases(&y, filing, &totals, deductions, excluded);
    let (regular, tentative) = us_elections::stacked_taxes(
        &y,
        filing,
        us::preferred(&totals),
        taxable,
        excess,
        excluded,
    );
    let niit = us::niit_on(filing, &totals);
    Ok(AssessedElection {
        excluded_cents: excluded,
        adjusted_gross_income_cents: us::agi(filing, &totals) - excluded,
        taxable_cents: taxable,
        minimum_tax_excess_cents: excess,
        regular_cents: regular,
        tentative_minimum_tax_cents: tentative,
        niit_cents: niit,
        tax_before_foreign_credits_cents: regular.max(tentative) + niit,
    })
}
