//! When each country's tax for a year is paid, as the specification's laws
//! say (`Law/US/Paying.lean`, `Law/Canada/Paying.lean`): instalments on
//! account on the law's days, each a share of the base the year before's
//! return makes, and the balance on the due day; and the month whose first
//! day assesses the year before (`Laws.assessing`).
//!
//! Written in the plain style of [`crate::postings`].

/// The US, by index, in the ledger's figures for each country.
pub const US: usize = 0;
/// Canada, by index.
pub const CANADA: usize = 1;

/// The month whose first day assesses the year before (`Laws.assessing`):
/// February, the first month to begin once every loss of the year is
/// decided, `basket::REPLACEMENT_DAYS` days after it ends.
pub const ASSESSED_IN: u32 = 2;

/// A day a year's tax is paid on, relative to the year (`Payday`): a month
/// and a day of it, in the tax year itself or in the next (`next`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payday {
    pub next: bool,
    pub month: u32,
    pub day: u32,
}

/// An instalment on account (`Paying.instalments`): its day and its share of
/// the base, in millionths (`Rate`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Instalment {
    pub day: Payday,
    pub share: u64,
}

/// When a country's tax for a year is paid (`Paying`): its instalments, the
/// balance's due day, and whether tax withheld toward the country counts
/// toward the instalments on the day it is withheld.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Paying {
    pub instalments: [Instalment; 4],
    pub due: Payday,
    pub counts_withheld: bool,
}

/// An instalment of a quarter of the base on `month` and `day`.
fn quarter(next: bool, month: u32, day: u32) -> Instalment {
    Instalment {
        day: Payday { next, month, day },
        share: 250_000,
    }
}

/// **The US** (`Law.US.paying`): a quarter of the base on April 15, June 15
/// and September 15 of the year and January 15 of the next (IRC §6654(c)(2),
/// (d)(1)(A)), tax withheld counting on the day it is withheld (§6654(g)(1)),
/// and the balance on April 15 of the next.
pub fn us() -> Paying {
    Paying {
        instalments: [
            quarter(false, 4, 15),
            quarter(false, 6, 15),
            quarter(false, 9, 15),
            quarter(true, 1, 15),
        ],
        due: Payday {
            next: true,
            month: 4,
            day: 15,
        },
        counts_withheld: true,
    }
}

/// **Canada** (`Law.Canada.paying`): a quarter of the base on March 15, June
/// 15, September 15 and December 15 of the year (ITA s. 156(1)(a)(ii)), tax
/// withheld not counted toward them, and the balance on April 30 of the
/// next (s. 156.1(4)).
pub fn canada() -> Paying {
    Paying {
        instalments: [
            quarter(false, 3, 15),
            quarter(false, 6, 15),
            quarter(false, 9, 15),
            quarter(false, 12, 15),
        ],
        due: Payday {
            next: true,
            month: 4,
            day: 30,
        },
        counts_withheld: false,
    }
}

/// The paying of the country `country` (`US` or `CANADA`).
pub fn of(country: usize) -> Paying {
    if country == US {
        us()
    } else {
        canada()
    }
}

/// A share of `base` (`Rate.of`): its millionths, rounded down.
pub fn share_of(share: u64, base: u64) -> u64 {
    (share as u128 * base as u128 / 1_000_000) as u64
}
