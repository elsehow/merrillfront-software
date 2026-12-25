//! When each country's tax for a year is paid (`Law/US/Paying.lean`,
//! `Law/Canada/Paying.lean`): instalments, each a share of what they are
//! figured on, and the balance. All fall in the month of the law's day.

/// The US, by index.
pub const US: usize = 0;
/// Canada, by index.
pub const CANADA: usize = 1;

/// The month a year's tax is paid in, in the tax year itself or in the next
/// (`Payday`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Payday {
    pub next: bool,
    pub month: u32,
}

/// An instalment (`Paying.instalments`), and its share in millionths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Instalment {
    pub day: Payday,
    pub share: u64,
}

/// When a country's tax for a year is paid (`Paying`), and whether tax held
/// back counts toward the instalments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Paying {
    pub instalments: [Instalment; 4],
    pub due: Payday,
    pub counts_withheld: bool,
}

fn quarter(next: bool, month: u32) -> Instalment {
    Instalment {
        day: Payday { next, month },
        share: 250_000,
    }
}

/// A country's (`US` or `CANADA`): `Law.US.paying`, IRC §§ 6654(c)(2),
/// (d)(1)(A), (g)(1); `Law.Canada.paying`, ITA ss. 156(1)(a)(ii), 156.1(4).
pub fn of(country: usize) -> Paying {
    let due = Payday {
        next: true,
        month: 4,
    };
    if country == US {
        Paying {
            instalments: [
                quarter(false, 4),
                quarter(false, 6),
                quarter(false, 9),
                quarter(true, 1),
            ],
            due,
            counts_withheld: true,
        }
    } else {
        Paying {
            instalments: [
                quarter(false, 3),
                quarter(false, 6),
                quarter(false, 9),
                quarter(false, 12),
            ],
            due,
            counts_withheld: false,
        }
    }
}
