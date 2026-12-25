//! The engine refuses no legal year. The proofs say that whatever it returns
//! is the law's; that it returns is this test's: random households lived
//! forty years, each year's carryovers into the next, at ordinary amounts
//! and at very large ones.

mod figures;

use figures::{canada2026, us2026};
use taxes::account::{self, Assessment, Owner};
use taxes::returns::sales::Sale;
use taxes::returns::{self, carry_none, Assessed, Carry, GiftClaim, Input, Person};
use taxes::{
    Date, Deferral, Facts, Flow, Gift, Item, Legal, Payment, Program, Realized, Shelters, Status,
    Wrapper,
};

/// Invented draws, the same on every run.
pub struct Draw(u64);

impl Draw {
    pub fn new(seed: u64) -> Draw {
        Draw(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// Below `n`.
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    /// One time in `n`.
    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }

    /// An amount up to `most` cents, of any size, sometimes nothing.
    fn cents(&mut self, most: u64) -> u128 {
        if self.one_in(8) {
            return 0;
        }
        let most = (most >> self.below(12)).max(1);
        self.below(most) as u128
    }

    fn signed(&mut self, most: u64) -> i128 {
        let size = self.cents(most) as i128;
        if self.one_in(3) {
            -size
        } else {
            size
        }
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len() as u64) as usize]
    }

    fn day(&mut self, year: u128) -> Date {
        Date {
            year,
            month: 1 + self.below(12) as u128,
            day: 1 + self.below(28) as u128,
        }
    }

    fn sale(&mut self, most: u64) -> Sale {
        let us = self.signed(most);
        let long = if self.one_in(2) {
            us
        } else {
            self.signed(most)
        };
        let canada = if self.one_in(2) {
            us
        } else {
            self.signed(most)
        };
        let mut sale = Sale::projection(us, canada, long);
        if self.one_in(4) {
            sale.paid_us = Some(self.cents(most / 4));
        }
        if self.one_in(4) {
            sale.loss_rule.highest_rate_ppm = self.below(1_000_001) as u32;
            sale.loss_rule.taxable_abroad = self.one_in(2);
        }
        sale
    }
}

const WRAPPERS: [Wrapper; 9] = [
    Wrapper::Ordinary,
    Wrapper::Rrsp,
    Wrapper::Tfsa,
    Wrapper::Ira,
    Wrapper::Plan529,
    Wrapper::Hsa,
    Wrapper::Elective,
    Wrapper::Governmental,
    Wrapper::Roth,
];

fn item(d: &mut Draw) -> Item {
    match d.below(9) {
        0..=2 => Item::Wages(d.one_in(3), d.one_in(2)),
        3 => Item::Interest(d.one_in(2)),
        4 | 5 => Item::Dividends(d.one_in(2), d.one_in(2), d.one_in(2)),
        6 => Item::Benefits(d.pick(&[Program::SocialSecurity, Program::Cpp, Program::Oas])),
        7 => Item::ParentalEi,
        _ => Item::QualifyingTopUp,
    }
}

fn payment(d: &mut Draw, people: usize, wrappers: &[Wrapper], year: u128, most: u64) -> Payment {
    let account = d.below(wrappers.len() as u64 + 1) as usize;
    let amount = d.cents(most);
    let flow = match d.below(10) {
        0..=3 => {
            let deferral = if d.one_in(2) {
                Some(Deferral {
                    plan: d.below(wrappers.len() as u64) as usize,
                    amount: d.cents(most / 8),
                })
            } else {
                None
            };
            Flow::Income(item(d), deferral)
        }
        4 | 5 => Flow::Earned(item(d)),
        6 | 7 => Flow::Withdrawn(amount + d.cents(most)),
        8 => Flow::Contributed,
        _ => Flow::Given(if d.one_in(2) {
            Gift::Cash
        } else {
            Gift::Securities(d.signed(most / 4))
        }),
    };
    let date = if d.one_in(20) { year - 1 } else { year };
    Payment {
        person: d.below(people as u64) as usize,
        date: d.day(date),
        account,
        amount,
        flow,
    }
}

fn gains(d: &mut Draw, accounts: usize, year: u128, most: u64) -> Vec<Realized> {
    (0..d.below(3))
        .map(|_| {
            let dated = if d.one_in(20) { year - 1 } else { year };
            Realized {
                date: d.day(dated),
                account: d.below(accounts as u64 + 1) as usize,
                gain: d.signed(most),
            }
        })
        .collect()
}

/// What stays of a household from year to year.
struct Household {
    born: Vec<Date>,
    spouses: Vec<Option<usize>>,
    abroad: Vec<bool>,
    wrappers: Vec<Wrapper>,
    us_shelters: Shelters,
    canada_shelters: Shelters,
}

fn household(d: &mut Draw) -> Household {
    let n = 1 + d.below(4) as usize;
    let wrappers: Vec<Wrapper> = (0..1 + d.below(10)).map(|_| d.pick(&WRAPPERS)).collect();
    let mut spouses = vec![None; n];
    if n > 1 && !d.one_in(4) {
        spouses[0] = Some(1);
        spouses[1] = Some(0);
    }
    Household {
        born: (0..n)
            .map(|_| {
                let year = 1930 + d.below(90) as u128;
                d.day(year)
            })
            .collect(),
        spouses,
        abroad: (0..n).map(|_| !d.one_in(5)).collect(),
        wrappers,
        us_shelters: account::US_SHELTERS,
        canada_shelters: account::CANADA_SHELTERS,
    }
}

/// One year of a household, with what each person carries into it.
fn year(d: &mut Draw, h: &Household, year: u128, carried: &[Carry], most: u64) -> Input {
    let n = h.born.len();
    let accounts = h.wrappers.len();
    let people = (0..n)
        .map(|p| {
            let taxes = (!d.one_in(10), !d.one_in(10));
            // A country now and then reads no marriage.
            let us_spouse = if d.one_in(12) { None } else { h.spouses[p] };
            let canada_spouse = if d.one_in(12) { None } else { h.spouses[p] };
            let mut person = Person {
                facts: Facts {
                    member: !d.one_in(12),
                    spouse: h.spouses[p],
                    status: Status {
                        us_citizen: true,
                        resident_in_canada: h.abroad[p],
                        elects_out_of_rollover: false,
                        elects_us_residence: false,
                        common_law: false,
                    },
                },
                born: h.born[p],
                us_view: Legal {
                    taxes: taxes.0,
                    spouse: us_spouse,
                },
                canada_view: Legal {
                    taxes: taxes.1,
                    spouse: canada_spouse,
                },
                us_gains: gains(d, accounts, year, most),
                us_short_gain: if d.one_in(4) { d.cents(most) as u64 } else { 0 },
                us_short_loss: 0,
                us_currency_gain: if d.one_in(6) {
                    d.cents(most / 16) as u64
                } else {
                    0
                },
                us_currency_loss: 0,
                canada_gains: gains(d, accounts, year, most),
                carried: carried[p].clone(),
                withheld: d.cents(most / 8),
                claim: GiftClaim {
                    claimed_by: if d.one_in(3) { h.spouses[p] } else { None },
                    up_to: if d.one_in(3) {
                        Some(d.cents(most))
                    } else {
                        None
                    },
                },
            };
            if person.us_short_gain == 0 && d.one_in(4) {
                person.us_short_loss = d.cents(most) as u64;
            }
            if person.us_currency_gain == 0 && d.one_in(6) {
                person.us_currency_loss = d.cents(most / 16) as u64;
            }
            person
        })
        .collect();
    let paid = (0..d.below(16))
        .map(|_| payment(d, n, &h.wrappers, year, most))
        .collect();
    let told = d.below(n as u64 + 1);
    let sales = (0..told)
        .map(|_| (0..d.below(5)).map(|_| d.sale(most)).collect())
        .collect();
    Input {
        year,
        people,
        wrappers: h.wrappers.clone(),
        joint: !d.one_in(3),
        joint_before: !d.one_in(3),
        us_shelters: h.us_shelters,
        canada_shelters: h.canada_shelters,
        us_figures: us2026(),
        canada_rates: canada2026(),
        paid,
        sales,
    }
}

/// Forty years of a household, each year's assessment given to `see`.
pub fn life(d: &mut Draw, most: u64, assess: &mut dyn FnMut(&Input) -> Option<Assessed>) {
    let h = household(d);
    let mut carried = vec![carry_none(h.wrappers.len()); h.born.len()];
    for c in &mut carried {
        c.rrsp_room = d.cents(most / 4);
        for i in &mut c.investment {
            *i = d.cents(most / 4);
        }
    }
    for y in 2026..2066 {
        let input = year(d, &h, y, &carried, most);
        if let Some(a) = assess(&input) {
            carried = a.carried;
        }
    }
}

/// A year of the ledger's two owners.
pub fn ledger(d: &mut Draw, most: u64) -> account::Year {
    let year = 2026 + d.below(40) as u128;
    let owner = |d: &mut Draw| Owner {
        born: {
            let born = 1930 + d.below(75) as u128;
            d.day(born)
        },
        died: if d.one_in(6) {
            let died = year - 2 + d.below(3) as u128;
            Some(d.day(died))
        } else {
            None
        },
        wages: (d.cents(most), d.cents(most)),
        interest: (d.cents(most), d.cents(most)),
        dividends: (d.cents(most), d.cents(most)),
        parental_ei: d.cents(most / 16),
        top_up: d.cents(most / 16),
        social_security: d.cents(most / 16),
        cpp: d.cents(most / 16),
        oas: d.cents(most / 16),
        governmental: d.cents(most),
        us_short: d.signed(most),
        us_long: d.signed(most),
        canada_gain: d.signed(most),
        short_loss: d.cents(most),
        long_loss: d.cents(most),
        canada_loss: d.cents(most),
        withheld: d.cents(most / 8),
        owing: d.cents(most / 8),
        sales: (0..d.below(5))
            .map(|_| Sale::projection(d.signed(most), d.signed(most), d.signed(most)))
            .collect(),
    };
    account::Year {
        year,
        owners: vec![owner(d), owner(d)],
        terminal: if d.one_in(8) { Some(d.day(year)) } else { None },
        fx: 700_000 + d.below(300_000) as u128,
        per: 1_000_000,
    }
}

pub fn ledger_tax(y: &account::Year) -> Option<Assessment> {
    account::assess(y, us2026(), &canada2026())
}

/// Ten million dollars, and a hundred billion.
pub const ORDINARY: u64 = 1_000_000_000;
pub const EXTREME: u64 = 10_000_000_000_000;

#[test]
fn no_legal_year_is_refused() {
    for most in [ORDINARY, EXTREME] {
        for seed in 1..=60 {
            let mut d = Draw::new(seed);
            let mut lived = 0;
            life(&mut d, most, &mut |x| {
                lived += 1;
                Some(returns::assess(x))
            });
            assert_eq!(lived, 40);
            for _ in 0..20 {
                assert!(ledger_tax(&ledger(&mut d, most)).is_some());
            }
        }
    }
}
