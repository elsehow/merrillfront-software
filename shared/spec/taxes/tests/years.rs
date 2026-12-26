//! The engine refuses no legal year. The proofs say that whatever it returns
//! is the law's; that it returns is this test's: random households lived
//! forty years, each year's carryovers into the next, at ordinary amounts
//! and at very large ones. And two things that must hold of the law whatever
//! the year, each of which has found a mistake.

use taxes::returns::{self, carry_none, Assessed, Carry, Input, Person};
use taxes::{enacted, us, Date, Flow, Item, Payment, Program, Realized, Wrapper};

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
}

const WRAPPERS: [Wrapper; 5] = [
    Wrapper::Ordinary,
    Wrapper::Rrsp,
    Wrapper::Elective,
    Wrapper::Governmental,
    Wrapper::Roth,
];

fn item(d: &mut Draw) -> Item {
    match d.below(10) {
        0..=2 => Item::Wages,
        3 => Item::Interest(d.one_in(2)),
        4 | 5 => Item::Dividends(d.one_in(2), d.one_in(2)),
        6 => Item::Benefits(d.pick(&[Program::SocialSecurity, Program::Cpp, Program::Oas])),
        7 => Item::ParentalEi,
        8 => Item::UsPension,
        _ => Item::QualifyingTopUp,
    }
}

fn payment(d: &mut Draw, people: usize, wrappers: &[Wrapper], year: u128, most: u64) -> Payment {
    let account = d.below(wrappers.len() as u64 + 1) as usize;
    let amount = d.cents(most);
    let flow = match d.below(9) {
        0..=3 => Flow::Income(item(d)),
        4 | 5 => Flow::Earned(item(d)),
        6 | 7 => Flow::Withdrawn(amount + d.cents(most)),
        _ => Flow::Contributed,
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
    wrappers: Vec<Wrapper>,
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
        wrappers,
    }
}

/// One year of a household, with what each person carries into it.
fn year(
    d: &mut Draw,
    h: &Household,
    year: u128,
    carried: &[Carry],
    investment: &[u128],
    most: u64,
) -> Input {
    let n = h.born.len();
    let accounts = h.wrappers.len();
    let people = (0..n)
        .map(|p| {
            Person {
                alive: !d.one_in(12),
                // Now and then only one of two names the other.
                spouse: if d.one_in(12) { None } else { h.spouses[p] },
                born: h.born[p],
                us_gains: gains(d, accounts, year, most),
                us_short: gains(d, accounts, year, most),
                canada_gains: gains(d, accounts, year, most),
                carried: carried[p].clone(),
                withheld: d.cents(most / 8),
            }
        })
        .collect();
    let paid = (0..d.below(16))
        .map(|_| payment(d, n, &h.wrappers, year, most))
        .collect();
    Input {
        year,
        people,
        wrappers: h.wrappers.clone(),
        us_figures: enacted::us(2026),
        canada_rates: enacted::canada(2026),
        paid,
        investment: investment.to_vec(),
    }
}

/// Forty years of a household, each year's assessment given to `see`.
pub fn life(d: &mut Draw, most: u64, assess: &mut dyn FnMut(&Input) -> Option<Assessed>) {
    let h = household(d);
    let mut carried = vec![carry_none(); h.born.len()];
    for c in &mut carried {
        c.canada.rrsp_room = d.cents(most / 4);
    }
    let accounts = h.wrappers.iter();
    let mut investment: Vec<_> = accounts.map(|_| d.cents(most / 4)).collect();
    for y in 2026..2066 {
        let input = year(d, &h, y, &carried, &investment, most);
        if let Some(a) = assess(&input) {
            carried = a.year.carried;
            investment = a.year.investment;
        }
    }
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
        }
    }
}

/// A year of someone on their own, who carries nothing into it.
fn alone(d: &mut Draw) -> Input {
    let h = Household {
        born: vec![d.day(1980)],
        spouses: vec![None],
        wrappers: WRAPPERS.to_vec(),
    };
    year(d, &h, 2026, &[carry_none()], &[0; 5], ORDINARY)
}

/// The US gives no deduction for what is paid into an RRSP, so none of it is
/// income when it comes back.
#[test]
fn the_us_does_not_tax_the_same_money_twice() {
    for seed in 1..=1_000 {
        let mut d = Draw::new(seed);
        let mut x = alone(&mut d);
        let agi = returns::assess(&x).year.us[0].agi;
        let amount = 1 + d.cents(ORDINARY);
        x.wrappers.extend([Wrapper::Ordinary, Wrapper::Rrsp]);
        x.investment.extend([0, 0]);
        for flow in [Flow::Contributed, Flow::Withdrawn(amount)] {
            x.paid.push(Payment {
                person: 0,
                date: d.day(2026),
                account: x.wrappers.len() - 1,
                amount,
                flow,
            });
        }
        assert_eq!(returns::assess(&x).year.us[0].agi, agi);
    }
}

/// To two cents. American dividends are left out: Canada deducts some US tax on
/// them that the US then gives back (s. 20(11), Art. XXIV(5)(a)).
#[test]
fn canada_credits_no_more_than_the_us_took() {
    for seed in 1..=1_000 {
        let mut x = alone(&mut Draw::new(seed));
        x.paid.retain(|p| {
            let american = |i| matches!(i, Item::Dividends(true, _));
            !matches!(p.flow, Flow::Income(i) | Flow::Earned(i) if american(i))
        });
        let year = returns::assess(&x).year;
        let (us, canada) = (us::year::due(&year.us[0]), &year.canada[0]);
        let credited = canada.before - (canada.federal + canada.provincial + canada.recovery);
        assert!(credited <= us + 2, "{seed}: {credited} {us}");
    }
}
