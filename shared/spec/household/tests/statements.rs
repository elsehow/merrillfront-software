//! What must hold of the tax law whatever the household, tried on invented ones.
//! Each has found a mistake.

use household::*;
use taxes::returns::carry_none;
use taxes::{Date, Item, Status, Wrapper};

/// What each person has. A bank, and beside it:
const KINDS: [Wrapper; 6] = [
    Wrapper::Ordinary,
    Wrapper::Ordinary,
    Wrapper::Tfsa,
    Wrapper::Rrsp,
    Wrapper::Ira,
    Wrapper::Elective,
];
const OTHER: Account = 1;
const TFSA: Account = 2;
const RRSP: Account = 3;
const IRA: Account = 4;
const PLAN: Account = 5;
const EACH: usize = KINDS.len();
const FUND: Asset = 4;
/// A share's price, in cents, and what an IRA holds at first.
const SHARE: i128 = 10_000;
const HELD: u128 = 5_000_000;

const INCOME: [Item; 5] = [
    Item::Dividends(true, false, true),
    Item::Dividends(false, true, true),
    Item::Interest(false),
    Item::Wages(false, false),
    Item::Wages(true, false),
];

struct Dice(u64);

impl Dice {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005) + 1;
        (self.0 >> 33) % n
    }
    fn of<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len() as u64) as usize].clone()
    }
    /// Up to 100,000 dollars, in cents.
    fn money(&mut self) -> i128 {
        let most = self.of(&[200_000, 2_000_000, 10_000_000]);
        2 + self.below(most) as i128
    }
}

#[derive(Clone)]
struct Home {
    facts: Facts,
    events: Vec<(Month, Word, Vec<Change>)>,
}

fn change(account: Account, asset: Asset, amount: i128) -> Change {
    Change {
        account,
        asset,
        amount,
    }
}

/// Up to so many people, and up to three things in each of two years: `items` of
/// income, some of the wages into an RRSP, pensions and sales. Some have old credits.
fn invent(dice: &mut Dice, most: u64, items: &[Item]) -> Home {
    let people = 1 + dice.below(most) as usize;
    let first = 2026 + dice.below(2) as u32;
    let status = Status {
        us_citizen: true,
        resident_in_canada: true,
        elects_out_of_rollover: false,
        elects_us_residence: false,
        common_law: false,
    };
    let mut before = vec![carry_none(); people];
    let mut events = Vec::new();
    for (who, carry) in before.iter_mut().enumerate() {
        carry.gifts[dice.below(5) as usize] = dice.of(&[0, 1_000_000]);
        carry.foreign.passive.canada.left[dice.below(10) as usize] = dice.of(&[0, 500_000]);
        let cost = dice.below(120_000_000) as u128;
        let lot = vec![change(who * EACH, FUND, 6_000)];
        events.push((12 * first, Word::Had(cost, cost), lot));
    }
    for year in 0..2 {
        for _ in 0..dice.below(4) {
            let month = 12 * (first + year) + 3 + dice.below(9) as u32;
            let who = dice.below(people as u64) as usize;
            let (bank, n) = (who * EACH, dice.money());
            events.push(match dice.below(4) {
                0 => {
                    let out = change(bank + PLAN, DOLLAR, -n);
                    (month, Word::Move, vec![out, change(bank, DOLLAR, n)])
                }
                1 => {
                    let out = change(bank, FUND, -1_000);
                    let paid = change(bank, DOLLAR, 1_000 * SHARE);
                    (month, Word::Sell(who), vec![out, paid])
                }
                _ => {
                    let item = dice.of(items);
                    let mut paid = vec![change(bank, DOLLAR, n)];
                    if matches!(item, Item::Wages(..)) && dice.below(2) == 0 {
                        paid.push(change(bank + RRSP, DOLLAR, 1 + n / 5));
                    }
                    (month, Word::Received(item, who), paid)
                }
            });
        }
    }
    Home {
        facts: Facts {
            born: (0..people)
                .map(|_| Date {
                    year: dice.of(&[1950, 1980]),
                    month: 1,
                    day: 1,
                })
                .collect(),
            status: vec![status; people],
            spouse: if people == 2 {
                vec![Some(1), Some(0)]
            } else {
                vec![None]
            },
            joint: people == 2 && dice.below(2) == 0,
            wrapper: KINDS.repeat(people),
            first,
            before,
            investment: vec![0; people * EACH],
            last_year: [0, 0],
        },
        events,
    }
}

/// Each year's tax in each country, in US cents.
fn tax(home: &Home) -> Vec<[i128; 2]> {
    let f = &home.facts;
    let dollar = SCALE;
    let prices = vec![
        dollar,
        dollar,
        100 * dollar,
        100 * dollar,
        SHARE as u128 * dollar,
    ];
    let market = Market {
        buy: prices.clone(),
        sell: prices,
    };
    let people = f.born.len();
    let owner = (0..people * EACH).map(|a| a / EACH).collect();
    let mut h = empty(12 * f.first - 1, market.clone(), owner, people);
    for (account, owns) in h.owns.iter_mut().enumerate() {
        owns[DOLLAR] = match account % EACH {
            RRSP => 0,
            IRA => HELD,
            _ => 100 * HELD,
        };
    }
    for month in 12 * f.first..12 * (f.first + 2) + 2 {
        let mut events = Vec::new();
        for (_, word, changes) in home.events.iter().filter(|e| e.0 == month) {
            events.push((*word, changes.clone()));
        }
        if month % 12 == 0 {
            events.push((Word::Other(0), Vec::new()));
        }
        let market = market.clone();
        h = arrive(h, f, Arrival { market, events });
    }
    let years = h.years.iter().filter_map(|y| y.closed.as_ref());
    years.map(|closed| closed.tax).collect()
}

/// The same household, and this much moved from one of someone's accounts to another.
fn moving(home: &Home, month: Month, from: Account, to: Account, n: i128) -> Home {
    let mut home = home.clone();
    let changes = vec![change(from, DOLLAR, -n), change(to, DOLLAR, n)];
    let month = 12 * home.facts.first + month;
    home.events.push((month, Word::Move, changes));
    home
}

fn whatever_the_household(most: u64, items: &[Item], holds: impl Fn(&mut Dice, Home)) {
    for seed in 0..1_000 {
        println!("household {seed}");
        let mut dice = Dice(seed << 20 | 1);
        let home = invent(&mut dice, most, items);
        holds(&mut dice, home);
    }
}

/// To two cents for each thing that comes in parts.
#[test]
fn what_comes_in_two_parts_is_taxed_as_one() {
    whatever_the_household(2, &INCOME, |_, home| {
        let mut parts = home.clone();
        parts.events.clear();
        for (month, word, mut whole) in home.events.clone() {
            let mut half = whole.clone();
            if !matches!(word, Word::Had(..)) {
                for (whole, half) in whole.iter_mut().zip(&mut half) {
                    half.amount /= 2;
                    whole.amount -= half.amount;
                }
                parts.events.push((month, word, half));
            }
            parts.events.push((month, word, whole));
        }
        let cents = 2 * home.events.len() as u128;
        for (one, two) in tax(&home).iter().zip(tax(&parts)) {
            assert!(one[0].abs_diff(two[0]) <= cents && one[1].abs_diff(two[1]) <= cents);
        }
    });
}

#[test]
fn moving_one_s_own_money_changes_no_tax() {
    whatever_the_household(2, &INCOME, |dice, home| {
        let (month, to) = (dice.below(24) as u32, dice.of(&[OTHER, TFSA]));
        assert_eq!(tax(&home), tax(&moving(&home, month, 0, to, dice.money())));
    });
}

/// The US gives no deduction for what is paid into an RRSP, so none of it is
/// income when it comes back.
#[test]
fn the_us_does_not_tax_the_same_money_twice() {
    whatever_the_household(1, &INCOME, |dice, mut home| {
        for s in &mut home.facts.status {
            s.resident_in_canada = false;
        }
        let (month, n) = (dice.below(12) as u32, dice.money());
        let there = moving(&home, month, 0, RRSP, n);
        let later = month + 1 + dice.below(12) as u32;
        assert_eq!(tax(&there), tax(&moving(&there, later, RRSP, 0, n)));
    });
}

#[test]
fn an_investment_coming_back_is_not_income() {
    whatever_the_household(2, &INCOME, |dice, mut home| {
        home.facts.investment[IRA] = HELD;
        let n = 1 + dice.below(HELD as u64) as i128;
        assert_eq!(tax(&home), tax(&moving(&home, 13, IRA, 0, n)));
    });
}

/// Nor when it comes back to their widow or widower.
#[test]
fn an_investment_coming_back_after_a_death_is_not_income() {
    whatever_the_household(2, &INCOME, |dice, mut home| {
        if home.facts.born.len() == 1 {
            return;
        }
        let (first, n) = (12 * home.facts.first, 1 + dice.below(HELD as u64) as i128);
        home.events
            .retain(|e| !matches!(e.1, Word::Received(_, 0) | Word::Sell(0)));
        let death = dice.below(12) as u32;
        home.events.push((first + death, Word::Died(0), Vec::new()));
        home.facts.investment[IRA] = HELD;
        let month = death + 1 + dice.below(12) as u32;
        assert_eq!(tax(&home), tax(&moving(&home, month, IRA, 0, n)));
    });
}

/// To two cents. American dividends are left out: Canada deducts some US tax on
/// them that the US then gives back (s. 20(11), Art. XXIV(5)(a)).
#[test]
fn canada_credits_no_more_than_the_us_took() {
    whatever_the_household(1, &INCOME[1..], |_, mut home| {
        for carry in &mut home.facts.before {
            *carry = carry_none();
        }
        let alone = |country: Country| {
            let mut home = home.clone();
            for s in &mut home.facts.status {
                s.us_citizen = country == Country::Us;
                s.resident_in_canada = country == Country::Canada;
            }
            let first = tax(&home)[0];
            first[0] + first[1]
        };
        let first = tax(&home)[0];
        let both = first[0] + first[1];
        let (us, canada) = (alone(Country::Us), alone(Country::Canada));
        assert!(canada - 2 <= both && both <= us + canada + 2);
    });
}
