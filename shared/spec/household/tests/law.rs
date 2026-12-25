//! `Merrillfront/Program/TaxExample.lean`'s year, and `Facts.due` as the page has
//! it, figured again each month from the whole history.

use household::figures::figures;
use household::law::{bills, close};
use household::*;
use taxes::returns::carry_none;
use taxes::{Date, Item, Program, Status, Wrapper};

const WORLD: Asset = 4;
const ANN: Person = 0;
const BOB: Person = 1;
const BANK: Account = 0;
const IRA: Account = 1;
const HIS: Account = 2;
const PLAN: Account = 3;
const ACCOUNTS: usize = 4;

/// What a Canadian dollar is worth; what a share is, in US cents; and what living
/// costs in each country, in its cents.
fn market(loonie: (u128, u128), share: u128, living: [u128; 2]) -> Market {
    let loonie = loonie.0 * SCALE / loonie.1;
    let prices = vec![
        SCALE,
        loonie,
        living[0] * SCALE,
        living[1] * loonie,
        share * SCALE,
    ];
    Market {
        buy: prices.clone(),
        sell: prices,
    }
}

fn facts(first: u32) -> Facts {
    let status = Status {
        us_citizen: true,
        resident_in_canada: true,
        elects_out_of_rollover: false,
        elects_us_residence: false,
        common_law: false,
    };
    let born = |year| Date {
        year,
        month: 1,
        day: 1,
    };
    Facts {
        born: vec![born(1970), born(1970)],
        status: vec![status; 2],
        spouse: vec![Some(BOB), Some(ANN)],
        joint: true,
        wrapper: vec![
            Wrapper::Ordinary,
            Wrapper::Ira,
            Wrapper::Ordinary,
            Wrapper::Rrsp,
        ],
        first,
        before: vec![carry_none(); 2],
        investment: vec![0; ACCOUNTS],
        last_year: [0, 0],
    }
}

fn to(account: Account, asset: Asset, amount: i128) -> Change {
    Change {
        account,
        asset,
        amount,
    }
}

type Events = Vec<(Word, Vec<Change>)>;

#[test]
fn the_page_s_couple_owe_what_it_prints() {
    let f = facts(2026);
    let mut h = empty(
        2020 * 12 - 1,
        market((3, 4), 8000, [100, 100]),
        vec![ANN, ANN, BOB, BOB],
        2,
    );
    for month in 2020 * 12..=2027 * 12 + 3 {
        let (loonie, events): (_, Events) = match month {
            24240 => (
                (5, 7),
                vec![(
                    Word::Buy,
                    vec![to(BANK, DOLLAR, -5_000_000), to(BANK, WORLD, 1000)],
                )],
            ),
            24314 => (
                (3, 4),
                vec![
                    (
                        Word::Received(Item::Wages(false, false), ANN),
                        vec![to(BANK, LOONIE, 16_000_000)],
                    ),
                    (
                        Word::Withheld(Country::Canada, 2026, ANN),
                        vec![to(BANK, LOONIE, -4_000_000)],
                    ),
                ],
            ),
            24317 => (
                (40, 53),
                vec![
                    (
                        Word::Received(Item::Dividends(true, false, true), BOB),
                        vec![to(BANK, DOLLAR, 300_000)],
                    ),
                    (
                        Word::Sell(0),
                        vec![to(BANK, WORLD, -1000), to(BANK, DOLLAR, 8_000_000)],
                    ),
                ],
            ),
            24320 => (
                (3, 4),
                vec![(
                    Word::Move,
                    vec![to(IRA, DOLLAR, -2_000_000), to(BANK, DOLLAR, 2_000_000)],
                )],
            ),
            _ => ((3, 4), vec![]),
        };
        let market = market(loonie, 8000, [100, 100]);
        // The page's history owes money at first.
        for (_, changes) in &events {
            for c in changes.iter().filter(|c| c.amount < 0) {
                h.owns[c.account][c.asset] = h.owns[c.account][c.asset].max(10_000_000);
            }
        }
        h = arrive(h, &f, Arrival { market, events });
    }
    let tax = h.years[0].closed.as_ref().unwrap().tax;
    assert_eq!(tax, [452_818, 4_731_625]);
}

/// What each country taxes a year's pay of so many Canadian dollars, of which so
/// many go straight into an RRSP.
fn tax_on(us: bool, pay: i128, rrsp: i128) -> [i128; 2] {
    let mut f = facts(2026);
    f.wrapper[HIS] = Wrapper::Rrsp;
    f.before[ANN].rrsp_room = 2_000_000;
    let start = 2026 * 12 - 1;
    let same = || market((3, 4), 8000, [100, 100]);
    let mut h = empty(start, same(), vec![ANN; 4], 2);
    for month in start + 1..=start + 14 {
        let word = Word::Received(Item::Wages(us, false), ANN);
        let parts = vec![
            to(BANK, LOONIE, (pay - rrsp) * 100),
            to(HIS, LOONIE, rrsp * 100),
        ];
        // A fund in the plan pays a dividend: nobody contributes that.
        let fund = Word::Received(Item::Dividends(false, true, true), ANN);
        let events = match month - start {
            1 => vec![(word, parts), (fund, vec![to(HIS, LOONIE, 100_000)])],
            _ => vec![],
        };
        let market = same();
        h = arrive(h, &f, Arrival { market, events });
    }
    h.years[0].closed.as_ref().unwrap().tax
}

#[test]
fn pay_that_goes_into_an_rrsp_is_income_and_canada_deducts_it() {
    assert_eq!(
        tax_on(false, 100_000, 10_000)[1],
        tax_on(false, 90_000, 0)[1]
    );
    assert_eq!(
        tax_on(true, 100_000, 10_000)[0],
        tax_on(true, 100_000, 0)[0]
    );
    assert!(tax_on(false, 90_000, 0)[1] < tax_on(false, 100_000, 0)[1]);
    assert!(tax_on(true, 90_000, 0)[0] < tax_on(true, 100_000, 0)[0]);
}

fn into_an_ira(word: Word, from: Vec<Change>) {
    let same = || market((3, 4), 8000, [100, 100]);
    let mut h = empty(2026 * 12 - 1, same(), vec![ANN; 4], 2);
    h.owns[BANK][DOLLAR] = 100;
    let events = vec![(word, [from, vec![to(IRA, DOLLAR, 100)]].concat())];
    let market = same();
    arrive(h, &facts(2026), Arrival { market, events });
}

#[test]
#[should_panic(expected = "Wrapper::Ira")]
fn money_moved_into_an_ira_is_refused() {
    into_an_ira(Word::Move, vec![to(BANK, DOLLAR, -100)]);
}

#[test]
#[should_panic(expected = "ordinary(w)")]
fn pay_that_goes_into_an_ira_is_refused() {
    let word = Word::Received(Item::Wages(false, false), ANN);
    into_an_ira(word, vec![to(BANK, DOLLAR, 100)]);
}

/// Living costs twice as much in the US from 2028, and in Canada half as much
/// again from 2028 and three times as much from 2031.
#[test]
fn after_2027_what_is_indexed_grows_with_prices() {
    let f = facts(2026);
    let at = |month: u32| {
        let canada = match month / 12 {
            ..=2027 => 100,
            2028..=2030 => 150,
            _ => 300,
        };
        let us = if month / 12 < 2028 { 100 } else { 200 };
        market((4, 5), 8000, [us, canada])
    };
    let start = 12 * 2026 - 1;
    let mut h = empty(start, at(start), vec![ANN; 4], 2);
    for month in start + 1..12 * 2032 {
        let word = Word::Other(0);
        let events = vec![(word, vec![])];
        let market = at(month);
        h = arrive(h, &f, Arrival { market, events });
    }
    let read = |year| {
        let (us, canada) = figures(&h, &f, year);
        let (federal, bc) = (canada.federal, canada.province);
        // A Canadian dollar is worth 80 US cents.
        let canada = [federal.basic, federal.pension, bc.basic, bc.pension];
        (
            [us.basic_deduction.joint / 100, us.senior / 100],
            canada.map(|n| n / 80),
        )
    };
    assert_eq!(read(2026).0, [32_200, 6_000]);
    assert_eq!(read(2027).0, [33_200, 6_000]);
    assert_eq!(read(2028).0, [66_400, 6_000]);
    assert_eq!(read(2029).0, [66_400, 0]);
    assert_eq!(read(2027).1, [16_879, 2_000, 13_216, 1_000]);
    assert_eq!(read(2030).1, [25_318, 2_000, 13_216, 1_000]);
    assert_eq!(read(2031).1, [50_637, 2_000, 26_432, 1_000]);
}

/// What every year comes to, each assessed again from what was paid and sold in
/// it, though it has closed, or has not begun.
fn figured(h: &Household, f: &Facts) -> Vec<Closed> {
    let mut done: Vec<Year> = Vec::new();
    for year in &h.years {
        let mut then = h.clone();
        then.years = done.clone();
        then.years.extend([year.clone(), year.clone()]);
        let now = || Some(h.market.sell.clone());
        then.years[done.len()].prices = year.prices.clone().or_else(now);
        let closed = Some(close(&then, f));
        done.push(Year {
            closed,
            ..year.clone()
        });
    }
    done.into_iter().map(|y| y.closed.unwrap()).collect()
}

/// The bills as the page has them: of a household, and of the same one if
/// nothing had happened this month (`Facts.due`'s two `h`s).
fn slow(h: &Household, before: &(Household, Vec<Closed>), f: &Facts) -> Vec<Bill> {
    let now = (h.clone(), figured(h, f));
    let mut bills = Vec::new();
    for y in 0..h.years.len() {
        let year = f.first + y as u32;
        let day = |month: u32| 12 * year + month - 1;
        let over = day(16) <= h.month;
        let paid = h.years[y].paid;
        let (h, closed) = if over { &now } else { before };
        let loonie = h.years[y].prices.as_ref().unwrap_or(&h.market.sell)[LOONIE];
        for (c, country, unit, worth, days) in [
            (0, Country::Us, DOLLAR, SCALE, [4, 6, 9, 13]),
            (1, Country::Canada, LOONIE, loonie, [3, 6, 9, 12]),
        ] {
            let sum = |v: &Vec<u128>| v.iter().sum::<u128>() as i128;
            let premiums = if c == 0 { 0 } else { sum(&h.years[y].premiums) };
            let held = sum(&h.years[y].held[c]) + premiums;
            let whole = closed[y].tax[c] - held;
            let base = if y == 0 {
                f.last_year
            } else {
                closed[y - 1].base
            }[c];
            let so_far = days.iter().filter(|d| day(**d) <= h.month).count() as i128;
            let share = so_far * (base / 4) as i128 - if c == 0 { held } else { 0 };
            let owed = |n: i128| (n * SCALE as i128).div_euclid(worth as i128);
            let amount = if over {
                owed(whole)
            } else if days.iter().any(|d| day(*d) == h.month) {
                paid[c].max(owed(share.min(whole.max(0))))
            } else {
                paid[c]
            };
            bills.push(Bill {
                word: Word::Tax(country, year),
                asset: unit,
                amount,
            });
        }
    }
    bills
}

/// Numbers to invent with.
struct Dice(u64);
impl Dice {
    fn below(&mut self, n: u64) -> i128 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n) as i128
    }
}

/// A month of an invented couple: who is paid what, and what each holds back.
fn paid(dice: &mut Dice, h: &Household, f: &Facts, month: u32) -> Events {
    let year = month / 12;
    let mut events: Events = Vec::new();
    for (who, bank) in [(ANN, BANK), (BOB, HIS)] {
        if h.died[who].is_some() || year < f.first {
            continue;
        }
        let pay = 100_000 + dice.below(1_500_000);
        let into = if dice.below(3) == 0 { PLAN } else { bank };
        let mut parts = vec![to(bank, LOONIE, pay)];
        if who == BOB && into == PLAN {
            parts.push(to(PLAN, DOLLAR, pay / 10));
        }
        let us_wages = Item::Wages(dice.below(4) == 0, false);
        events.push((Word::Received(us_wages, who), parts));
        let kept = |n: i128| vec![to(bank, LOONIE, -pay * n / 100)];
        events.push((
            Word::Withheld(Country::Canada, year, who),
            kept(dice.below(40)),
        ));
        events.push((Word::Withheld(Country::Us, year, who), kept(dice.below(4))));
        events.push((Word::Premiums(year, who), kept(dice.below(7))));
        let item = match dice.below(4) {
            0 => Item::Interest(false),
            1 => Item::Dividends(false, true, true),
            2 => Item::Benefits(Program::SocialSecurity),
            _ => Item::Dividends(true, false, true),
        };
        let amount = dice.below(2_000_000);
        events.push((
            Word::Received(item, who),
            vec![to(bank, DOLLAR, amount + 1)],
        ));
        if dice.below(5) == 0 {
            events.push((Word::Gave, vec![to(bank, DOLLAR, -dice.below(50_000) - 1)]));
        }
    }
    if dice.below(20) == 0 && f.first <= year {
        let n = dice.below(1_000_000) + 1;
        let word = Word::Tax(Country::Us, year);
        events.push((word, vec![to(BANK, DOLLAR, -n)]));
    }
    if dice.below(6) == 0 {
        let n = (h.owns[IRA][DOLLAR] / 20) as i128;
        let owner = if h.owner[IRA] == ANN { BANK } else { HIS };
        events.push((Word::Move, vec![to(IRA, DOLLAR, -n), to(owner, DOLLAR, n)]));
    }
    if dice.below(150) == 0 && h.died == [None, None] && f.first <= year {
        events.push((Word::Died(dice.below(2) as usize), vec![]));
    }
    events
}

/// It sells part of a lot, or buys.
fn traded(dice: &mut Dice, h: &Household) -> Vec<Trade> {
    let account = [BANK, HIS][dice.below(2) as usize];
    let price = h.market.sell[WORLD] / SCALE;
    let lot = h.lots.iter().find(|l| l.account == account);
    let (word, give, given, take, taken) = match lot {
        Some(l) if dice.below(3) > 0 => {
            let n = l.left.div_ceil(2);
            (Word::Sell(l.purchase), WORLD, n, DOLLAR, n * price)
        }
        _ => {
            let n = dice.below(400) as u128 + 1;
            (Word::Buy, DOLLAR, n * price, WORLD, n)
        }
    };
    vec![Trade {
        word,
        payer: account,
        give,
        given,
        into: account,
        take,
        taken,
    }]
}

#[test]
fn every_month_s_bills_are_the_page_s() {
    let (mut refunds, mut instalments, mut deaths) = (0, 0, 0);
    for seed in 0..12 {
        let mut dice = Dice(seed);
        let mut f = facts(2026 + (seed % 2) as u32);
        f.joint = seed % 3 > 0;
        f.last_year = [dice.below(3_000_000) as u128, dice.below(9_000_000) as u128];
        let start = 12 * f.first - 1;
        let mut h = empty(
            start,
            market((3, 4), 8000, [100, 100]),
            vec![ANN, ANN, BOB, BOB],
            2,
        );
        for owns in &mut h.owns {
            (owns[DOLLAR], owns[LOONIE]) = (50_000_000, 50_000_000);
        }
        let mut living = [10_000, 10_000];
        for month in start + 1..start + 90 {
            living = living.map(|p| p + p * dice.below(8) as u128 / 1000);
            let market = market(
                (60 + dice.below(40) as u128, 100),
                4000 + dice.below(8000) as u128,
                living,
            );
            let events = paid(&mut dice, &h, &f, month);
            let nothing = Arrival {
                market: market.clone(),
                events: vec![],
            };
            let before = arrive(h.clone(), &f, nothing);
            let figured = figured(&before, &f);
            let before = (before, figured);
            h = arrive(h, &f, Arrival { market, events });
            let due = bills(&h, &f);
            let page = slow(&h, &before, &f);
            assert_eq!(due, page, "seed {seed}, month {month}");
            for b in &due {
                let left = household::owed(&h, &f, *b).amount;
                refunds += (left < 0) as u32;
                let Word::Tax(_, year) = b.word else { panic!() };
                instalments += (left > 0 && month / 12 == year) as u32;
            }
            let trades = traded(&mut dice, &h);
            let decision = Decision {
                trades,
                payer: BANK,
                spends: vec![],
                notes: vec![],
            };
            h = act(h, &f, &decision).0;
            let page = slow(&h, &before, &f);
            assert_eq!(bills(&h, &f), page, "seed {seed}, after {month}");
        }
        deaths += h.died.iter().flatten().count();
    }
    assert!(
        refunds > 10 && instalments > 100 && deaths > 3,
        "{refunds} {instalments} {deaths}"
    );
}
