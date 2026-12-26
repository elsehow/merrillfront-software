//! `Merrillfront/Program/TaxExample.lean`'s year, what an account may take, and
//! how a year's figures grow.

use household::figures::figures;
use household::*;
use taxes::returns::carry_none;
use taxes::{Date, Item, Status, Wrapper};

const WORLD: Asset = 4;
const ANN: Person = 0;
const BOB: Person = 1;
const BANK: Account = 0;
const IRA: Account = 1;
const HIS: Account = 2;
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
                        Word::Withheld(Country::Canada, ANN),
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
    f.before[ANN].canada.rrsp_room = 2_000_000;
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
