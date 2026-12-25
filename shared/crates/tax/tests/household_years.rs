//! The household's law (`spec/household`) on this crate's tables and against its
//! answers for a year.

use household::figures::figures;
use household::*;
use rust_decimal::Decimal;
use serde_json::json;
use tax::engine::trial::{TrialYear, trial_with_sales};
use tax::engine::{Sale, figures::stated};
use taxes::returns::carry_none;
use taxes::{Date, Item, Status, Wrapper};

const FIRST: u32 = 2026;
const YEARS: u32 = 5;

/// Nothing gets dearer.
fn market(loonie: u128, shares: &[i128]) -> Market {
    let mut sell = vec![SCALE, loonie, SCALE, loonie];
    sell.extend(shares.iter().map(|cents| *cents as u128 * SCALE));
    Market {
        buy: sell.clone(),
        sell,
    }
}

/// A couple, each with a bank account, an IRA and an RRSP.
fn facts(joint: bool) -> Facts {
    let status = Status {
        us_citizen: true,
        resident_in_canada: true,
        elects_out_of_rollover: false,
        elects_us_residence: false,
        common_law: false,
    };
    let born = |year| Date {
        year,
        month: 3,
        day: 1,
    };
    Facts {
        born: vec![born(1950), born(1980)],
        status: vec![status; 2],
        spouse: vec![Some(1), Some(0)],
        joint,
        wrapper: [Wrapper::Ordinary, Wrapper::Ira, Wrapper::Rrsp].repeat(2),
        first: FIRST,
        before: vec![carry_none(6); 2],
        last_year: [0, 0],
    }
}

/// Two years before the first, with a great deal of money.
fn opened(market: Market) -> Household {
    let mut h = empty(12 * FIRST - 24, market, vec![0, 0, 0, 1, 1, 1], 2);
    for owns in &mut h.owns {
        owns[DOLLAR] = 1 << 40;
    }
    h
}

fn next(h: Household, f: &Facts, events: Vec<(Word, Vec<Change>)>) -> Household {
    let market = h.market.clone();
    arrive(h, f, Arrival { market, events })
}

fn to(account: Account, asset: Asset, amount: i128) -> Change {
    Change {
        account,
        asset,
        amount,
    }
}

#[test]
fn enacted_figures_are_the_vendored_tables() {
    let f = facts(true);
    let mut h = opened(market(SCALE, &[]));
    while h.month < 12 * 2027 {
        h = next(h, &f, vec![]);
    }
    for year in [2026, 2027] {
        let table = stated(year as i32, Decimal::ONE).unwrap();
        assert_eq!(figures(&h, &f, year), (table.us, table.canada));
    }
}

/// Invented years at one exchange rate, each paid in one month. Every sum is
/// whole cents of both dollars. The tax program is told a year's sums, and what
/// losses the year before left.
#[test]
fn finished_years_owe_what_the_tax_program_says() {
    let items = [
        (Item::Wages(false, false), "EmploymentSalary", 9_000_000),
        (Item::Interest(false), "OrdinaryInterest", 800_000),
        (
            Item::Dividends(true, false, true),
            "QualifiedDividendUS",
            800_000,
        ),
        (
            Item::Dividends(true, false, false),
            "OrdinaryDividendUS",
            800_000,
        ),
        (
            Item::Dividends(false, true, true),
            "EligibleDividendCanadian",
            800_000,
        ),
    ];
    let plans = [(1, "TraditionalIraDistribution"), (2, "RrspDistribution")];
    let mut dice = 7_u64;
    let mut below = |n: u64| {
        dice = dice
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        3 * (1 + (dice >> 33) % n) as i128
    };
    let dollars = |cents| json!(Decimal::from_i128_with_scale(cents, 2));
    for joint in [true, false].repeat(10) {
        let f = facts(joint);
        // Each sells one share a year: what it cost, in each country, and fetches.
        let shares: Vec<_> = (0..2 * YEARS)
            .map(|_| [(); 3].map(|()| below(3_000_000)))
            .collect();
        let fetch: Vec<_> = shares.iter().map(|s| s[2]).collect();
        let had = shares.iter().enumerate().map(|(i, s)| {
            let word = Word::Had(s[0] as u128, (s[1] * 4 / 3) as u128);
            (word, vec![to(i % 2 * 3, 4 + i, 1)])
        });
        let mut h = next(opened(market(SCALE * 3 / 4, &fetch)), &f, had.collect());
        while h.month < 12 * FIRST {
            h = next(h, &f, vec![]);
        }
        let mut carried: Option<TrialYear> = None;
        for year in 0..YEARS as usize {
            let (mut events, mut people, mut sales) = (vec![], vec![], vec![]);
            for who in 0..2 {
                let bank = 3 * who;
                let mut lines = Vec::new();
                for (item, facet, most) in items {
                    let n = below(most);
                    events.push((Word::Received(item, who), vec![to(bank, DOLLAR, n)]));
                    lines.push((facet, [n, n]));
                }
                for (plan, facet) in plans {
                    let n = below(500_000);
                    let changes = vec![to(bank + plan, DOLLAR, -n), to(bank, DOLLAR, n)];
                    events.push((Word::Move, changes));
                    lines.push((facet, [n, n]));
                }
                let share = 2 * year + who;
                let [cost, canadian, n] = shares[share];
                let sold = vec![to(bank, 4 + share, -1), to(bank, DOLLAR, n)];
                events.push((Word::Sell(share), sold));
                lines.push(("RealizedLTCGUS", [n - cost, 0]));
                lines.push(("RealizedGainCA", [0, n - canadian]));
                sales.push(vec![Sale::projection(n - cost, n - canadian, n - cost)]);
                let read = |c: usize| -> Vec<_> {
                    let cents = |n| dollars(if c == 0 { n } else { n * 4 / 3 });
                    lines
                        .iter()
                        .map(|(facet, n)| (*facet, cents(n[c])))
                        .collect()
                };
                let losses = carried.as_ref().map(|t| t.canada[who].losses);
                people.push(json!({
                    "born": (["1950-03-01", "1980-03-01"][who]),
                    "us": read(0),
                    "canada": read(1),
                    "canada_losses": losses.unwrap_or_default(),
                }));
            }
            let losses = carried.as_ref().map(|t| t.us_losses).unwrap_or_default();
            let trial = json!({
                "year": FIRST as usize + year, "usd_per_cad": "0.75", "joint": joint,
                "people": people, "us_losses": losses,
            });
            let trial = serde_json::from_value(trial).unwrap();
            let said = trial_with_sales(&trial, &sales).unwrap().0;
            h = next(h, &f, events);
            for _ in 0..12 {
                h = next(h, &f, vec![]);
            }
            let closed = h.years[year].closed.as_mut().unwrap();
            let tax = dollars(closed.tax[0] + closed.tax[1]);
            assert_eq!(tax, json!(said.tax), "{joint} {year}");
            // It hears only of losses, and gives the US ones to the first person.
            let out = std::mem::replace(&mut closed.carried, vec![carry_none(6); 2]);
            for (who, c) in out.iter().enumerate() {
                closed.carried[who].canada_losses = c.canada_losses;
                closed.carried[0].us_losses.short += c.us_losses.short;
                closed.carried[0].us_losses.long += c.us_losses.long;
            }
            carried = Some(said);
        }
    }
}
