//! Whole returns worked by hand: official examples, and an invented couple's
//! year. The Rust is proved to be the law's, so each asks whether the law is
//! right. What an `example` in `../Merrillfront/Law` asks is not asked again.

use taxes::canada;
use taxes::canada::income_tax::Return;
use taxes::canada::year::Assessed;
use taxes::enacted;
use taxes::returns::{self, Input, Person};
use taxes::us::capital_loss::{self, Losses};
use taxes::us::foreign_tax_credit::{Baskets, Category, PerCategory};
use taxes::us::rates::{Figures, Filing};
use taxes::us::retirement::{Distribution, Plan};
use taxes::us::tax_return::{self, Owed, Received, Totals};
use taxes::us::year as us_year;
use taxes::{Date, Flow, Income, Item, Payment, PerSource, Realized, Source, Wrapper};

// `Law/US/Return.lean`

fn earning(income: Income) -> Received {
    Received {
        income,
        qualified: taxes::nothing(),
        distributions: vec![],
        age: 0,
        loss: 0,
        carried: Losses { short: 0, long: 0 },
        short_gain: 0,
        short_loss: 0,
    }
}

fn no_income() -> Income {
    Income {
        wages: taxes::nothing(),
        interest: taxes::nothing(),
        dividends: taxes::nothing(),
        gains: taxes::nothing(),
        pensions: taxes::nothing(),
        benefits: taxes::nothing(),
    }
}

fn us_only(amount: u128) -> PerSource<u128> {
    PerSource {
        us: amount,
        canada: 0,
        resourced: 0,
    }
}

/// `US.paid`: a distribution of general category income arising in the US.
fn paid(plan: Plan, amount: u128, investment: u128, aged: bool) -> Distribution {
    Distribution {
        plan,
        amount,
        investment,
        aged,
        category: Category::General,
        source: Source::Us,
    }
}

fn totals(members: &[Received]) -> Totals {
    let each: Vec<Totals> = members.iter().map(tax_return::member_totals).collect();
    tax_return::total(&each, 0)
}

fn nothing_paid() -> Baskets {
    PerCategory {
        passive: taxes::nothing(),
        general: taxes::nothing(),
    }
}

fn owed(y: &Figures, f: Filing, members: &[Received], paid: &Baskets) -> Owed {
    tax_return::owed(y, f, &totals(members), paid, 0)
}

#[test]
fn early_distribution() {
    let y = enacted::us(2026);
    let you = Received {
        income: Income {
            wages: us_only(6000000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Employer(0), 2000000, 0, false)],
        ..earning(no_income())
    };
    assert_eq!(
        owed(&y, Filing::Other, &[you], &nothing_paid()).additional,
        200000
    );
}

#[test]
fn senior_deduction() {
    let y = enacted::us(2026);
    let old = |age, wages| Received {
        age,
        ..earning(Income {
            wages: us_only(wages),
            ..no_income()
        })
    };
    let couple = totals(&[old(65, 10000000), old(70, 7000000)]);
    assert_eq!(tax_return::senior(&y, Filing::Joint, &couple), 960000);
    assert_eq!(
        tax_return::taxable_income(&y, Filing::Joint, &couple),
        12490000
    );
    assert_eq!(
        tax_return::senior(
            &y,
            Filing::Joint,
            &totals(&[old(65, 15000000), old(70, 10000000)])
        ),
        0
    );
    assert_eq!(
        tax_return::senior(&y, Filing::Other, &totals(&[old(66, 5000000)])),
        600000
    );
}

/// A household with under $20,000 of foreign gain may leave the credit's limit
/// unadjusted (Treas. Reg. §1.904(b)-1(b)(3)). With $100,000 of pay in Canada
/// and $300,000 of gain in the US that is the higher tax, so if it were done, a
/// cent more of foreign gain would lower the tax by thousands of dollars.
#[test]
fn a_cent_more_of_foreign_gain_does_not_lower_the_tax() {
    let tax = |foreign: u128| {
        let gains = PerSource {
            canada: foreign,
            ..us_only(30_000_000)
        };
        let wages = PerSource {
            canada: 10_000_000,
            ..us_only(0)
        };
        let paid = PerCategory {
            passive: PerSource {
                canada: foreign / 4,
                ..us_only(0)
            },
            general: PerSource {
                canada: 3_000_000,
                ..us_only(0)
            },
        };
        let you = earning(Income {
            wages,
            gains,
            ..no_income()
        });
        let y = enacted::us(2026);
        tax_return::owed_total(&owed(&y, Filing::Other, &[you], &paid))
    };
    assert!(tax(1_999_999) <= tax(2_000_000) + 2);
}

// `Law/US/CapitalLoss.lean` and `Law/US/Return.lean`: capital losses

#[test]
fn capital_losses_on_a_joint_return() {
    let y = enacted::us(2026);
    let a = earning(Income {
        wages: us_only(10000000),
        gains: us_only(2000000),
        ..no_income()
    });
    let b = Received {
        loss: 3000000,
        carried: Losses {
            short: 0,
            long: 500000,
        },
        ..earning(no_income())
    };
    let t = totals(&[a.clone(), b.clone()]);
    assert_eq!(tax_return::agi(&t), 9700000);
    assert_eq!(tax_return::deemed(&y, Filing::Joint, &t), 300000);
    let out = tax_return::losses_out(&y, Filing::Joint, &t);
    assert_eq!(
        out,
        Losses {
            short: 0,
            long: 1200000
        }
    );
    let ta = tax_return::member_totals(&a);
    let tb = tax_return::member_totals(&b);
    assert_eq!(
        capital_loss::split(&out, &ta.capital, &tb.capital),
        (
            Losses { short: 0, long: 0 },
            Losses {
                short: 0,
                long: 1200000
            }
        )
    );
    assert_eq!(
        owed(&y, Filing::Joint, &[a, b], &nothing_paid()).regular,
        728000
    );
}

// `Law/Canada/Carryover.lean`: net capital losses

#[test]
fn net_capital_losses() {
    let r = enacted::canada(2026);
    let loss = canada_return(
        canada::income_tax::Income {
            gains: 1000000,
            losses: 3000000,
            ..no_canadian_income()
        },
        false,
    );
    assert_eq!(canada::income_tax::net_capital_loss(&loss), 1000000);
    assert_eq!(canada::carryover::losses_out(&loss), 1000000);
    let later = Return {
        net_capital_losses: 1000000,
        ..canada_return(
            canada::income_tax::Income {
                interest: 5000000,
                gains: 800000,
                ..no_canadian_income()
            },
            false,
        )
    };
    assert_eq!(canada::income_tax::loss_deduction(&later), 400000);
    assert_eq!(canada::carryover::losses_out(&later), 600000);
    assert_eq!(canada::income_tax::taxable(&r, &later), 5000000);
}

fn canada_return(income: canada::income_tax::Income, aged: bool) -> Return {
    Return {
        income,
        aged,
        rrsp_deduction: 0,
        foreign: 0,
        foreign_tax: 0,
        carried: 0,
        net_capital_losses: 0,
        death_year: false,
    }
}

fn no_canadian_income() -> canada::income_tax::Income {
    canada::income_tax::Income {
        parental_ei: 0,
        top_up: 0,
        employment: 0,
        pension: 0,
        arrangement: 0,
        cpp: 0,
        oas: 0,
        exempt: 0,
        rrsp: 0,
        interest: 0,
        dividends: 0,
        gains: 0,
        losses: 0,
    }
}

// An invented couple's year

fn date(year: u128, month: u128, day: u128) -> Date {
    Date { year, month, day }
}

const ADA: usize = 0;
const BEN: usize = 1;
const CHECKING: usize = 0;
const BROKERAGE: usize = 1;
const RRSP: usize = 2;

/// Ada and Ben, US citizens resident in Canada and married, their children
/// Cy and Di, and Eve, not yet born; 2026's payments and gains, and what was
/// withheld from Ada toward Canada.
fn worked_year() -> Input {
    let person = |alive, spouse: Option<usize>, born, gain: i128, owing, withheld| {
        let gains = if gain == 0 {
            vec![]
        } else {
            vec![Realized {
                date: date(2026, 12, 14),
                account: BROKERAGE,
                gain,
            }]
        };
        Person {
            alive,
            spouse,
            born,
            us_gains: gains.clone(),
            us_short: vec![],
            canada_gains: gains,
            carried: returns::Carry {
                us: us_year::carry_none(),
                canada: canada::year::Carry {
                    owing,
                    ..canada::year::carry_none()
                },
            },
            withheld,
        }
    };
    let dividend = Flow::Earned(Item::Dividends(true, true));
    Input {
        year: 2026,
        people: vec![
            person(true, Some(BEN), date(1970, 1, 15), 50000, 800000, 1900000),
            person(true, Some(ADA), date(1968, 7, 1), 150000, 0, 0),
            person(true, None, date(2010, 3, 1), 0, 0, 0),
            person(true, None, date(2012, 9, 1), 0, 0, 0),
            person(false, None, date(2030, 1, 1), 0, 0, 0),
        ],
        wrappers: vec![Wrapper::Ordinary, Wrapper::Ordinary, Wrapper::Rrsp],
        us_figures: enacted::us(2026),
        canada_rates: enacted::canada(2026),
        investment: vec![0; 3],
        paid: vec![
            Payment {
                person: ADA,
                date: date(2026, 11, 2),
                account: RRSP,
                amount: 1000000,
                flow: Flow::Withdrawn(3000000),
            },
            Payment {
                person: ADA,
                date: date(2026, 11, 1),
                account: CHECKING,
                amount: 500000,
                flow: Flow::Withdrawn(1300000),
            },
            Payment {
                person: BEN,
                date: date(2026, 11, 1),
                account: CHECKING,
                amount: 500000,
                flow: Flow::Withdrawn(1300000),
            },
            Payment {
                person: ADA,
                date: date(2026, 11, 15),
                account: CHECKING,
                amount: 9000000,
                flow: Flow::Income(Item::Wages),
            },
            Payment {
                person: ADA,
                date: date(2026, 11, 20),
                account: BROKERAGE,
                amount: 50000,
                flow: dividend,
            },
            Payment {
                person: BEN,
                date: date(2026, 11, 20),
                account: BROKERAGE,
                amount: 150000,
                flow: dividend,
            },
        ],
    }
}

#[test]
fn the_worked_year() {
    let input = worked_year();
    let a = returns::assess(&input);
    let r = &a.year;
    // The joint return owes $7,640.00, and Canada's tax is credited against all of
    // it. The others have a return each with nothing in it.
    assert!(r.us[1..]
        .iter()
        .all(|u| tax_return::owed_total(&u.owed) == 0));
    let whose: Vec<usize> = r.us[0].losses.iter().map(|l| l.0).collect();
    assert_eq!(whose, vec![ADA, BEN]);
    assert_eq!(r.us[0].filing, Filing::Joint);
    assert_eq!(
        r.us[0].owed,
        Owed {
            regular: 764000,
            credit: 764000,
            minimum: 0,
            niit: 0,
            additional: 0
        }
    );
    // Ada owes $24,801.40 to Canada, Ben nothing, and nor do the others, who
    // have no income.
    let of = |p: usize| &r.canada[p];
    let parts = |c: &Assessed| (c.federal, c.provincial, c.recovery, c.contributions);
    assert_eq!(parts(of(ADA)), (1341861, 561327, 0, 576952));
    assert!((1..r.canada.len()).all(|p| parts(of(p)) == (0, 0, 0, 0)));
    let credits = |p| (of(p).filed.foreign, of(p).filed.foreign_tax);
    assert_eq!(
        (credits(ADA), credits(BEN)),
        ((50000, 3673), (150000, 11019))
    );
    // What each carries into 2027: Canada's tax over its share of the $7,640.00.
    // Of $67,800, the taxable income but for $4,000 of gain at 0%, wages bear
    // $62,134.61 and the RRSP's payout $6,903.84. The gain bears nothing.
    let ada = &r.carried[ADA].us.foreign;
    let ben = &r.carried[BEN].us.foreign;
    assert_eq!(ada.general.canada.left.last(), Some(&1003240));
    assert_eq!(ada.passive.canada.left.last(), Some(&117261));
    assert_eq!(ada.passive.resourced.left.last(), Some(&4731));
    assert_eq!(ben.passive.resourced.room, 0);
    // Nothing refunded; the bases of 2027's instalments: Ada's net tax owing
    // to Canada is her tax less the $19,000 withheld from her RRSP
    // withdrawal and her wages.
    assert_eq!((a.refund, a.us_base, a.canada_base), (0, 0, 3188));
    assert_eq!(r.carried[ADA].canada.owing, 3188);
}

/// What a US return reads of person `p`'s year.
fn received(x: &Input, p: usize) -> Received {
    let (reported, _) = returns::reading::all_reported(x);
    let mut of = returns::residents::residents(x, &reported);
    of.american.swap_remove(p).received
}

#[test]
fn short_term_only_is_taxed_at_ordinary_rates() {
    let mut x = worked_year();
    x.paid.clear();
    x.people.truncate(1);
    let p = &mut x.people[0];
    p.us_gains.clear();
    p.canada_gains.clear();
    p.spouse = None;
    p.born = date(1980, 1, 1);
    let short = |gain| Realized {
        date: date(2026, 12, 14),
        account: BROKERAGE,
        gain,
    };
    p.us_short = vec![short(5_000_000)];
    let year = returns::assess(&x).year;
    assert_eq!(year.us.len(), 1);
    let u = &year.us[0];
    assert_eq!(u.agi, 5_000_000);
    // $50,000 less $16,100. First $12,400 at 10%, next $21,500 at 12%.
    assert_eq!(u.owed.regular, 382_000);
    let t = tax_return::member_totals(&received(&x, 0));
    assert_eq!(t.investment, 5_000_000);
    assert_eq!(tax_return::preferred(&t), 0);
    x.people[0].us_short = vec![short(-500_000)];
    let year = returns::assess(&x).year;
    assert_eq!(year.us[0].losses[0].1.short, 500_000);
}

#[test]
fn joint_netting_preserves_the_surviving_character() {
    let a = Received {
        short_gain: 800_000,
        ..earning(Income {
            gains: us_only(400_000),
            ..no_income()
        })
    };
    let mut b = Received {
        short_loss: 300_000,
        carried: Losses {
            short: 0,
            long: 600_000,
        },
        ..earning(no_income())
    };
    // A $5,000 net short gain absorbs the $2,000 net long loss.
    let t = totals(&[a.clone(), b.clone()]);
    assert_eq!(capital_loss::short_taxable(&t.capital), 300_000);
    assert_eq!(tax_return::preferred(&t), 0);
    // A $1,000 net short loss offsets the $4,000 long gain.
    b.short_loss = 900_000;
    b.carried.long = 0;
    let t = totals(&[a, b]);
    assert_eq!(capital_loss::short_taxable(&t.capital), 0);
    assert_eq!(tax_return::preferred(&t), 300_000);
    assert_eq!(tax_return::agi(&t), 300_000);
}

#[test]
fn parental_benefit_and_qualifying_employer_supplement() {
    let r = enacted::canada(2026);
    let x = canada_return(
        canada::income_tax::Income {
            employment: 2_000_000,
            top_up: 1_000_000,
            parental_ei: 3_000_000,
            ..no_canadian_income()
        },
        false,
    );
    assert_eq!(canada::income_tax::received(&x.income), 5_000_000);
    assert_eq!(
        canada::payroll::credited(&r.payroll, 2_000_000, 1_000_000),
        81_675 + 16_300
    );
    assert_eq!(
        canada::payroll::contributions(&r.payroll, 2_000_000, 1_000_000),
        81_675 + 16_500 + 16_300
    );
    assert_eq!(canada::income_tax::taxable(&r, &x), 5_000_000 - 16_500);
}
