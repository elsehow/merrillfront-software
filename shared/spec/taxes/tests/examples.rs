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
use taxes::{
    Date, Facts, Flow, Income, Item, Legal, Payment, PerSource, Realized, Shelters, Source, Status,
    Wrapper,
};

// `Law/US/Return.lean`

fn earning(income: Income) -> Received {
    Received {
        income,
        qualified: taxes::nothing(),
        distributions: vec![],
        benefits: 0,
        age: 0,
        loss: 0,
        carried: Losses { short: 0, long: 0 },
        cash: 0,
        currency_loss: 0,
        currency_gain: 0,
        abroad: false,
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
fn pub_915_examples() {
    let y = enacted::us(2026);
    // Example 2: no benefits taxable, no tax.
    let casey = Received {
        income: Income {
            interest: us_only(25000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Employer(0), 1550000, 0, true)],
        benefits: 560000,
        ..earning(no_income())
    };
    // Pat's wages of $14,000, less the $1,000 paid into an IRA, which the
    // engine has no word for.
    let pat = Received {
        income: Income {
            wages: us_only(1300000),
            ..no_income()
        },
        ..earning(no_income())
    };
    let t = totals(&[casey.clone(), pat.clone()]);
    assert_eq!(tax_return::benefits_included(Filing::Joint, &t), 0);
    assert_eq!(tax_return::agi(Filing::Joint, &t), 2875000);
    assert_eq!(
        tax_return::owed_total(&owed(&y, Filing::Joint, &[casey, pat], &nothing_paid())),
        0
    );
    // Example 1, as a single return.
    let you = Received {
        income: Income {
            wages: us_only(940000),
            interest: us_only(99000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Employer(0), 1860000, 0, true)],
        benefits: 598000,
        ..earning(no_income())
    };
    let t = totals(std::slice::from_ref(&you));
    assert_eq!(tax_return::benefits_included(Filing::Other, &t), 299000);
    assert_eq!(tax_return::agi(Filing::Other, &t), 3198000);
    assert_eq!(tax_return::taxable_income(&y, Filing::Other, &t), 1588000);
    assert_eq!(
        tax_return::owed_total(&owed(&y, Filing::Other, &[you], &nothing_paid())),
        165760
    );
}

#[test]
fn early_distribution() {
    let y = enacted::us(2026);
    let you = Received {
        income: Income {
            wages: us_only(6000000),
            ..no_income()
        },
        distributions: vec![paid(Plan::Ira(0), 2000000, 0, false)],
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
    assert_eq!(
        tax_return::senior(&y, Filing::Separate, &totals(&[old(66, 5000000)])),
        0
    );
}

/// A joint return for 2025 whose minimum tax binds: $300,000 of wages and a
/// $2,000,000 long-term gain. Form 1040, line 11: $2,300,000; line 15,
/// $2,268,500. Qualified Dividends and Capital Gain Tax Worksheet: line 5,
/// $268,500; line 18, 15% of $331,550, $49,732.50; line 21, 20% of $1,668,450,
/// $333,690; line 22, $50,134; lines 23 and 25, $433,556.50. Form 6251: no
/// exemption from $1,800,700 of line 4; line 18, 28% of $300,000 less $4,782,
/// $79,218; line 38, $462,640.50; line 11, $29,084. The NIIT is 3.8% of the
/// gain, $76,000.
#[test]
fn a_joint_return_by_form_6251() {
    let couple = [
        earning(Income {
            wages: us_only(30000000),
            gains: us_only(200000000),
            ..no_income()
        }),
        earning(no_income()),
    ];
    assert_eq!(
        owed(&enacted::us(2025), Filing::Joint, &couple, &nothing_paid()),
        Owed {
            regular: 43355650,
            credit: 0,
            minimum: 2908400,
            niit: 7600000,
            additional: 0
        }
    );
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
    assert_eq!(tax_return::agi(Filing::Joint, &t), 9700000);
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

// `Law/US/Return.lean` and `Law/Canada/Carryover.lean`: gifts

#[test]
fn gifts_section_170p() {
    let y = enacted::us(2026);
    let w = |cash| Received {
        cash,
        ..earning(Income {
            wages: us_only(10000000),
            ..no_income()
        })
    };
    assert_eq!(
        tax_return::charitable(Filing::Joint, &totals(&[w(300000)])),
        200000
    );
    assert_eq!(
        tax_return::taxable_income(&y, Filing::Joint, &totals(&[w(300000)])),
        6580000
    );
    assert_eq!(
        tax_return::charitable(Filing::Other, &totals(&[w(80000)])),
        80000
    );
    let small = Received {
        cash: 90000,
        ..earning(Income {
            interest: us_only(100000),
            ..no_income()
        })
    };
    assert_eq!(
        tax_return::charitable(Filing::Other, &totals(&[small])),
        60000
    );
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
        gifts: 0,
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
        rrif: 0,
        interest: 0,
        eligible: 0,
        other: 0,
        gains: 0,
        losses: 0,
    }
}

// `Law/Canada/IncomeTax.lean`: the CRA's 2025 return for British Columbia

/// Of someone born in 1955: $3,000 of wages, $20,000 of interest, $2,000 of
/// eligible dividends and a $10,240 RRSP withdrawal.
///
/// T1: line 12000, 138% of the dividends, $2,760; lines 15000 and 26000,
/// $36,000, at 14.5%, $5,220. Lines 30000, $16,129; 30100, $9,028; 31200, 1.64%
/// of the wages, $49.20; 31260, $1,471; so line 33800, 14.5% of $26,677.20,
/// $3,868.19. Line 40425, 15.0198% of $2,760, $414.55. Line 42900, $937.26.
///
/// BC428: 5.06% of $36,000, $1,821.60. Lines 58040, $12,932; 58080, $5,799;
/// 58300, $49.20; so line 58840, 5.06% of $18,780.20, $950.28. Line 61520, 12%
/// of $2,760, $331.20. The reduction, $562 less 3.56% of the $10,980 over
/// $25,020, $171.11. Line 80, $369.01, whose lines are rounded each; rounded
/// once it is a cent less.
#[test]
fn a_retiree_by_t1_and_bc428() {
    let r = enacted::canada(2025);
    let x = canada_return(
        canada::income_tax::Income {
            employment: 300000,
            interest: 2000000,
            eligible: 200000,
            rrsp: 1024000,
            ..no_canadian_income()
        },
        true,
    );
    assert_eq!(canada::income_tax::federal(&r, &x), 93726);
    assert_eq!(canada::income_tax::provincial(&r, &x), 36900);
}

/// $95,000 of wages, above both CPP ceilings. Schedule 8: line 30800,
/// $3,356.10; line 22215, $678 + $396, $1,074. T1: line 26000, $93,926; its tax,
/// $15,812.33; lines 30000, $16,129, 30800, 31200, $1,077.48, and 31260, $1,471,
/// at 14.5%, $3,194.87; line 42900, $12,617.46. BC428: $5,931.3364 less 5.06% of
/// $17,365.58, $5,052.638, rounded down.
#[test]
fn wages_by_t1_schedule_8_and_bc428() {
    let r = enacted::canada(2025);
    let wages = canada::income_tax::Income {
        employment: 9500000,
        ..no_canadian_income()
    };
    let x = canada_return(wages, false);
    assert_eq!(canada::income_tax::taxable(&r, &x), 9392600);
    assert_eq!(canada::income_tax::federal(&r, &x), 1261746);
    assert_eq!(canada::income_tax::provincial(&r, &x), 505263);
}

// An invented couple's year

fn date(year: u128, month: u128, day: u128) -> Date {
    Date { year, month, day }
}

fn shelters(sheltered: &[Wrapper]) -> Shelters {
    let has = |w| sheltered.contains(&w);
    Shelters {
        ordinary: has(Wrapper::Ordinary),
        rrsp: has(Wrapper::Rrsp),
        tfsa: has(Wrapper::Tfsa),
        ira: has(Wrapper::Ira),
        plan529: has(Wrapper::Plan529),
        hsa: has(Wrapper::Hsa),
        elective: has(Wrapper::Elective),
        governmental: has(Wrapper::Governmental),
        roth: has(Wrapper::Roth),
    }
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
    let in_canada = Status {
        us_citizen: true,
        resident_in_canada: true,
    };
    let person = |member, spouse: Option<usize>, born, gain: i128, owing, withheld| {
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
            facts: Facts {
                member,
                spouse,
                status: in_canada,
            },
            born,
            us_view: Legal {
                taxes: true,
                spouse,
            },
            canada_view: Legal {
                taxes: true,
                spouse,
            },
            us_gains: gains.clone(),
            us_currency_loss: 0,
            us_currency_gain: 0,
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
    let dividend = Flow::Earned(Item::Dividends(true, false, true));
    Input {
        year: 2026,
        people: vec![
            person(true, Some(BEN), date(1970, 1, 15), 50000, 800000, 1900000),
            person(true, Some(ADA), date(1968, 7, 1), 150000, 0, 0),
            person(true, None, date(2010, 3, 1), 0, 0, 0),
            person(true, None, date(2012, 9, 1), 0, 0, 0),
            person(false, None, date(2030, 1, 1), 0, 0, 0),
        ],
        wrappers: vec![
            Wrapper::Ordinary,
            Wrapper::Ordinary,
            Wrapper::Rrsp,
            Wrapper::Tfsa,
        ],
        joint: true,
        us_shelters: shelters(&[
            Wrapper::Rrsp,
            Wrapper::Ira,
            Wrapper::Plan529,
            Wrapper::Hsa,
            Wrapper::Elective,
            Wrapper::Governmental,
        ]),
        canada_shelters: shelters(&[
            Wrapper::Rrsp,
            Wrapper::Tfsa,
            Wrapper::Ira,
            Wrapper::Elective,
            Wrapper::Governmental,
        ]),
        us_figures: enacted::us(2026),
        canada_rates: enacted::canada(2026),
        investment: vec![0; 4],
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
                flow: Flow::Income(Item::Wages(false, false)),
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
    // The joint return owes $7,640.00 less a credit of $7,393.45: $246.55. The
    // others have a return each with nothing in it.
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
            credit: 739345,
            minimum: 0,
            niit: 0,
            additional: 0
        }
    );
    assert_eq!(tax_return::owed_total(&r.us[0].owed), 24655);
    // Ada owes $24,801.40 to Canada, Ben nothing, and nor do the others, who
    // have no income.
    let of = |p: usize| r.canada[p].as_ref().unwrap();
    let parts = |c: &Assessed| (c.federal, c.provincial, c.recovery, c.contributions);
    assert_eq!(parts(of(ADA)), (1341861, 561327, 0, 576952));
    assert!((1..r.canada.len()).all(|p| parts(of(p)) == (0, 0, 0, 0)));
    let credits = |p| (of(p).filed.foreign, of(p).filed.foreign_tax);
    assert_eq!(
        (credits(ADA), credits(BEN)),
        ((50000, 3673), (150000, 11019))
    );
    // What each carries into 2027.
    let ada = &r.carried[ADA].us.foreign;
    let ben = &r.carried[BEN].us.foreign;
    assert_eq!(ada.general.canada.left.last(), Some(&1042246));
    assert_eq!(ada.passive.canada.left.last(), Some(&121595));
    assert_eq!(ada.passive.resourced.left.iter().sum::<u128>(), 0);
    assert_eq!(ben.passive.resourced.room, 9961);
    // Nothing refunded; the bases of 2027's instalments: Ada's net tax owing
    // to Canada is her tax less the $19,000 withheld from her RRSP
    // withdrawal and her wages.
    assert_eq!((a.refund, a.us_base, a.canada_base), (0, 24655, 3188));
    assert_eq!(r.carried[ADA].canada.owing, 3188);
}

// `Law/Returns.lean`: each person claims their own gifts in Canada

/// The worked year, with Ben giving $1,000 in cash in December and Ada $300.
#[test]
fn gifts_claimed_by_their_giver() {
    let mut input = worked_year();
    for (who, amount) in [(BEN, 100000), (ADA, 30000)] {
        input.paid.push(Payment {
            person: who,
            date: date(2026, 12, 1),
            account: CHECKING,
            amount,
            flow: Flow::Given(true),
        });
    }
    let r = returns::assess(&input).year;
    let of = |p: usize| r.canada[p].as_ref().unwrap();
    let (a, b) = (of(ADA), of(BEN));
    assert_eq!((a.filed.gifts, b.filed.gifts), (30000, 100000));
    assert_eq!(
        (&a.carries.gifts, &b.carries.gifts),
        (&vec![0; 5], &vec![0; 5])
    );
    // Ben owes Canada nothing, so his credit is lost.
    assert_eq!(b.federal, 0);
}

/// What a US return reads of person `p`'s year.
fn received(x: &Input, p: usize) -> Received {
    let (reported, _) = returns::reading::all_reported(x, &x.paid);
    let mut of = returns::residents::residents(x, &reported);
    of.american.swap_remove(p).received
}

#[test]
fn currency_alone_stays_ordinary() {
    let mut x = worked_year();
    x.paid.clear();
    x.people.truncate(1);
    let p = &mut x.people[0];
    p.us_gains.clear();
    p.canada_gains.clear();
    p.us_view.spouse = None;
    p.canada_view.spouse = None;
    p.facts.spouse = None;
    p.us_currency_loss = 50000;
    let r = returns::assess(&x).year;
    assert_eq!(r.us.len(), 1);
    assert_eq!(received(&x, 0).currency_loss, 50000);
    assert_eq!(r.us[0].agi, 0);
    assert_eq!(r.us[0].losses[0].1.long, 0);

    x.people[0].us_currency_loss = 0;
    x.people[0].us_currency_gain = 5000000;
    for abroad in [true, false] {
        x.people[0].facts.status.resident_in_canada = abroad;
        let r = returns::assess(&x).year;
        let u = &r.us[0];
        let t = tax_return::member_totals(&received(&x, 0));
        assert_eq!(u.agi, 5000000);
        assert_eq!(t.ordinary, 5000000);
        assert_eq!(t.investment, 5000000);
        assert_eq!(t.foreign.passive.canada, if abroad { 5000000 } else { 0 });
        assert_eq!(t.foreign.passive.us, if abroad { 0 } else { 5000000 });
        assert_eq!(t.capital.long_gain, 0);
        assert_eq!(t.capital.short_gain, 0);
    }
}

#[test]
fn currency_losses_offset_joint_income_without_a_capital_loss_limit() {
    let mut x = worked_year();
    let before = returns::assess(&x).year;
    x.people[ADA].us_currency_loss = 400000;
    x.people[BEN].us_currency_loss = 300000;
    let after = returns::assess(&x).year;
    assert_eq!(before.us[0].agi - after.us[0].agi, 700000);
    assert_eq!(after.us[0].losses, before.us[0].losses);
}

#[test]
fn currency_net_changes_investment_income_and_capital_loss_absorption() {
    let y = enacted::us(2026);
    // Wages alone exceed the threshold, so only net investment income limits NIIT.
    let mut m = earning(Income {
        wages: us_only(30000000),
        interest: us_only(100000),
        ..no_income()
    });
    m.currency_gain = 50000;
    let t = tax_return::member_totals(&m);
    assert_eq!(tax_return::niit_on(Filing::Other, &t), 5700);
    m.currency_gain = 0;
    m.currency_loss = 50000;
    let t = tax_return::member_totals(&m);
    assert_eq!(tax_return::niit_on(Filing::Other, &t), 1900);
    m.currency_loss = 150000;
    let t = tax_return::member_totals(&m);
    assert_eq!(tax_return::niit_on(Filing::Other, &t), 0);

    // The ordinary loss leaves only $1,000 above the standard deduction.
    let mut m = earning(Income {
        wages: us_only(y.basic_deduction.other + 300000),
        ..no_income()
    });
    m.loss = 300000;
    m.currency_loss = 200000;
    let t = tax_return::member_totals(&m);
    assert_eq!(tax_return::losses_out(&y, Filing::Other, &t).long, 200000);
}

#[test]
fn short_term_only_is_taxed_at_ordinary_rates() {
    let mut x = worked_year();
    x.paid.clear();
    x.people.truncate(1);
    let p = &mut x.people[0];
    p.us_gains.clear();
    p.canada_gains.clear();
    p.us_view.spouse = None;
    p.canada_view.spouse = None;
    p.facts.spouse = None;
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
    assert_eq!(tax_return::agi(Filing::Joint, &t), 300_000);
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
