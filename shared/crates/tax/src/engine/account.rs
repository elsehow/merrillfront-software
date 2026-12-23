//! Paired tax assessment for the owner-attributed account ledger.

use super::{
    CANADA_SHELTERS, EngineError, Household, Kind, US_SHELTERS, capital_loss_carry, clear_capital,
    engine_person, figures, push_income, short_term, taxes_due, wrappers,
};
use crate::numeraire::TableIndices;
use figures::{cents, dollars, signed_cents, translate_cents};
use rust_decimal::Decimal;
use taxes::{
    Item, Realized,
    returns::{Input, Returns, refund, sales},
};

/// Nonnegative loss carryovers in the cents of each country.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CapitalLosses {
    pub us_short: u128,
    pub us_long: u128,
    pub canada: u128,
}

/// Gross benefits and distributions in the projection's common USD.
/// Governmental plans are fully taxable here, with no after-tax basis.
#[derive(Debug, Clone, Copy, Default)]
pub struct Retirement {
    pub social_security: Decimal,
    pub cpp: Decimal,
    pub oas: Decimal,
    pub governmental: Decimal,
}

/// Income and gains for a filer, in dollars before the engine rounds them.
#[derive(Debug, Clone, Copy, Default)]
pub struct Filer {
    /// US and Canadian dollar amounts used by the respective return.
    pub wages: (Decimal, Decimal),
    /// Gross Canadian maternity and parental EI in common USD. Assumed
    /// Canadian-source general income for the US credit projection.
    pub parental_ei: Decimal,
    /// Gross supplement eligible for the EI exemption, excluded from wages
    /// above. It is pensionable employment income.
    pub qualifying_top_up: Decimal,
    pub retirement: Retirement,
    pub dividends: (Decimal, Decimal),
    pub interest: (Decimal, Decimal),
    pub us_short: Decimal,
    pub us_long: Decimal,
    pub canada_gain: Decimal,
    pub carried: CapitalLosses,
    /// Tax withheld from the filer toward Canada in the year, in common USD,
    /// which their Canadian net tax owing is reckoned after.
    pub canada_withheld: Decimal,
    /// The filer's Canadian net tax owing for the year before, cents in
    /// common USD, which the threshold of the next year's instalments reads.
    pub canada_owing_before: u128,
}

pub struct Year<'a> {
    pub year: i32,
    /// The year whose law the run assesses on: the vendored year it opens in
    /// (`figures::figures_on`).
    pub table: i32,
    pub joint: bool,
    pub joint_before: bool,
    pub usd_per_cad: Decimal,
    /// Income and gains in household order.
    pub filers: &'a [Filer],
}

#[derive(Debug, Default, PartialEq)]
pub struct Assessment {
    /// Both returns after inter-country credits, including Canadian employee
    /// contributions and net of refundable credits. Excludes cash prepayments.
    pub total_tax: Decimal,
    /// Tax with gains and loss carryovers, less tax with neither, in USD.
    pub incremental_tax: Decimal,
    /// Loss carryovers in household order.
    pub carried: Vec<CapitalLosses>,
    /// Each country's tax, the US's less what it refunds, in USD: the US's,
    /// then Canada's.
    pub due: [Decimal; 2],
    /// Each country's base of the next year's instalments, in USD
    /// (`Engine.usBase`, `Engine.canadaBase`).
    pub instalment_base: [Decimal; 2],
    /// Each filer's Canadian net tax owing for the year, cents in common USD,
    /// in household order (`Engine.carriedOut`).
    pub canada_owing: Vec<u128>,
}

/// Assess the baseline and actual year with the shared annual engine.
/// Both assessments reuse the filing facts, projected schedules and payments.
pub fn assess(household: &Household, year: &Year<'_>) -> Result<Assessment, EngineError> {
    assess_sales(household, year, &[])
}

/// Per-owner sale rows use the same common USD cents as the projection.
pub fn assess_sales(
    household: &Household,
    year: &Year<'_>,
    sales: &[Vec<sales::Sale>],
) -> Result<Assessment, EngineError> {
    if !sales.is_empty() && sales.len() != year.filers.len() {
        return Err(EngineError::AccountFilers);
    }
    let mut input = input(household, year)?;
    super::validate_sales(sales, input.people.len())?;
    input.sales = sales.to_vec();
    let settled = taxes::returns::assess(&input);
    let returns = settled.year;
    let (us, canada) = net_due(&returns);
    let carried = returns
        .carried
        .iter()
        .map(|c| {
            Ok(CapitalLosses {
                us_short: c.us_losses.short,
                us_long: c.us_losses.long,
                canada: translate_cents(c.canada_losses, year.usd_per_cad, true)
                    .ok_or(EngineError::Currency)?,
            })
        })
        .collect::<Result<_, EngineError>>()?;
    // Clear every filer's gains before pricing the household without sales.
    input.sales = Vec::new();
    let mut has_capital = false;
    for person in &mut input.people {
        has_capital |= clear_capital(person);
    }
    let (base_us, base_canada) = if has_capital || sales.iter().any(|rows| !rows.is_empty()) {
        net_due(&taxes::returns::assemble(&input))
    } else {
        (us, canada)
    };
    Ok(Assessment {
        total_tax: us + canada,
        incremental_tax: us + canada - base_us - base_canada,
        carried,
        due: [us, canada],
        instalment_base: [dollars(settled.us_base), dollars(settled.canada_base)],
        canada_owing: settled.carried.iter().map(|c| c.owing).collect(),
    })
}

fn net_due(returns: &Returns) -> (Decimal, Decimal) {
    let (us, canada) = taxes_due(returns);
    (dollars(us) - dollars(refund(returns)), dollars(canada))
}

fn input(household: &Household, year: &Year<'_>) -> Result<Input, EngineError> {
    if household.people.len() != year.filers.len() {
        return Err(EngineError::AccountFilers);
    }
    let fx = year.usd_per_cad;
    if fx <= Decimal::ZERO {
        return Err(EngineError::Currency);
    }
    let (us_figures, canada_rates) =
        figures::figures_on(year.table, year.year, TableIndices::BASE, fx)?;
    let end = taxes::Date {
        year: year.year.max(0) as u128,
        month: 12,
        day: 31,
    };
    let mut paid = Vec::with_capacity(year.filers.len() * 3);
    let mut people = Vec::with_capacity(year.filers.len());
    for (p, filer) in year.filers.iter().enumerate() {
        let account = Kind::Ordinary.account(p);
        let gains = |amount| {
            let gain = signed_cents(amount);
            if gain == 0 {
                vec![]
            } else {
                vec![Realized {
                    date: end,
                    account,
                    gain,
                }]
            }
        };
        // Match the corresponding annual return facets, including payments
        // visible in only one country when the cents differ.
        for ((us, ca), item) in [
            (filer.interest, Item::Interest(false)),
            (filer.dividends, Item::Dividends(true, false, true)),
            (filer.wages, Item::Wages(false, false)),
        ] {
            push_income(&mut paid, p, end, item, us, ca * fx);
        }
        use taxes::{Flow, Program};
        for (item, amount) in [
            (Item::ParentalEi, filer.parental_ei),
            (Item::QualifyingTopUp, filer.qualifying_top_up),
        ] {
            super::push_payment(
                &mut paid,
                p,
                end,
                Kind::Ordinary,
                cents(amount),
                Flow::Income(item, None),
            );
        }
        let r = filer.retirement;
        for (program, amount) in [
            (Program::SocialSecurity, r.social_security),
            (Program::Cpp, r.cpp),
            (Program::Oas, r.oas),
        ] {
            super::push_payment(
                &mut paid,
                p,
                end,
                Kind::Ordinary,
                cents(amount),
                Flow::Income(Item::Benefits(program), None),
            );
        }
        let distribution = cents(r.governmental);
        super::push_payment(
            &mut paid,
            p,
            end,
            Kind::Governmental,
            distribution,
            Flow::Withdrawn(distribution),
        );
        let mut carry = capital_loss_carry();
        carry.us_losses.short = filer.carried.us_short;
        carry.us_losses.long = filer.carried.us_long;
        carry.canada_losses =
            translate_cents(filer.carried.canada, fx, false).ok_or(EngineError::Currency)?;
        carry.owing = filer.canada_owing_before;
        let mut person = engine_person(household, p, year.year, carry);
        person.withheld = cents(filer.canada_withheld);
        (person.us_short_gain, person.us_short_loss) = short_term(filer.us_short)?;
        person.us_gains = gains(filer.us_long);
        person.canada_gains = gains(filer.canada_gain * fx);
        people.push(person);
    }
    Ok(Input {
        year: end.year,
        people,
        wrappers: wrappers(household),
        joint: year.joint,
        joint_before: year.joint_before,
        us_shelters: US_SHELTERS,
        canada_shelters: CANADA_SHELTERS,
        us_figures,
        canada_rates,
        paid,
        sales: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        annual::{AnnualReturn, Jurisdiction, TaxYear},
        engine::{Carried, assess as assess_return, facet_key},
    };
    use cashflow::TaxFacet;
    use domain::{
        currency::{CAD, Currency, USD},
        id::MemberId,
        time::Date,
    };
    use std::collections::BTreeMap;

    fn reference(household: &Household, year: &Year<'_>) -> Assessment {
        let current = TaxYear(year.year);
        let mut us = AnnualReturn::empty(current, Jurisdiction::Us);
        let mut ca = BTreeMap::new();
        let mut carried = Carried::none(year.filers.len());
        for (i, (person, filer)) in household.people.iter().zip(year.filers).enumerate() {
            let member = person.member;
            let mut canadian = AnnualReturn::empty(current, Jurisdiction::Ca);
            for (facet, (u, c)) in [
                (TaxFacet::EmploymentSalary, filer.wages),
                (TaxFacet::QualifiedDividendUS, filer.dividends),
                (TaxFacet::OrdinaryInterest, filer.interest),
            ] {
                us.line_items
                    .insert(facet_key(member, facet), Currency::new(u));
                canadian
                    .line_items
                    .insert(facet_key(member, facet), Currency::new(c));
            }
            ca.insert(member, canadian);
            carried.0[i].us_losses.short = filer.carried.us_short;
            carried.0[i].us_losses.long = filer.carried.us_long;
            carried.0[i].canada_losses = filer.carried.canada;
        }
        let assess = |us: &AnnualReturn<USD>,
                      ca: &BTreeMap<MemberId, AnnualReturn<CAD>>,
                      losses: &Carried| {
            assess_return(
                household,
                &super::super::Year {
                    year: year.year,
                    us,
                    ca,
                    joint: year.joint,
                    joint_before: year.joint_before,
                    usd_per_cad: year.usd_per_cad,
                    indices: TableIndices::BASE,
                },
                losses,
            )
            .unwrap()
        };
        let base = assess(&us, &ca, &Carried::none(year.filers.len()));
        for (person, filer) in household.people.iter().zip(year.filers) {
            let member = person.member;
            for (facet, gain) in [
                (TaxFacet::RealizedSTCGUS, filer.us_short),
                (TaxFacet::RealizedLTCGUS, filer.us_long),
            ] {
                us.line_items
                    .insert(facet_key(member, facet), Currency::new(gain));
            }
            ca.get_mut(&member).unwrap().line_items.insert(
                facet_key(member, TaxFacet::RealizedGainCA),
                Currency::new(filer.canada_gain),
            );
        }
        let actual = assess(&us, &ca, &carried);
        Assessment {
            total_tax: actual.us + actual.canada,
            incremental_tax: actual.us + actual.canada - base.us - base.canada,
            carried: actual
                .carried
                .0
                .into_iter()
                .map(|c| CapitalLosses {
                    us_short: c.us_losses.short,
                    us_long: c.us_losses.long,
                    canada: c.canada_losses,
                })
                .collect(),
            ..Default::default()
        }
    }

    fn invented_filers() -> [Filer; 2] {
        let d = Decimal::from;
        [
            Filer {
                parental_ei: Decimal::ZERO,
                qualifying_top_up: Decimal::ZERO,
                retirement: Retirement::default(),
                wages: (d(81_300), d(91_350)),
                dividends: (d(7_230), d(9_988)),
                interest: (Decimal::new(1_440_505, 3), d(1_985)),
                us_short: d(3_200),
                us_long: d(-24_300),
                canada_gain: d(23_870),
                carried: CapitalLosses {
                    us_short: 110_000,
                    us_long: 290_033,
                    canada: 148_220,
                },
                ..Filer::default()
            },
            Filer {
                parental_ei: Decimal::ZERO,
                qualifying_top_up: Decimal::ZERO,
                retirement: Retirement::default(),
                wages: (d(29_450), d(75_410)),
                dividends: (d(14_880), d(20_510)),
                interest: (d(210), Decimal::ZERO),
                us_short: d(-9_400),
                us_long: d(348_100),
                canada_gain: d(-373_800),
                carried: CapitalLosses {
                    us_short: 1_880_080,
                    us_long: 1_103_000,
                    canada: 1_480_099,
                },
                ..Filer::default()
            },
        ]
    }

    #[test]
    fn paired_returns_match_annual_tallies() {
        let born = |year| Date::from_ymd(year, 7, 1).unwrap();
        let ids = [MemberId::new(), MemberId::new()];
        let filers = invented_filers();
        let baseline = filers.map(|f| Filer {
            us_short: Decimal::ZERO,
            us_long: Decimal::ZERO,
            canada_gain: Decimal::ZERO,
            carried: CapitalLosses::default(),
            ..f
        });
        let mut sub_cent = baseline;
        sub_cent[0].us_short = Decimal::new(-4, 3);
        sub_cent[1].us_long = Decimal::new(5, 3);
        sub_cent[0].canada_gain = Decimal::new(8, 3);
        let losses_only = std::array::from_fn(|i| Filer {
            carried: filers[i].carried,
            ..baseline[i]
        });

        for year in 2026..=2029 {
            for (joint, joint_before, death_year) in [
                (true, true, false),
                (true, true, true),
                (false, true, false),
                (false, false, false),
            ] {
                let died = death_year.then(|| Date::from_ymd(year, 6, 12).unwrap());
                let members = [(ids[0], born(1960), None), (ids[1], born(1962), died)];
                let n = if joint { 2 } else { 1 };
                let household = Household::citizens_in_canada(&members[..n]);
                for usd_per_cad in [Decimal::ONE, Decimal::new(7_255_091_765_321, 13)] {
                    for filers in [filers, baseline, sub_cent, losses_only] {
                        // The annual engine's own tables, which the
                        // reference assesses on.
                        let input = Year {
                            year,
                            table: figures::table_year(year).unwrap(),
                            joint,
                            joint_before,
                            usd_per_cad,
                            filers: &filers[..n],
                        };
                        let expected = reference(&household, &input);
                        let actual = assess(&household, &input).unwrap();
                        assert_eq!(actual.carried, expected.carried);
                        assert_eq!(actual.total_tax, expected.total_tax);
                        assert_eq!(
                            actual.incremental_tax.serialize(),
                            expected.incremental_tax.serialize()
                        );
                    }
                }
            }
        }
    }

    /// Filers of other ages, with no income at all, with a short-term net below
    /// a cent and past the engine's bound: the assessment still agrees with
    /// the annual engine, and the shortcut that skips the baseline when there
    /// is no capital changes nothing.
    #[test]
    fn young_filers_empty_years_and_bounds_match_the_annual_engine() {
        let born = |year| Date::from_ymd(year, 7, 1).unwrap();
        let ids = [MemberId::new(), MemberId::new()];
        let filers = invented_filers();
        let baseline = filers.map(|f| Filer {
            us_short: Decimal::ZERO,
            us_long: Decimal::ZERO,
            canada_gain: Decimal::ZERO,
            carried: CapitalLosses::default(),
            ..f
        });
        let mut small_loss = baseline;
        small_loss[0].us_short = Decimal::new(-6, 3);
        let losses_without_income = [
            Filer {
                us_long: Decimal::from(-32_700),
                canada_gain: Decimal::from(-32_900),
                ..Filer::default()
            },
            Filer::default(),
        ];
        for (births, filers) in [
            ([1984, 1985], filers),
            ([1962, 1963], baseline),
            ([1962, 1963], small_loss),
            ([1962, 1963], losses_without_income),
        ] {
            let household = Household::citizens_in_canada(&[
                (ids[0], born(births[0]), None),
                (ids[1], born(births[1]), None),
            ]);
            for usd_per_cad in [
                Decimal::ONE,
                Decimal::new(72_550_917, 8),
                Decimal::new(89, 2),
            ] {
                let input = Year {
                    year: 2028,
                    table: figures::table_year(2028).unwrap(),
                    joint: true,
                    joint_before: true,
                    usd_per_cad,
                    filers: &filers,
                };
                let expected = reference(&household, &input);
                let actual = assess(&household, &input).unwrap();
                assert_eq!(actual.carried, expected.carried);
                assert_eq!(actual.total_tax, expected.total_tax);
                assert_eq!(
                    actual.incremental_tax.serialize(),
                    expected.incremental_tax.serialize()
                );
            }
        }
        let household = Household::citizens_in_canada(&[(ids[0], born(1962), None)]);
        let out_of_bounds = Filer {
            us_short: dollars((1 << 50) + 1),
            ..Filer::default()
        };
        assert!(matches!(
            assess(
                &household,
                &Year {
                    year: 2028,
                    table: 2026,
                    joint: false,
                    joint_before: false,
                    usd_per_cad: Decimal::ONE,
                    filers: &[out_of_bounds],
                },
            ),
            Err(EngineError::ShortTerm)
        ));
    }
}
