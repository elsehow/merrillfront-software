//! Ordinary-income bridge: the same loss-bank threading as detailed settlement.
use super::*;
use domain::id::MemberId;
use tax::ca::CaLossCarryforward;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// Opening income is already in the account valuation, so reserve its unpaid
/// tax once. Future tax nets income; any excess becomes an essential expense.
/// Visit every calendar year, including years with only opening income/losses.
#[allow(clippy::too_many_arguments)]
pub(super) fn bridge(
    log: &events::EventLog,
    start: YearMonth,
    end: Date,
    ca_banks: BTreeMap<MemberId, CaLossCarryforward>,
    us_carryover: UsCapitalLossCarryover,
    income: &mut [f64],
    essential: &mut [f64],
) -> Result<(Vec<OrdinaryTaxYear>, f64)> {
    ensure!(
        !income.is_empty() && income.len() == essential.len(),
        "invalid tax schedule length"
    );
    let (us, ca) = tax_optimize::per_member_returns(log, end, ca_banks.keys().copied());
    let mut threader = tax_optimize::YearThreader::new(ca_banks, us_carryover)
        .with_household(tax_optimize::household_from_log(log)?);
    let last_year = start.year() + (start.month() as usize - 1 + income.len() - 1) as i32 / 12;
    let mut schedule = Vec::new();
    let mut projections = Vec::new();
    for year in start.year()..=last_year {
        let key = tax::TaxYear(year);
        let us_return = us.return_for_year(key);
        let ca_returns: BTreeMap<_, _> = ca
            .iter()
            .map(|(id, p)| (*id, p.return_for_year(key)))
            .collect();
        let paid = us_return.opening_tax_paid.to_f64_lossy()
            + ca_returns
                .values()
                .map(|r| {
                    r.opening_tax_paid.to_f64_lossy()
                        * tax::fx::pinned_cad_usd().rate().to_f64().unwrap()
                })
                .sum::<f64>();
        let tax = threader
            .settle(
                &us_return,
                &ca_returns,
                BTreeSet::new(),
                tax::us::federal::FilingStatus::MarriedJoint,
            )
            .with_context(|| format!("ordinary-income tax settlement failed for {year}"))?
            .total()
            .to_f64_lossy();
        let months: Vec<_> = (0..income.len())
            .filter(|m| start.year() + (start.month() as usize - 1 + m) as i32 / 12 == year)
            .collect();
        let gross = months.iter().map(|&m| income[m]).sum::<f64>();
        schedule.push(OrdinaryTaxYear {
            year,
            remaining_gross_income_usd: gross,
            assessed_tax_usd: tax,
            reserved_from_opening_assets: year == start.year(),
        });
        projections.push(sim::tax_state::TaxYearProjection {
            year,
            assessed: domain::currency::Currency::from_f64_retain(tax),
            prepaid: domain::currency::Currency::from_f64_retain(paid),
            withheld: domain::currency::Currency::zero(),
        });
    }
    let reserve =
        strategy::conditional_plan::tax_budget::apply(start, 0, &projections, income, essential)?;
    Ok((schedule, reserve))
}

#[cfg(test)]
mod tests {
    use super::*;
    use cashflow::event::OpeningTaxIncome;
    use cashflow::{CategoryFacet, FacetBag, PathDependenceFacet, TaxFacet};
    use domain::currency::{Currency, USD};
    use domain::id::EventId;
    use domain::time::Timestamp;
    use events::{Actor, SystemActor};

    /// A household of `members`, each 60 at the end of 2026: the first
    /// founds it, the others join as partners. The tax engine reads every
    /// member's age.
    fn dated(log: &mut events::EventLog, members: &[MemberId]) {
        let born = Date::from_ymd(1966, 1, 1).unwrap();
        let at = Timestamp::from_date(born);
        let actor = Actor::System(SystemActor::InitialPlanIngest);
        let hh = domain::id::HouseholdId::new();
        for (i, &member) in members.iter().enumerate() {
            let event = if i == 0 {
                plan::HouseholdEvent::Founded {
                    id: hh,
                    founding_member: member,
                }
            } else {
                plan::HouseholdEvent::MemberAdded {
                    household: hh,
                    member,
                    role: domain::household::HouseholdRole::Partner,
                }
            };
            log.append(plan::build_event(&event, EventId::new(), at, actor.clone()))
                .unwrap();
            log.append(plan::build_person_event(
                &plan::PersonEvent::Birthed {
                    id: member,
                    dob: born,
                    citizenship: vec![],
                    sex: domain::sex::Sex::Female,
                },
                EventId::new(),
                at,
                actor.clone(),
            ))
            .unwrap();
        }
    }

    fn log_with_opening(
        member: MemberId,
        tax: TaxFacet,
        amount: f64,
        paid: f64,
    ) -> events::EventLog {
        let mut log = events::EventLog::in_memory();
        dated(&mut log, &[member]);
        let date = Date::from_ymd(2026, 9, 4).unwrap();
        let ev = CashflowEvent::TaxYearOpening {
            as_of: date,
            income: vec![OpeningTaxIncome {
                member,
                usd: Currency::<USD>::from_f64(amount),
                cad: Currency::from_f64(amount / 0.73),
                facets: FacetBag {
                    tax,
                    category: CategoryFacet::Income,
                    path_dependence: PathDependenceFacet::Independent,
                    social_insurance: Default::default(),
                    currency: CurrencyFacet::Usd,
                },
            }],
            tax_paid_usd: Currency::from_f64(paid),
            tax_paid_cad: BTreeMap::new(),
            provenance: "test".into(),
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            Timestamp::from_date(date),
            Timestamp::from_date(date),
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
        log
    }

    #[test]
    fn future_tax_exceeding_income_is_not_discarded() {
        let mut income = vec![0.0, 100.0, 200.0];
        let mut essential = vec![0.0, 10.0, 20.0];
        strategy::conditional_plan::tax_budget::apply(
            YearMonth::new(2026, 12).unwrap(),
            0,
            &[sim::tax_state::TaxYearProjection {
                year: 2027,
                assessed: Currency::from_f64(900.),
                prepaid: Currency::zero(),
                withheld: Currency::zero(),
            }],
            &mut income,
            &mut essential,
        )
        .unwrap();
        assert_eq!(income, [0.0, 0.0, 0.0]);
        assert_eq!(essential, [0.0, 310.0, 320.0]);
    }

    fn observe(
        log: &mut events::EventLog,
        member: MemberId,
        year: i32,
        tax: TaxFacet,
        amount: f64,
    ) {
        let date = Date::from_ymd(year, 12, 1).unwrap();
        let at = Timestamp::from_date(date);
        let ev = CashflowEvent::IncomeObserved {
            id: format!("gain-{year}").into(),
            category: "realized gain".into(),
            member,
            amount: Currency::from_f64(amount),
            at: date,
            facets: FacetBag {
                tax,
                category: CategoryFacet::Income,
                path_dependence: PathDependenceFacet::Independent,
                social_insurance: Default::default(),
                currency: CurrencyFacet::Usd,
            },
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            at,
            at,
            Actor::System(SystemActor::InitialPlanIngest),
        ))
        .unwrap();
    }

    #[test]
    fn opening_losses_survive_zero_income_year_and_exhaust_once() {
        let member = MemberId::new();
        let mut log = log_with_opening(member, TaxFacet::RealizedLTCGUS, -600_000.0, 0.0);
        for year in 2027..=2029 {
            observe(&mut log, member, year, TaxFacet::RealizedLTCGUS, 300_000.0);
        }
        let mut income = vec![0.0; 40];
        let mut essential = vec![0.0; 40];
        let (schedule, _) = bridge(
            &log,
            YearMonth::new(2026, 9).unwrap(),
            Date::from_ymd(2030, 1, 1).unwrap(),
            BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
            &mut income,
            &mut essential,
        )
        .unwrap();
        assert_eq!(schedule[1].assessed_tax_usd, 0.0);
        assert_eq!(schedule[2].assessed_tax_usd, 0.0);
        assert!(schedule[3].assessed_tax_usd > 10_000.0);
        assert!((essential.iter().sum::<f64>() - schedule[3].assessed_tax_usd).abs() < 1e-6);
    }

    #[test]
    fn authored_canadian_loss_bank_is_member_specific() {
        let member_a = MemberId::new();
        let member_b = MemberId::new();
        let run = |owner| {
            let mut log = events::EventLog::in_memory();
            dated(&mut log, &[member_a, member_b]);
            observe(&mut log, owner, 2026, TaxFacet::RealizedGainCA, 600_000.0);
            let bank = CaLossCarryforward::new(Currency::from_f64(600_000.0 / 0.73 * 0.5));
            bridge(
                &log,
                YearMonth::new(2026, 9).unwrap(),
                Date::from_ymd(2028, 1, 1).unwrap(),
                BTreeMap::from([(member_a, bank)]),
                UsCapitalLossCarryover::zero(),
                &mut [0.0; 16],
                &mut [0.0; 16],
            )
            .unwrap()
            .1
        };
        // The bank shelters the gain's taxable half from member a's regular
        // tax; what is left is Canada's minimum tax (s. 127.52: the whole gain,
        // a carried net capital loss at half), which the engine assesses.
        let (a, b) = (run(member_a), run(member_b));
        assert!(a > 0.0 && a < b / 2.0, "{a} {b}");
        assert!(b > 100_000.0);
    }

    #[test]
    fn opening_tax_is_reserved_even_without_remaining_income() {
        let log = log_with_opening(
            MemberId::new(),
            TaxFacet::EmploymentSalary,
            200_000.0,
            12_345.0,
        );
        let mut income = vec![0.0; 16];
        let mut essential = vec![100.0; 16];
        let (schedule, reserve) = bridge(
            &log,
            YearMonth::new(2026, 9).unwrap(),
            Date::from_ymd(2028, 1, 1).unwrap(),
            BTreeMap::new(),
            UsCapitalLossCarryover::zero(),
            &mut income,
            &mut essential,
        )
        .unwrap();
        assert!(reserve > 0.0);
        assert!((reserve - (schedule[0].assessed_tax_usd - 12_345.0)).abs() < 1e-6);
        assert_eq!(schedule.len(), 2);
        assert_eq!(schedule[1].assessed_tax_usd, 0.0);
        assert_eq!(income, vec![0.0; 16]);
        assert_eq!(essential, vec![100.0; 16]);
    }
}
