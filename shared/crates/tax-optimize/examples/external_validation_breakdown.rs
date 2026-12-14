//! Per-member settlement for independently invented tax scenarios.
//!
//! Uses the production projection and annual settlement for both the household
//! and each Canadian member. The per-member totals must reconcile to the
//! household Canadian liability. This example does not reimplement tax credits.
//!
//! Run: `cargo run -p tax-optimize --example external_validation_breakdown`

use std::collections::BTreeMap;

use cashflow::CashflowEvent;
use cashflow::facet::{
    CategoryFacet, FacetBag, PathDependenceFacet, SocialInsuranceFacet, TaxFacet,
};
use domain::currency::{CAD, Currency, USD};
use domain::id::MemberId;
use domain::time::Date;
use rust_decimal::Decimal;
use tax::annual::{Jurisdiction, TaxYear};
use tax::ca::CaLossCarryforward;
use tax::projection::TaxReturnProjection;
use tax::us::loss_carryover::UsCapitalLossCarryover;

const YEAR: i32 = 2026;
type Item = (&'static str, MemberId, i64, TaxFacet, SocialInsuranceFacet);

fn event(idx: usize, item: &Item) -> CashflowEvent {
    let (_, member, amount, tax, si) = *item;
    CashflowEvent::IncomeObserved {
        id: format!("item_{idx}").into(),
        category: "income".into(),
        member,
        amount: Currency::<USD>::new(Decimal::new(amount, 0)),
        at: Date::from_ymd(YEAR, 12, 31).unwrap(),
        facets: FacetBag {
            category: CategoryFacet::Income,
            path_dependence: PathDependenceFacet::Independent,
            tax,
            social_insurance: si,
            currency: cashflow::CurrencyFacet::Usd,
        },
    }
}

struct Scenario {
    name: &'static str,
    items: Vec<Item>,
    members: Vec<(&'static str, MemberId)>,
    banks: BTreeMap<MemberId, CaLossCarryforward>,
}

fn run(s: &Scenario) {
    let year = TaxYear(YEAR);
    let events: Vec<CashflowEvent> = s
        .items
        .iter()
        .enumerate()
        .map(|(i, it)| event(i, it))
        .collect();

    let mut us_proj = TaxReturnProjection::<USD>::new(Jurisdiction::Us);
    for ev in &events {
        us_proj.observe(ev);
    }
    let us_ret = us_proj.return_for_year(year);

    let mut ca_per_member = BTreeMap::new();
    for (_, m) in &s.members {
        let mut proj = TaxReturnProjection::<CAD>::new_for_member(Jurisdiction::Ca, *m);
        for ev in &events {
            proj.observe(ev);
        }
        ca_per_member.insert(*m, proj.return_for_year(year));
    }

    // Each member 60 at the end of the year.
    let household = tax::engine::Household::born_on(
        &s.members.iter().map(|(_, m)| *m).collect::<Vec<_>>(),
        domain::time::Date::from_ymd(year.0 - 60, 1, 1).unwrap(),
    );
    let outcome = tax_optimize::settle_year(
        &household,
        &us_ret,
        &ca_per_member,
        s.banks.clone(),
        UsCapitalLossCarryover::new(Currency::<USD>::zero(), Currency::<USD>::zero()),
    )
    .expect("settle");
    let st = outcome.settlement;

    println!("\n================  {}  ================", s.name);
    println!(
        "US tax (pre-FTC, read off TurboTax 1040 line 16/22): {:>14} USD",
        money(st.us_tax.amount())
    );
    println!("\nCA per-member liability (CAD), from the shared annual settlement:");
    let mut ca_total_cad = Decimal::ZERO;
    for (label, member) in &s.members {
        // Ask the same settlement implementation for each Canadian return;
        // do not maintain a second copy of personal credits or CPP/EI rules.
        let single = tax_optimize::settle_year(
            &household,
            &TaxReturnProjection::<USD>::new(Jurisdiction::Us).return_for_year(year),
            &BTreeMap::from([(*member, ca_per_member[member].clone())]),
            BTreeMap::from([(
                *member,
                s.banks
                    .get(member)
                    .copied()
                    .unwrap_or_else(|| CaLossCarryforward::new(Currency::zero())),
            )]),
            UsCapitalLossCarryover::new(Currency::<USD>::zero(), Currency::<USD>::zero()),
        )
        .expect("single-member Canadian settlement");
        let amount = tax::fx::usd_to_cad(single.settlement.ca_tax).amount();
        ca_total_cad += amount;
        println!("  {label:<12} {:>14} CAD", money(amount));
    }

    // Fidelity cross-check: recomputed CA total (CAD→USD) must equal the
    // settle_year ca_tax (USD) the fixtures capture. Trust this, not the print.
    let recomputed_usd = tax::fx::cad_to_usd(Currency::<CAD>::new(ca_total_cad)).amount();
    let delta = (recomputed_usd - st.ca_tax.amount()).abs();
    assert!(
        delta <= Decimal::new(1, 2),
        "BREAKDOWN DRIFTED from settle_year: recomputed {} USD vs ca_tax {} USD",
        recomputed_usd,
        st.ca_tax.amount()
    );
    println!(
        "  [fidelity ✓] CA total {} CAD = {} USD = settle_year ca_tax {} USD",
        money(ca_total_cad),
        money(recomputed_usd),
        money(st.ca_tax.amount())
    );
}

fn money(d: Decimal) -> String {
    format!("{:.2}", d.round_dp(2))
}

fn main() {
    let (worker_a, worker_b) = (MemberId::new(), MemberId::new());

    // Scenario 2 — working_worker_a_w2 (the recommended single anchor).
    let sc2 = Scenario {
        name: "working_worker_a_w2",
        items: vec![
            (
                "worker_a",
                worker_a,
                72_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
            (
                "worker_b",
                worker_b,
                48_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
        ],
        members: vec![("worker_a", worker_a), ("worker_b", worker_b)],
        banks: BTreeMap::new(),
    };

    // Scenario 1 — working_worker_a_self_employed.
    let sc1 = Scenario {
        name: "working_worker_a_self_employed",
        items: vec![
            (
                "worker_a",
                worker_a,
                72_000,
                TaxFacet::SelfEmploymentNet,
                SocialInsuranceFacet::CaCppSelfEmployed,
            ),
            (
                "worker_b",
                worker_b,
                48_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
        ],
        members: vec![("worker_a", worker_a), ("worker_b", worker_b)],
        banks: BTreeMap::new(),
    };

    // Scenario 3 — investment_realization (Worker A carries a $12k CA loss bank).
    let mut banks3 = BTreeMap::new();
    banks3.insert(
        worker_a,
        CaLossCarryforward::new(Currency::<CAD>::new(Decimal::new(12_000, 0))),
    );
    let sc3 = Scenario {
        name: "investment_realization",
        items: vec![
            (
                "worker_a",
                worker_a,
                360_000,
                TaxFacet::LTCG,
                SocialInsuranceFacet::None,
            ),
            (
                "worker_a",
                worker_a,
                60_000,
                TaxFacet::ForeignDividendWithheld,
                SocialInsuranceFacet::None,
            ),
            (
                "worker_b",
                worker_b,
                48_000,
                TaxFacet::EmploymentSalary,
                SocialInsuranceFacet::CaCppEiEmployee,
            ),
        ],
        members: vec![("worker_a", worker_a), ("worker_b", worker_b)],
        banks: banks3,
    };

    run(&sc2);
    run(&sc3);
    run(&sc1);
}
