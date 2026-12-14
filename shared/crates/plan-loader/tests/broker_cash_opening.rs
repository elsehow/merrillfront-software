use domain::{id::AccountId, time::Date};
use plan_loader::broker_cash::{bind_currencies, bind_usd};
use rust_decimal::Decimal;

fn fixture(cash: &str, cad: &str) -> (tempfile::TempDir, plan_loader::CompiledPlan, AccountId) {
    let dir = tempfile::tempdir().unwrap();
    let usd: Decimal = cash.parse().unwrap();
    let cad_units: Decimal = cad.parse().unwrap();
    let total = usd + cad_units * Decimal::new(75, 2);
    std::fs::write(dir.path().join("positions.csv"), format!(
        "CurrencyPrimary,EndingCash,BaseCurrency,ReportDate,SettledCash\nUSD,{cash},USD,20261002,{cash}\nCAD,{cad},USD,20261002,{cad}\nBASE_SUMMARY,{total},USD,20261002,{total}\nSymbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass\nABC,100,10000,8000,20200102,20200102,STK\n"
    )).unwrap();
    std::fs::write(
        dir.path().join("plan.yaml"),
        r#"
evaluation_date: 2026-10-05
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, lots_file: positions.csv}
  - {name: other, owner: alice, type: taxable, balance: 10000}
income: []
expenses: {essential: [], flexible: []}
"#,
    )
    .unwrap();
    let plan = plan_loader::load_plan(dir.path().join("plan.yaml")).unwrap();
    let account = events::project(&plan.log, &portfolio::OpeningLotSourcesProjection, None)
        .unwrap()
        .keys()
        .next()
        .unwrap()
        .0;
    (dir, plan, account)
}
fn report_date() -> Date {
    Date::from_ymd(2026, 10, 2).unwrap()
}
fn start_date() -> Date {
    Date::from_ymd(2026, 10, 5).unwrap()
}

#[test]
fn conversion_preserves_exact_lots_and_wealth_and_requires_a_cost_book() {
    for cash in ["0", "2000.37"] {
        let (dir, plan, account) = fixture(cash, "0");
        let before = portfolio::project_holdings(&plan.log).unwrap();
        let bound = bind_usd(
            &plan.log,
            account,
            &dir.path().join("positions.csv"),
            report_date(),
            start_date(),
            Decimal::new(75, 2),
        )
        .unwrap();
        let after = portfolio::project_holdings(&bound.log).unwrap();
        assert_eq!(
            bound.source.units.amount(),
            cash.parse::<Decimal>().unwrap()
        );
        assert_eq!(bound.snapshot.settled_usd, Some(bound.source.units));
        assert_eq!(bound.source.reported_at, report_date());
        assert_eq!(bound.source.opening_at, start_date());
        assert_eq!(
            after.per_account[&account].lots,
            before.per_account[&account].lots[..1]
        );
        // The investment account keeps its securities and no cash.
        assert_eq!(after.per_account[&account].cash.amount(), Decimal::ZERO);
        assert_eq!(
            after.per_account[&account].value().amount(),
            Decimal::from(10000)
        );
        assert!(
            after.per_account[&bound.source.cash_account]
                .lots
                .is_empty()
        );
        assert_eq!(
            before
                .per_account
                .values()
                .map(|a| a.value().amount())
                .sum::<Decimal>(),
            after
                .per_account
                .values()
                .map(|a| a.value().amount())
                .sum::<Decimal>()
        );
        assert_eq!(portfolio::project_holdings(&plan.log).unwrap(), before);
        assert!(sim::opening_sales::initial_state(&bound.log, Some(start_date()), None).is_err());
        assert!(
            bind_usd(
                &bound.log,
                account,
                &dir.path().join("positions.csv"),
                report_date(),
                start_date(),
                Decimal::new(75, 2)
            )
            .is_err()
        );
        let decoded = portfolio::broker_cash::openings(&bound.log).unwrap();
        assert_eq!(decoded, vec![bound.source]);
    }
}

#[test]
fn changed_source_wrong_account_and_wrong_date_are_rejected() {
    let (dir, plan, account) = fixture("2000", "0");
    let path = dir.path().join("positions.csv");
    let original = std::fs::read_to_string(&path).unwrap();
    std::fs::write(&path, original.replace(",8000,", ",8001,")).unwrap();
    assert!(
        bind_usd(
            &plan.log,
            account,
            &path,
            report_date(),
            start_date(),
            Decimal::new(75, 2)
        )
        .err()
        .unwrap()
        .to_string()
        .contains("securities source")
    );
    std::fs::write(&path, original).unwrap();
    let accounts = events::project(&plan.log, &portfolio::AccountProjection, None).unwrap();
    let other = *accounts.keys().find(|id| **id != account).unwrap();
    assert!(
        bind_usd(
            &plan.log,
            other,
            &path,
            report_date(),
            start_date(),
            Decimal::new(75, 2)
        )
        .is_err()
    );
    assert!(
        bind_usd(
            &plan.log,
            account,
            &path,
            start_date(),
            start_date(),
            Decimal::new(75, 2)
        )
        .is_err()
    );
}

#[test]
fn cad_cash_is_not_reclassified_as_usd() {
    let (dir, plan, account) = fixture("2000", "100");
    assert!(
        bind_usd(
            &plan.log,
            account,
            &dir.path().join("positions.csv"),
            report_date(),
            start_date(),
            Decimal::new(75, 2)
        )
        .err()
        .unwrap()
        .to_string()
        .contains("CAD cash needs")
    );
}

#[test]
fn mixed_currency_conversion_preserves_securities_and_native_cash() {
    for usd in ["0", "2000.37"] {
        let (dir, plan, account) = fixture(usd, "200.23");
        let before = portfolio::project_holdings(&plan.log).unwrap();
        let bound = bind_currencies(
            &plan.log,
            account,
            &dir.path().join("positions.csv"),
            report_date(),
            start_date(),
            Decimal::new(75, 2),
        )
        .unwrap();
        let cad = bound.source.cad.as_ref().unwrap();
        let after = portfolio::project_holdings(&bound.log).unwrap();
        let accounts = events::project(&bound.log, &portfolio::AccountProjection, None).unwrap();
        assert_eq!(
            accounts[&cad.account].currency,
            domain::currency::CurrencyFacet::Cad
        );
        assert_eq!(cad.units.amount(), Decimal::new(20023, 2));
        assert_eq!(
            after.per_account[&cad.account].cash.amount(),
            cad.units.amount()
        );
        assert_eq!(
            after.per_account[&bound.source.cash_account].cash,
            bound.source.units
        );
        assert_eq!(
            after.per_account[&account].lots,
            before.per_account[&account].lots[..1]
        );
        let converted = after
            .per_account
            .iter()
            .map(|(id, a)| {
                a.value().amount()
                    * if *id == cad.account {
                        Decimal::new(75, 2)
                    } else {
                        Decimal::ONE
                    }
            })
            .sum::<Decimal>();
        // The loader held the cash as $1 units rounded to a cent; the
        // native accounts hold the report's exact amounts. Wealth changes by
        // that rounding and nothing else.
        let reported = bound.snapshot.reported_total_usd.amount();
        assert_eq!(
            converted,
            before
                .per_account
                .values()
                .map(|a| a.value().amount())
                .sum::<Decimal>()
                - portfolio::units::round_cents(reported)
                + reported
        );
        let schema: plan_loader::schema::Plan =
            serde_yaml::from_str(&std::fs::read_to_string(dir.path().join("plan.yaml")).unwrap())
                .unwrap();
        let named =
            plan_loader::retirement::bind_continuation(&schema, &bound.log, &plan.members).unwrap();
        assert_eq!(named.len(), 2);
        assert!(
            named
                .iter()
                .all(|a| a.id != cad.account && a.id != bound.source.cash_account)
        );
        assert!(sim::opening_sales::initial_state(&bound.log, Some(start_date()), None).is_err());
        assert_eq!(
            portfolio::broker_cash::openings(&bound.log).unwrap(),
            vec![bound.source]
        );
    }
}

#[test]
fn fractional_security_costs_preserve_the_original_decimal_fold() {
    let (dir, _, _) = fixture("2000.37", "200.23");
    let path = dir.path().join("positions.csv");
    let raw = std::fs::read_to_string(&path).unwrap();
    let rows = (0..37)
        .map(|i| {
            format!(
                "ABC,{}.123456789,12345.678901,9876.543219,20200102,20200102,STK\n",
                i + 1
            )
        })
        .collect::<String>();
    std::fs::write(
        &path,
        raw.replace("ABC,100,10000,8000,20200102,20200102,STK\n", &rows),
    )
    .unwrap();
    let plan = plan_loader::load_plan(dir.path().join("plan.yaml")).unwrap();
    let sources =
        events::project(&plan.log, &portfolio::OpeningLotSourcesProjection, None).unwrap();
    let account = sources.keys().next().unwrap().0;
    let before = portfolio::project_holdings(&plan.log).unwrap();
    let bound = bind_currencies(
        &plan.log,
        account,
        &path,
        report_date(),
        start_date(),
        Decimal::new(75, 2),
    )
    .unwrap();
    let after = portfolio::project_holdings(&bound.log).unwrap();
    assert_eq!(
        after.per_account[&account].lots,
        before.per_account[&account].lots[..37]
    );
    // The cash leaves with its stand-in lot; the securities stay exact.
    assert_eq!(
        after.per_account[&account].cash,
        before.per_account[&account].cash
    );
    assert_eq!(
        after.per_account[&account].value(),
        before.per_account[&account].value()
            - domain::currency::Currency::new(portfolio::units::round_cents(
                bound.snapshot.reported_total_usd.amount()
            ))
    );
}

#[test]
fn derived_cash_preserves_named_continuation_and_rejects_substituted_ownership() {
    let (dir, plan, account) = fixture("2000", "0");
    let schema: plan_loader::schema::Plan =
        serde_yaml::from_str(&std::fs::read_to_string(dir.path().join("plan.yaml")).unwrap())
            .unwrap();
    let prior =
        plan_loader::retirement::bind_continuation(&schema, &plan.log, &plan.members).unwrap();
    let bound = bind_usd(
        &plan.log,
        account,
        &dir.path().join("positions.csv"),
        report_date(),
        start_date(),
        Decimal::new(75, 2),
    )
    .unwrap();
    let actual =
        plan_loader::retirement::bind_continuation(&schema, &bound.log, &plan.members).unwrap();
    assert_eq!(actual.len(), prior.len());
    for (a, b) in actual.iter().zip(&prior) {
        assert_eq!(a.id, b.id);
        assert_eq!(a.contract, b.contract);
    }
    for mismatch in [false, true] {
        let mut log = events::EventLog::in_memory();
        for env in bound.log.iter() {
            if env.variant == portfolio::broker_cash::VARIANT {
                if mismatch {
                    let mut receipt = portfolio::broker_cash::Opening::decode(env).unwrap();
                    receipt.owner = domain::id::MemberId::new();
                    log.append(receipt.encode(env.id, env.actor.clone()))
                        .unwrap();
                }
            } else {
                log.append(env.clone()).unwrap();
            }
        }
        assert!(plan_loader::retirement::bind_continuation(&schema, &log, &plan.members).is_err());
    }
}
