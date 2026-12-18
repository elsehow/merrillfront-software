//! Invented stock/cash/derivative facts. No copied fund compositions.
use domain::currency::{Currency, USD};
use domain::symbol::Symbol;
use rust_decimal::Decimal;
use serde_json::json;
use tax_optimize::composition::{Projection, ProjectionRequest, TargetBasis, project};

fn request() -> ProjectionRequest {
    serde_json::from_value(json!({
        "schema_version":2, "composition_id":"b".repeat(64), "target_fund":"VT",
        "target_basis":"published_stock_only_v1",
        "book":{"funds":{"VT":{"A":"0.6","B":"0.3"}}, "direct":{},
            "fund_coverage":{"VT":{"published_equity_weight":"0.9", "unweighted_equity_rows":0,
                "zero_weight_equity_rows":0, "reported_categories":{
                    "short_term_reserves":{"reported_weight":"0.08", "rows":2, "unweighted_rows":0},
                    "derivatives":{"reported_weight":"0.02", "rows":1, "unweighted_rows":0}
                }}}},
        "allocation":{"equity":"1","bond":"0","reit":"0","cash":"0"},
        "holdings":[{"symbol":"VT","asset_class":"Equity","value_usd":"1000"}]
    }))
    .unwrap()
}

fn usd(n: i64) -> Currency<USD> {
    Currency::new(Decimal::from(n))
}

fn conserved(p: &Projection) {
    assert_eq!(
        p.actual_coverage.mapped_company_usd + p.actual_coverage.noncompany_usd(),
        p.equity.actual_usd
    );
    assert_eq!(
        p.target_coverage.mapped_company_usd + p.target_coverage.noncompany_usd(),
        p.equity.target_usd
    );
    assert_eq!(
        p.companies.values().fold(usd(0), |a, r| a + r.actual_usd),
        p.actual_coverage.mapped_company_usd
    );
    assert_eq!(
        p.companies.values().fold(usd(0), |a, r| a + r.target_usd),
        p.target_coverage.mapped_company_usd
    );
}

#[test]
fn offsetting_derivatives_and_financing_do_not_establish_full_company_coverage() {
    let mut r = request();
    r.book
        .funds
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .insert("A".into(), Decimal::new(7, 1).try_into().unwrap());
    let facts = r.book.fund_coverage.get_mut(&Symbol::new("VT")).unwrap();
    facts.published_equity_weight = Decimal::ONE.try_into().unwrap();
    facts
        .reported_categories
        .get_mut("short_term_reserves")
        .unwrap()
        .reported_weight = Decimal::new(-2, 2);
    let p = project(&r).unwrap();
    assert_eq!(p.unresolved_actual_usd, usd(0));
    assert_eq!(p.unresolved_target_usd, usd(0));
    assert!(p.complete_published_stock_coverage);
    assert!(!p.complete_coverage);
    assert!(
        p.actual_coverage
            .reported_nonstock_symbols
            .contains(&Symbol::new("VT"))
    );
    assert!(p.target_coverage.reported_nonstock_symbols.is_empty());
    conserved(&p);
}

#[test]
fn stock_target_scales_only_targets_not_actual_fund_weights() {
    let r = request();
    let p = project(&r).unwrap();
    assert_eq!(p.target_stock_denominator, Some(Decimal::new(9, 1)));
    assert_eq!(p.companies["A"].actual_usd, usd(600));
    assert_eq!(p.companies["B"].actual_usd, usd(300));
    assert_eq!(p.target_coverage.mapped_company_usd, usd(1000));
    assert_eq!(p.target_coverage.noncompany_usd(), usd(0));
    assert_eq!(
        p.actual_coverage.outside_published_stock_basis_usd,
        usd(100)
    );
    assert_eq!(p.actual_coverage.unidentified_published_stock_usd, usd(0));
    assert_eq!(p.cash.actual_usd, usd(0)); // No cash inferred from category/notional reports.
    assert!(p.complete_published_stock_coverage);
    assert!(!p.complete_coverage);
    conserved(&p);
}

#[test]
fn vt_only_zero_stock_drift_requires_stock_budget_not_whole_fund_budget() {
    let mut r = request();
    r.allocation.equity = Decimal::new(9, 1).try_into().unwrap();
    r.allocation.cash = Decimal::new(1, 1).try_into().unwrap();
    let p = project(&r).unwrap();
    assert!(p.companies.values().all(|row| row.drift_usd == usd(0)));
    // Instrument-sleeve accounting is deliberately not economic look-through.
    assert_eq!(p.equity.drift_usd, usd(100));
    assert_eq!(p.cash.drift_usd, usd(-100));
    conserved(&p);
}

#[test]
fn unidentified_stocks_stay_in_denominator_and_never_cancel() {
    let mut r = request();
    r.book.funds.get_mut(&r.target_fund).unwrap().remove("B");
    let p = project(&r).unwrap();
    assert_eq!(p.actual_coverage.unidentified_published_stock_usd, usd(300));
    assert!(p.target_coverage.unidentified_published_stock_usd > usd(333));
    assert!(p.companies["A"].target_usd < usd(667)); // Not normalized to 1000.
    assert!(!p.complete_published_stock_coverage);
    conserved(&p);
}

#[test]
fn missing_source_and_unweighted_rows_have_distinct_visibility() {
    let mut r = request();
    r.book
        .fund_coverage
        .get_mut(&r.target_fund)
        .unwrap()
        .unweighted_equity_rows = 1;
    r.holdings.push(
        serde_json::from_value(
            json!({"symbol":"NO_SOURCE", "asset_class":"Equity", "value_usd":"100"}),
        )
        .unwrap(),
    );
    let p = project(&r).unwrap();
    assert_eq!(p.actual_coverage.missing_source_usd, usd(100));
    assert!(
        p.target_coverage
            .unweighted_stock_symbols
            .contains(&r.target_fund)
    );
    assert_eq!(p.target_coverage.noncompany_usd(), usd(0));
    assert!(!p.complete_published_stock_coverage); // A zero dollar gap does not clear missing rows.
    conserved(&p);
}

#[test]
fn normalized_repeating_fractions_conserve_without_phantom_unknowns() {
    let mut r = request();
    r.book.funds.insert(
        r.target_fund.clone(),
        ["A", "B", "C"]
            .into_iter()
            .map(|c| (c.to_owned(), Decimal::new(1, 1).try_into().unwrap()))
            .collect(),
    );
    r.book
        .fund_coverage
        .get_mut(&r.target_fund)
        .unwrap()
        .published_equity_weight = Decimal::new(3, 1).try_into().unwrap();
    let p = project(&r).unwrap();
    assert_eq!(p.target_coverage.noncompany_usd(), usd(0));
    assert!(
        p.companies
            .values()
            .all(|c| c.target_usd > usd(333) && c.target_usd < usd(334))
    );
    assert!(p.complete_published_stock_coverage);
    assert_eq!(
        serde_json::to_value(&p).unwrap(),
        serde_json::to_value(project(&r).unwrap()).unwrap()
    );
    conserved(&p);
}

#[test]
fn invalid_metadata_and_implicit_schema_upgrades_are_rejected() {
    let mut r = request();
    r.schema_version = 1;
    assert!(project(&r).is_err());
    let mut r = request();
    r.book.fund_coverage.clear();
    assert!(project(&r).is_err());
    let mut r = request();
    r.book
        .fund_coverage
        .get_mut(&r.target_fund)
        .unwrap()
        .published_equity_weight = Decimal::new(8, 1).try_into().unwrap();
    assert!(project(&r).is_err());
    let mut r = request();
    r.book.funds.get_mut(&r.target_fund).unwrap().clear();
    r.book
        .fund_coverage
        .get_mut(&r.target_fund)
        .unwrap()
        .published_equity_weight = Decimal::ZERO.try_into().unwrap();
    assert!(project(&r).is_err());
}

#[test]
fn legacy_packets_replay_but_cannot_establish_stock_source_completeness() {
    let mut r = request();
    r.schema_version = 1;
    r.target_basis = TargetBasis::PublishedFund;
    r.book.fund_coverage.clear();
    let p = project(&r).unwrap();
    assert_eq!(p.actual_coverage.legacy_unclassified_usd, usd(100));
    assert_eq!(p.actual_coverage.outside_published_stock_basis_usd, usd(0));
    assert!(
        p.actual_coverage
            .legacy_unverified_symbols
            .contains(&r.target_fund)
    );
    assert!(!p.complete_published_stock_coverage);
    conserved(&p);
}

#[test]
fn estimates_are_explicit_even_with_zero_unmapped_dollars() {
    let mut r = request();
    r.book.estimated_identity_symbols.insert(Symbol::new("VT"));
    let p = project(&r).unwrap();
    assert_eq!(p.target_coverage.noncompany_usd(), usd(0));
    assert!(
        p.target_coverage
            .estimated_identity_symbols
            .contains(&r.target_fund)
    );
    assert!(!p.complete_published_stock_coverage);
    conserved(&p);
}

/// A held fund that is 90% stocks, 8% reserves and 2% derivatives, against a
/// stock-only target of the same fund.
fn held_with_limit(limit: Option<&str>) -> ProjectionRequest {
    let mut r = request();
    r.max_ignored_fund_weight = limit.map(|text| text.parse().unwrap());
    r
}

#[test]
fn held_fund_is_unscaled_without_an_explicit_limit_and_differs_from_its_own_target() {
    let p = project(&held_with_limit(None)).unwrap();
    // Holding only the benchmark still shows drift: the documented artifact.
    assert_eq!(p.companies["A"].actual_usd, usd(600));
    assert_eq!(
        p.companies["A"].drift_usd.amount().round_dp(2),
        "-66.67".parse().unwrap()
    );
    assert_eq!(
        p.actual_coverage.outside_published_stock_basis_usd,
        usd(100)
    );
    assert!(p.actual_coverage.normalized_funds.is_empty());
    assert!(!p.complete_coverage);
    // The new field is absent from serialized output unless a rescale happened.
    let text = serde_json::to_string(&p).unwrap();
    assert!(!text.contains("normalized_funds"));
    assert!(
        !serde_json::to_string(&held_with_limit(None))
            .unwrap()
            .contains("max_ignored_fund")
    );
    conserved(&p);
}

#[test]
fn within_the_limit_a_held_fund_matches_its_own_stock_only_target_and_the_rescale_is_logged() {
    let p = project(&held_with_limit(Some("0.1"))).unwrap();
    for company in ["A", "B"] {
        assert_eq!(
            p.companies[company].actual_usd,
            p.companies[company].target_usd
        );
        assert_eq!(p.companies[company].drift_usd, usd(0));
    }
    assert_eq!(p.actual_coverage.outside_published_stock_basis_usd, usd(0));
    assert!(p.actual_coverage.reported_nonstock_symbols.is_empty());
    assert!(p.complete_coverage);
    let logged = &p.actual_coverage.normalized_funds[&Symbol::new("VT")];
    assert_eq!(logged.published_stock_weight, Decimal::new(9, 1));
    assert_eq!(logged.ignored_weight, Decimal::new(1, 1));
    assert_eq!(logged.ignored_usd, usd(100));
    assert_eq!(logged.nonstock_rows, 3);
    // The instrument sleeve still counts every marked dollar of the fund.
    assert_eq!(p.equity.actual_usd, usd(1000));
    conserved(&p);
}

#[test]
fn a_fund_above_the_limit_or_with_financing_is_never_rescaled() {
    let above = project(&held_with_limit(Some("0.09"))).unwrap();
    assert_eq!(above.companies["A"].actual_usd, usd(600));
    assert!(above.actual_coverage.normalized_funds.is_empty());
    assert!(!above.complete_coverage);
    // Offsetting rows: full published stock weight, +2% derivatives, -2% financing.
    let mut r = held_with_limit(Some("0.1"));
    r.book
        .funds
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .insert("A".into(), Decimal::new(7, 1).try_into().unwrap());
    let facts = r.book.fund_coverage.get_mut(&Symbol::new("VT")).unwrap();
    facts.published_equity_weight = Decimal::ONE.try_into().unwrap();
    facts
        .reported_categories
        .get_mut("short_term_reserves")
        .unwrap()
        .reported_weight = Decimal::new(-2, 2);
    let financed = project(&r).unwrap();
    assert!(financed.actual_coverage.normalized_funds.is_empty());
    assert!(
        financed
            .actual_coverage
            .reported_nonstock_symbols
            .contains(&Symbol::new("VT"))
    );
    assert!(!financed.complete_coverage);
    // The gross reported weight counts even when the stock total hides it.
    let mut gross = held_with_limit(Some("0.03"));
    let facts = gross
        .book
        .fund_coverage
        .get_mut(&Symbol::new("VT"))
        .unwrap();
    facts.published_equity_weight = Decimal::new(98, 2).try_into().unwrap();
    assert!(
        project(&gross)
            .unwrap()
            .actual_coverage
            .normalized_funds
            .is_empty()
    );
}

/// The held fund of `held_with_limit` with its non-stock rows replaced by
/// invented provider categories: name, weight, rows, rows without a weight.
fn with_categories(limit: &str, categories: &[(&str, &str, u64, u64)]) -> ProjectionRequest {
    let mut r = held_with_limit(Some(limit));
    let facts = r.book.fund_coverage.get_mut(&Symbol::new("VT")).unwrap();
    facts.reported_categories = categories
        .iter()
        .map(|(name, weight, rows, unweighted)| {
            let category =
                json!({"reported_weight":weight, "rows":rows, "unweighted_rows":unweighted});
            (name.to_string(), serde_json::from_value(category).unwrap())
        })
        .collect();
    r
}

fn rescaled(r: &ProjectionRequest) -> Option<(Decimal, u64)> {
    let p = project(r).unwrap();
    conserved(&p);
    p.actual_coverage
        .normalized_funds
        .get(&Symbol::new("VT"))
        .map(|fund| (fund.ignored_weight, fund.nonstock_rows))
}

#[test]
fn a_cash_payable_covered_by_the_funds_cash_equivalents_is_one_net_category() {
    // 90% stocks; cash -2%, money market +11%, collateral +1%: net +10%.
    let covered = [
        ("provider:Cash", "-0.02", 4, 0),
        ("provider:Money Market", "0.11", 1, 0),
        ("provider:Cash Collateral and Margins", "0.01", 1, 0),
        ("provider:Futures", "0", 1, 0),
    ];
    let r = with_categories("0.1", &covered);
    assert_eq!(rescaled(&r), Some((Decimal::new(1, 1), 7)));
    let p = project(&r).unwrap();
    assert!(p.complete_coverage);
    assert_eq!(p.companies["A"].drift_usd, usd(0));
    // The net counts when it exceeds the complement of the stock weight.
    let larger = [
        ("provider:Cash", "-0.02", 4, 0),
        ("provider:Money Market", "0.14", 1, 0),
    ];
    assert_eq!(rescaled(&with_categories("0.1", &larger)), None);
    assert_eq!(
        rescaled(&with_categories("0.12", &larger)),
        Some((Decimal::new(12, 2), 5))
    );
    // Another category still counts in full beside the net cash.
    let beside = [
        ("provider:Cash", "-0.02", 4, 0),
        ("provider:Money Market", "0.08", 1, 0),
        ("provider:Futures", "0.06", 1, 0),
    ];
    assert_eq!(rescaled(&with_categories("0.1", &beside)), None);
    assert_eq!(
        rescaled(&with_categories("0.12", &beside)),
        Some((Decimal::new(12, 2), 6))
    );
}

#[test]
fn a_net_cash_payable_or_any_other_negative_category_is_still_financing() {
    // Cash-like rows negative in total.
    let net_payable = [
        ("provider:Cash", "-0.05", 4, 0),
        ("provider:Money Market", "0.03", 1, 0),
    ];
    assert_eq!(rescaled(&with_categories("0.5", &net_payable)), None);
    // A negative category outside the cash-like ones is not offset by cash.
    let short_future = [
        ("provider:Cash", "0.02", 4, 0),
        ("provider:Money Market", "0.09", 1, 0),
        ("provider:Futures", "-0.01", 1, 0),
    ];
    assert_eq!(rescaled(&with_categories("0.5", &short_future)), None);
    // Categories that can hold derivatives are never netted with cash.
    let mixed = [
        (
            "provider:Cash and/or Derivatives or unclassified",
            "-0.02",
            2,
            0,
        ),
        ("provider:Money Market", "0.12", 1, 0),
    ];
    assert_eq!(rescaled(&with_categories("0.5", &mixed)), None);
    // A payable beside a cash-like row with no weight has no established net.
    let weightless = [
        ("provider:Cash", "-0.02", 4, 1),
        ("provider:Money Market", "0.12", 1, 0),
    ];
    assert_eq!(rescaled(&with_categories("0.5", &weightless)), None);
    let unpaid = [
        ("provider:Cash", "0.02", 4, 1),
        ("provider:Money Market", "0.08", 1, 0),
    ];
    assert_eq!(
        rescaled(&with_categories("0.5", &unpaid)),
        Some((Decimal::new(1, 1), 5))
    );
}

#[test]
fn zero_weight_derivative_rows_pass_only_under_an_explicit_limit_and_are_logged() {
    let mut r = held_with_limit(Some("0"));
    r.book
        .funds
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .insert("A".into(), Decimal::new(7, 1).try_into().unwrap());
    let facts = r.book.fund_coverage.get_mut(&Symbol::new("VT")).unwrap();
    facts.published_equity_weight = Decimal::ONE.try_into().unwrap();
    for category in facts.reported_categories.values_mut() {
        category.reported_weight = Decimal::ZERO;
    }
    let p = project(&r).unwrap();
    assert!(p.complete_coverage);
    let logged = &p.actual_coverage.normalized_funds[&Symbol::new("VT")];
    assert_eq!(
        (logged.ignored_weight, logged.nonstock_rows),
        (Decimal::ZERO, 3)
    );
    r.max_ignored_fund_weight = None;
    assert!(!project(&r).unwrap().complete_coverage);
    r.max_ignored_fund_weight = Some(Decimal::ONE);
    assert!(project(&r).is_err());
}

#[test]
fn weightless_stock_rows_block_until_the_same_explicit_limit_bounds_them() {
    let mut r = request();
    r.book
        .fund_coverage
        .get_mut(&Symbol::new("VT"))
        .unwrap()
        .unweighted_equity_rows = 38;
    let strict = project(&r).unwrap();
    let vt = Symbol::new("VT");
    assert!(
        strict
            .actual_coverage
            .unweighted_stock_symbols
            .contains(&vt)
    );
    assert!(
        strict
            .target_coverage
            .unweighted_stock_symbols
            .contains(&vt)
    );
    assert!(!strict.complete_published_stock_coverage);
    // Above the fund's ignorable share nothing changes.
    r.max_ignored_fund_weight = Some(Decimal::new(5, 2));
    assert!(!project(&r).unwrap().complete_published_stock_coverage);
    // Within it, the rows are tolerated on both sides and counted in the log.
    r.max_ignored_fund_weight = Some(Decimal::new(1, 1));
    let p = project(&r).unwrap();
    assert!(p.actual_coverage.unweighted_stock_symbols.is_empty());
    assert!(p.target_coverage.unweighted_stock_symbols.is_empty());
    assert!(p.complete_coverage);
    assert_eq!(
        p.actual_coverage.normalized_funds[&vt].unweighted_stock_rows,
        38
    );
    let target = &p.target_coverage.normalized_funds[&vt];
    assert_eq!(
        (target.unweighted_stock_rows, target.ignored_usd),
        (38, usd(0))
    );
    // A whole-fund target is not normalized, so its gaps stay flagged.
    r.target_basis = TargetBasis::PublishedFund;
    let whole = project(&r).unwrap();
    assert!(whole.target_coverage.unweighted_stock_symbols.contains(&vt));
    assert!(whole.target_coverage.normalized_funds.is_empty());
    conserved(&p);
}
