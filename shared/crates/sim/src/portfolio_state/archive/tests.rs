use super::*;
use cashflow::{TaxJurisdiction, TaxYear};
use domain::{currency::Currency, time::Date};

fn roundtrip(p: &PortfolioState) -> PortfolioState {
    let bytes = serde_json::to_vec(&p.archive().unwrap()).unwrap();
    let saved: Archive = serde_json::from_slice(&bytes).unwrap();
    let restored = saved.restore(p.original_acquisition_history()).unwrap();
    assert_eq!(&restored, p);
    assert_eq!(
        serde_json::to_vec(&restored.archive().unwrap()).unwrap(),
        bytes
    );
    restored
}

#[test]
fn restoration_preserves_nominal_debt_cash_access_and_later_payment() {
    let mut p = PortfolioState::new(1000., 0.6);
    let account = *p.accounts.keys().next().unwrap();
    p.accounts.get_mut(&account).unwrap().account_type = AccountType::RothIra;
    p.set_funding_policy(funding::FundingPolicy::Continuation {
        dates: std::sync::Arc::new([(account, Date::from_ymd(2030, 1, 1).unwrap())].into()),
        as_of: Date::from_ymd(2026, 1, 1).unwrap(),
    });
    p.install_cash_buffer(50., CurrencyFacet::Usd);
    p.grow_with_nominal_contracts(0., 0., 0.25, &BTreeMap::new());
    p.carry_unpaid_tax(crate::action::TaxObligation {
        year: TaxYear(2026),
        jurisdiction: TaxJurisdiction::Us,
        amount: Currency::from_f64(80.),
    });
    assert!(!p.can_fund(&account));
    let mut restored = roundtrip(&p);
    assert!(!restored.can_fund(&account));
    assert_eq!(
        restored
            .unpaid_nominal_tax_for_year(TaxYear(2026))
            .to_f64_lossy(),
        100.
    );
    for state in [&mut p, &mut restored] {
        state.grow_with_nominal_contracts(0., 0., -0.2, &BTreeMap::new());
        state.advance_funding_date(Date::from_ymd(2030, 1, 1).unwrap());
        assert!(state.can_fund(&account));
    }
    assert_eq!(
        restored.take_unpaid_tax_for_payment(),
        p.take_unpaid_tax_for_payment()
    );
    assert_eq!(restored, p);
    assert!(restored.take_unpaid_tax_for_payment().is_empty());
}

#[test]
fn original_history_must_be_explicitly_rebound_and_accounts_cannot_duplicate() {
    let mut p = PortfolioState::new(100., 0.5);
    p.install_original_acquisition_history(AcquisitionHistory::default())
        .unwrap();
    let saved = p.archive().unwrap();
    assert!(saved.restore(None).is_err());
    roundtrip(&p);
    let mut value = serde_json::to_value(saved).unwrap();
    let accounts = value["accounts"].as_array_mut().unwrap();
    accounts.push(accounts[0].clone());
    let saved: Archive = serde_json::from_value(value).unwrap();
    assert!(saved.restore(p.original_acquisition_history()).is_err());
}

#[test]
fn malformed_portfolio_values_cannot_restore() {
    let p = PortfolioState::new(100., 0.5);
    let value = serde_json::to_value(p.archive().unwrap()).unwrap();
    for (pointer, replacement) in [
        ("/schema_version", serde_json::json!(2)),
        ("/basis_price_level", serde_json::json!(0.)),
        ("/stock_fraction", serde_json::json!(1.1)),
        ("/accounts/0/1/equity/value", serde_json::json!(-1.)),
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        let saved: Archive = serde_json::from_value(changed).unwrap();
        assert!(saved.restore(None).is_err(), "accepted {pointer}");
    }
    assert_eq!(serde_json::to_value(p.archive().unwrap()).unwrap(), value);
}

#[test]
fn missing_legacy_fund_history_stays_unknown_and_invalid_history_cannot_restore() {
    let p = PortfolioState::new(100., 0.5);
    let mut value = serde_json::to_value(p.archive().unwrap()).unwrap();
    for sleeve in ["equity", "bond"] {
        for lot in value["accounts"][0][1][sleeve]["lots"]
            .as_array_mut()
            .unwrap()
        {
            lot.as_object_mut().unwrap().remove("fund_history");
        }
    }
    let saved: Archive = serde_json::from_value(value.clone()).unwrap();
    assert_eq!(saved.restore(None).unwrap(), p);
    let mut history =
        tax::us::fund_loss::CashCapitalHistory::new(Date::from_ymd(2026, 1, 1).unwrap());
    history.capital_per_unit = -1.;
    value["accounts"][0][1]["bond"]["lots"][0]["fund_history"] =
        serde_json::to_value(history).unwrap();
    let saved: Archive = serde_json::from_value(value).unwrap();
    assert_eq!(
        saved.restore(None).unwrap_err(),
        "invalid archived runtime lot"
    );
}

#[test]
fn settled_housing_and_unpaid_costs_survive_portfolio_restoration() {
    use crate::housing_accounting::{Book, HomeChoice, World};
    use crate::mortgage::{Mortgage, RateConvention};
    let world = World {
        cad_to_usd: 0.75,
        house_return: 0.,
        government_annual_rate: 0.,
    };
    let choice = HomeChoice {
        key: "family".into(),
        price_cad: 100_000.,
        carrying_cad: 100.,
        closing_cad: 2_000.,
        selling_fraction: 0.05,
        service_cad: 500.,
        rate_spread: 0.,
        mortgage: Mortgage::new(
            Currency::from_f64(80_000.),
            200,
            100,
            RateConvention::Monthly,
            Date::from_ymd(2026, 1, 1).unwrap(),
        ),
    };
    let (book, receipt) = Book::default()
        .prepare(0, world, Some(choice.clone()))
        .settle(16_575.);
    let mut p = PortfolioState::new(33_425., 0.6);
    p.housing_book = Some(book);
    p.housing_receipt = Some(receipt);
    p.set_housing_position(HousingPosition {
        home_value_cad: 100_000.,
        mortgage_balance_cad: 80_000.,
    });
    let mut restored = roundtrip(&p);
    for state in [&mut p, &mut restored] {
        let quote = state
            .housing_book
            .as_ref()
            .unwrap()
            .prepare(1, world, Some(choice.clone()));
        let (book, receipt) = quote.settle(0.);
        state.housing_book = Some(book);
        state.housing_receipt = Some(receipt);
    }
    assert_eq!(restored, p);
    roundtrip(&restored);
}

/// A checkpoint keeps the turn's unpaid spending, as it keeps unpaid
/// premiums. An older checkpoint without it reads as nothing unpaid, and a
/// negative amount cannot restore.
#[test]
fn unpaid_spending_survives_restoration() {
    let mut p = PortfolioState::new(100., 0.5);
    p.unpaid_spending = 250.;
    let restored = roundtrip(&p);
    assert_eq!(restored.unpaid_spending_usd(), 250.);

    let mut value = serde_json::to_value(p.archive().unwrap()).unwrap();
    value.as_object_mut().unwrap().remove("unpaid_spending");
    let saved: Archive = serde_json::from_value(value.clone()).unwrap();
    assert_eq!(saved.restore(None).unwrap().unpaid_spending_usd(), 0.);

    value["unpaid_spending"] = serde_json::json!(-1.);
    let saved: Archive = serde_json::from_value(value).unwrap();
    assert!(saved.restore(None).is_err());
}
