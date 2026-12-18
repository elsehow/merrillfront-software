use super::*;
use crate::portfolio_state::archive;
use domain::{
    currency::ExchangeRate,
    time::{Date, Timestamp},
};
use tax::us::currency::{BasisMethod, Custody};

fn value<C: domain::currency::CurrencyTag>(n: i64) -> Currency<C> {
    Currency::new(Decimal::from(n))
}
fn date() -> Date {
    Date::from_ymd(2026, 10, 1).unwrap()
}

fn fixture() -> (PortfolioState, AccountId, AccountId, MemberId) {
    let cad = AccountId::new();
    let usd = AccountId::new();
    let owner = MemberId::new();
    let mut state = PortfolioState::new(0., 0.);
    state.accounts.clear();
    for (id, balance, currency) in [
        (cad, 1000., CurrencyFacet::Cad),
        (usd, 100., CurrencyFacet::Usd),
    ] {
        let mut account = RuntimeAccount::from_scalar(balance, 0., AccountType::Cash);
        account.bond.lots.clear();
        account.currency = currency;
        account.cash_growth = CashGrowth::ConstantNominal;
        state.accounts.insert(id, account);
    }
    state.set_cad_to_usd(Some(ExchangeRate::new(
        Decimal::new(8, 1),
        Timestamp::from_date(date()),
    )));
    // Opened from custody: its currency books keep the proved books beside them.
    state.keep_custody_books(BTreeMap::new());
    let usd_book = tax::ca::currency::usd_cash::Book::from_opening(
        [(
            usd,
            tax::ca::currency::usd_cash::Custody {
                owner,
                units: value(100),
            },
        )]
        .into(),
        &[(owner, value(125))].into(),
    )
    .unwrap();
    let cad_book = Book::from_opening(
        BasisMethod::ConsistentProRataBankAccounts,
        [(
            cad,
            Custody {
                owner,
                units: value(1000),
                cost: value(600),
            },
        )]
        .into(),
    )
    .unwrap();
    state
        .install_currency_cash_books(
            Some(usd_book),
            Some(InvestmentCash::section988_investment(cad_book)),
            &[(cad, owner), (usd, owner)].into(),
        )
        .unwrap();
    (state, cad, usd, owner)
}

#[test]
fn opening_identity_binds_cad_cost_and_archive_cannot_drop_its_book() {
    let (state, cad, usd, owner) = fixture();
    let mut opening = crate::opening_sales::PooledOpening {
        fund_history: Default::default(),
        custody: tax::custody::Custody::open(&BTreeMap::new(), &Default::default(), &[]).unwrap(),
        valuation: state.accounting_valuation(),
        purchase_policies: BTreeMap::new(),
        purchase_properties: BTreeMap::new(),
        cash_growth: [
            (cad, CashGrowth::ConstantNominal),
            (usd, CashGrowth::ConstantNominal),
        ]
        .into(),
        usd_cash: state.usd_cash_book().cloned(),
        cad_cash: state.cad_cash_book().cloned(),
        cash_reserve: None,
        acquisition_history: Default::default(),
    };
    let names = tax::custody_identity::Names {
        accounts: [(cad, "cad-bank".into()), (usd, "usd-bank".into())].into(),
        members: [(owner, "owner".into())].into(),
        lots: BTreeMap::new(),
    };
    let before = opening.named_binding_sha256(&names).unwrap();
    let bound = opening.binding_sha256().unwrap();
    opening.cad_cash = Some(InvestmentCash::section988_investment(
        Book::from_opening(
            BasisMethod::ConsistentProRataBankAccounts,
            [(
                cad,
                Custody {
                    owner,
                    units: value(1000),
                    cost: value(650),
                },
            )]
            .into(),
        )
        .unwrap(),
    ));
    assert_ne!(before, opening.named_binding_sha256(&names).unwrap());
    assert_ne!(bound, opening.binding_sha256().unwrap());
    let saved = serde_json::to_value(state.archive().unwrap()).unwrap();
    let mut changed = saved.clone();
    changed["cad_cash_book"] = serde_json::Value::Null;
    let invalid: archive::Archive = serde_json::from_value(changed).unwrap();
    assert!(
        invalid.restore(None).is_err(),
        "accepted omitted cad_cash_book"
    );
}
