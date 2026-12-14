//! Account routes into an already joined historical deck. No draws, forecasts,
//! tax brackets or cash ledger are implemented here. Every observation must be
//! from this turn; absence must not fall back to a generic stock/bond return.
use crate::{
    PortfolioState,
    dated_market::{DatedMarket, DeckReceipt, FundLeg},
    view::MarketView,
};
use domain::{
    AccountType, currency::CurrencyFacet, id::AccountId, symbol::Symbol, time::Timestamp,
};
use serde::Serialize;
use std::collections::BTreeMap;

/// Whether an un-routed market bond sleeve may use the core safe-asset model.
/// Strict coverage is checked against the live book before each growth step,
/// not just the accounts that happened to hold bonds at admission.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BondCoverage {
    #[default]
    AllowBaseFallback,
    RequireNamed,
}
impl BondCoverage {
    pub fn allows_fallback(&self) -> bool {
        *self == Self::AllowBaseFallback
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IncomeKind {
    Interest,
    OrdinaryDividendUs,
    CapitalGainDistributionUs,
}
impl IncomeKind {
    pub fn facet(self) -> cashflow::TaxFacet {
        match self {
            Self::Interest => cashflow::TaxFacet::OrdinaryInterest,
            Self::OrdinaryDividendUs => cashflow::TaxFacet::OrdinaryDividendUS,
            Self::CapitalGainDistributionUs => cashflow::TaxFacet::CapitalGainDistributionUS,
        }
    }
}

/// An explicit tax contract for the secondary cash column, not a claim that a
/// provider's generic "capital gains" series has been tax-reconciled. Short-term
/// fund gains belong in ordinary distributions under this contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CapitalDistributionTax {
    UsRicLongTermCaForeignIncome,
}
impl CapitalDistributionTax {
    pub fn income_kind(self) -> IncomeKind {
        match self {
            Self::UsRicLongTermCaForeignIncome => IncomeKind::CapitalGainDistributionUs,
        }
    }
}

#[derive(Clone, Debug, Serialize, serde::Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Route {
    /// Bond sleeve only. Its equity sleeve still uses the core equity model.
    BondFund {
        fund: String,
        income: IncomeKind,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        capital_distributions: Option<CapitalDistributionTax>,
    },
    /// Entire account is one reinvesting fund, e.g. AOA. Only supported inside
    /// a recognized deferred wrapper. Its saved look-through allocation stays
    /// intact; this does not claim separate tradable stock and bond products.
    ReinvestingFund { fund: String },
    /// Bond sleeve inside a recognized deferred wrapper. Income stays in the
    /// fund; equities retain their own market return and remain rebalanceable.
    ReinvestingBondFund { fund: String },
}

#[derive(Clone, Debug, Serialize)]
struct BoundRoute {
    route: Route,
    leg: FundLeg,
    has_capital_distributions: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct AccountMarkets {
    deck: DeckReceipt,
    routes: BTreeMap<AccountId, BoundRoute>,
    #[serde(skip_serializing_if = "BondCoverage::allows_fallback")]
    bond_coverage: BondCoverage,
}

#[derive(Clone, Copy, Debug)]
pub enum Observation {
    Bond {
        real_return: f64,
        cash_fraction: f64,
        income: IncomeKind,
        /// Portion of cash_fraction attributable to capital distributions.
        capital_fraction: f64,
        capital_distributions: Option<CapitalDistributionTax>,
    },
    Reinvesting {
        real_return: f64,
        cash_fraction: f64,
    },
    ReinvestingBond {
        real_return: f64,
        cash_fraction: f64,
    },
}
impl Observation {
    pub fn real_return(self) -> f64 {
        match self {
            Self::Bond { real_return, .. }
            | Self::Reinvesting { real_return, .. }
            | Self::ReinvestingBond { real_return, .. } => real_return,
        }
    }
    pub fn cash_fraction(self) -> f64 {
        match self {
            Self::Bond { cash_fraction, .. }
            | Self::Reinvesting { cash_fraction, .. }
            | Self::ReinvestingBond { cash_fraction, .. } => cash_fraction,
        }
    }
    pub fn valid(self) -> bool {
        self.real_return().is_finite()
            && self.real_return() > -1.
            && self.cash_fraction().is_finite()
            && (0. ..1.).contains(&self.cash_fraction())
            && match self {
                Self::Bond {
                    capital_fraction, ..
                } => {
                    capital_fraction.is_finite()
                        && capital_fraction >= 0.
                        && capital_fraction <= self.cash_fraction()
                }
                Self::Reinvesting { .. } | Self::ReinvestingBond { .. } => true,
            }
    }
    pub fn whole_account(self) -> bool {
        matches!(self, Self::Reinvesting { .. })
    }
    pub fn requires_deferred(self) -> bool {
        matches!(
            self,
            Self::Reinvesting { .. } | Self::ReinvestingBond { .. }
        )
    }
}

/// The accounts whose synthetic sleeves stand for their own named fund or
/// credited contract rather than for the model's, as a plan routes them: a
/// credited contract or a whole-account fund stands for the whole account, a
/// bond fund for the bond sleeve. Matching without a pooled book reads them
/// from the opening (`PortfolioState::bind_fund_routes`); each month's growth
/// binds them again.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FundRoutes(BTreeMap<AccountId, crate::portfolio_state::wash_sale::OwnMarket>);

impl FundRoutes {
    /// A plan's routes: its credited contracts and its accounts' fund routes.
    pub fn of_plan(
        credited: impl IntoIterator<Item = AccountId>,
        markets: Option<&AccountMarkets>,
    ) -> Self {
        Self::new(
            credited,
            markets.into_iter().flat_map(|m| {
                m.routes
                    .iter()
                    .map(|(id, bound)| (*id, matches!(bound.route, Route::ReinvestingFund { .. })))
            }),
        )
    }

    /// The accounts `credited`, and those `routed` to a fund, each with
    /// whether the fund is the whole account.
    pub(crate) fn new(
        credited: impl IntoIterator<Item = AccountId>,
        routed: impl IntoIterator<Item = (AccountId, bool)>,
    ) -> Self {
        use crate::portfolio_state::wash_sale::OwnMarket;
        Self(
            credited
                .into_iter()
                .map(|id| (id, OwnMarket::Account))
                .chain(routed.into_iter().map(|(id, whole)| {
                    (
                        id,
                        if whole {
                            OwnMarket::Account
                        } else {
                            OwnMarket::Bonds
                        },
                    )
                }))
                .collect(),
        )
    }

    pub(crate) fn own_markets(
        &self,
    ) -> impl Iterator<Item = (AccountId, crate::portfolio_state::wash_sale::OwnMarket)> + '_ {
        self.0.iter().map(|(id, own)| (*id, *own))
    }
}

impl AccountMarkets {
    /// Opening trades must not bypass RIC loss character by disposing of a
    /// young lot before the first sampled distribution identifies its fund.
    /// Older/already-LT lots need no historical payout amount for this rule.
    pub fn validate_opening_fund_history(
        &self,
        book: &PortfolioState,
        at: domain::time::Date,
    ) -> Result<(), &'static str> {
        for (id, route) in &self.routes {
            if !matches!(
                route.route,
                Route::BondFund {
                    capital_distributions: Some(_),
                    ..
                }
            ) {
                continue;
            }
            let account = book.account(id).ok_or("opening fund account is missing")?;
            if !crate::foreign_dividend::account_tax(account.account_type)
                .is_some_and(crate::foreign_dividend::AccountDividendTax::taxed)
            {
                continue;
            }
            for lot in account.bond.lots.iter().filter(|lot| lot.quantity > 0.) {
                validate_opening_lot(lot, at)?;
            }
        }
        Ok(())
    }
    pub fn independent_accounts(&self) -> impl Iterator<Item = AccountId> + '_ {
        self.routes
            .iter()
            .filter(|(_, r)| matches!(r.route, Route::ReinvestingFund { .. }))
            .map(|(id, _)| *id)
    }
    /// Cash tax character is an explicit admission assumption, never inferred
    /// from total return. This library constructor does not make an unvalidated
    /// research deck recommendation-authoritative.
    pub fn new(
        deck: &DatedMarket,
        routes: BTreeMap<AccountId, Route>,
    ) -> Result<Self, &'static str> {
        if routes.is_empty() {
            return Err("account market routes are empty");
        }
        let routes = routes
            .into_iter()
            .map(|(id, route)| {
                let fund = match &route {
                    Route::BondFund { fund, .. }
                    | Route::ReinvestingFund { fund }
                    | Route::ReinvestingBondFund { fund } => fund,
                };
                let leg = deck
                    .funds()
                    .iter()
                    .find(|leg| leg.return_column == format!("FUND_{fund}_RETURN"))
                    .ok_or("account fund is absent from the shared dated deck")?
                    .clone();
                if let Route::BondFund { income, capital_distributions, .. } = &route {
                    if leg.cash_columns.is_empty() {
                        return Err("total-return-only funds require a deferred reinvesting route");
                    }
                    if *income == IncomeKind::CapitalGainDistributionUs {
                        return Err("capital distributions need the separate capital cash column");
                    }
                    if capital_distributions.is_some()
                        && (!matches!(leg.history_kind, "observed_fund" | "observed_fund_with_treasury_income_prefix")
                            || *income != IncomeKind::OrdinaryDividendUs)
                    {
                        return Err("US RIC capital distributions require an observed US dividend fund");
                    }
                }
                match (&route, leg.history_kind) {
                    (
                        Route::BondFund {
                            income: IncomeKind::Interest,
                            ..
                        },
                        "observed_fund" | "monthly_net_income_treasury_fund_proxy" | "observed_fund_with_treasury_income_prefix",
                    ) => return Err("a fund distribution is not direct bond interest"),
                    (
                        Route::BondFund {
                            income: IncomeKind::OrdinaryDividendUs,
                            ..
                        },
                        "rolling_treasury_ladder_proxy",
                    ) => {
                        return Err(
                            "a direct Treasury ladder does not certify fund dividend tax character",
                        );
                    }
                    _ => {}
                }
                let has_capital_distributions = leg.cash_columns.iter().skip(1).any(|name| deck.columns().iter().any(|c| {
                    matches!(c, crate::Column::Sampled { symbol, series } if symbol.as_str() == name && series.iter().any(|v| v.value() != rust_decimal::Decimal::ZERO))
                }));
                Ok((id, BoundRoute { route, leg, has_capital_distributions }))
            })
            .collect::<Result<_, &str>>()?;
        Ok(Self {
            deck: deck.receipt(),
            routes,
            bond_coverage: BondCoverage::default(),
        })
    }

    pub fn with_bond_coverage(mut self, coverage: BondCoverage) -> Self {
        self.bond_coverage = coverage;
        self
    }

    /// Cover both currently held bonds and explicitly declared future bond
    /// purchases. Cash and insurance balances do not receive market growth;
    /// reservation does not exempt a growing retirement sleeve.
    pub fn uncovered_bonds(
        &self,
        book: &PortfolioState,
        credits: &BTreeMap<AccountId, f64>,
    ) -> Vec<AccountId> {
        book.accounts()
            .filter(|(id, a)| {
                let credited = credits.get(id).is_some_and(|rate| {
                    rate.is_finite()
                        && *rate > -1.
                        && !a.overlay_managed
                        && matches!(
                            a.account_type,
                            AccountType::Ucrp
                                | AccountType::Plan457b
                                | AccountType::Plan401k
                                | AccountType::RothIra
                        )
                });
                (a.bond.value() > 0. || a.purchase_policy.is_some())
                    && !matches!(
                        a.account_type,
                        AccountType::Cash | AccountType::InsuranceCashValue
                    )
                    && !self.routes.contains_key(id)
                    && !credited
            })
            .map(|(id, _)| *id)
            .collect()
    }

    pub fn validate_book(
        &self,
        book: &PortfolioState,
        credits: &BTreeMap<AccountId, f64>,
    ) -> Result<(), &'static str> {
        for (id, route) in &self.routes {
            let a = book
                .account(id)
                .ok_or("fund route names a missing account")?;
            if credits.contains_key(id)
                || a.overlay_managed
                || a.currency != CurrencyFacet::Usd
                || matches!(a.account_type, AccountType::Cash | AccountType::Ucrp)
            {
                return Err(
                    "fund route conflicts with the account currency, overlay or credited contract",
                );
            }
            let tax = crate::foreign_dividend::account_tax(a.account_type)
                .ok_or("unsupported fund account tax wrapper")?;
            if route.has_capital_distributions
                && tax.taxed()
                && !matches!(
                    route.route,
                    Route::BondFund {
                        capital_distributions: Some(_),
                        ..
                    }
                )
            {
                return Err("taxable fund capital distributions require their own tax contract");
            }
            if matches!(
                route.route,
                Route::ReinvestingFund { .. } | Route::ReinvestingBondFund { .. }
            ) && tax != crate::foreign_dividend::AccountDividendTax::Deferred
            {
                return Err("reinvesting funds require a recognized deferred wrapper");
            }
        }
        if self.bond_coverage == BondCoverage::RequireNamed
            && !self.uncovered_bonds(book, credits).is_empty()
        {
            return Err(
                "market bond sleeve lacks a named fund route or supported credited contract",
            );
        }
        Ok(())
    }

    pub fn observe(
        &self,
        market: &MarketView<'_>,
        at: Timestamp,
        book: &PortfolioState,
        credits: &BTreeMap<AccountId, f64>,
    ) -> Result<BTreeMap<AccountId, Observation>, &'static str> {
        self.validate_book(book, credits)?;
        let read = |name: &str| {
            let symbol = Symbol::new(name);
            if market.latest_observed_at(&symbol) != Some(at) {
                return Err("missing current account fund observation");
            }
            market
                .latest_return_f64(&symbol)
                .filter(|v| v.is_finite())
                .ok_or("invalid account fund observation")
        };
        self.routes
            .iter()
            .map(|(id, route)| {
                let real_return = read(&route.leg.return_column)?;
                let cash = route
                    .leg
                    .cash_columns
                    .iter()
                    .map(|n| read(n))
                    .collect::<Result<Vec<_>, _>>()?;
                if cash.iter().any(|x| !(0. ..1.).contains(x)) {
                    return Err("invalid fund cash fraction");
                }
                let cash_fraction = cash.iter().sum();
                let observation = match route.route {
                    Route::BondFund {
                        income,
                        capital_distributions,
                        ..
                    } => Observation::Bond {
                        real_return,
                        cash_fraction,
                        income,
                        capital_fraction: cash.iter().skip(1).sum(),
                        capital_distributions,
                    },
                    Route::ReinvestingFund { .. } => Observation::Reinvesting {
                        real_return,
                        cash_fraction,
                    },
                    Route::ReinvestingBondFund { .. } => Observation::ReinvestingBond {
                        real_return,
                        cash_fraction,
                    },
                };
                if !observation.valid() {
                    return Err("invalid account fund return/cash decomposition");
                }
                Ok((*id, observation))
            })
            .collect()
    }
}

fn validate_opening_lot(
    lot: &crate::portfolio_state::RuntimeLot,
    at: domain::time::Date,
) -> Result<(), &'static str> {
    if crate::realization::is_long_term(lot.acquired_at, at) {
        return Ok(());
    }
    let mut unknown = tax::us::fund_loss::CashCapitalHistory::new(at);
    unknown.record(at, 0.)?;
    let history = lot
        .fund_history
        .as_ref()
        .filter(|h| h.ric_observed)
        .unwrap_or(&unknown);
    history.short_loss_as_long(lot.purchased_at, at, lot.quantity, -1.)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Column;
    use domain::{YearMonth, rate::ReturnRate, time::Date};
    use market::historical::fund_history::FundMonth;

    #[test]
    fn opening_gate_requires_young_fund_history_even_before_the_first_market_row() {
        let book = PortfolioState::new(100., 0.);
        let mut lot = book.accounts().next().unwrap().1.bond.lots[0].clone();
        let at = Date::from_ymd(2026, 10, 12).unwrap();
        let bought = Date::from_ymd(2026, 8, 4).unwrap();
        lot.acquired_at = bought;
        lot.purchased_at = Some(bought);
        assert!(validate_opening_lot(&lot, at).is_err());
        let mut h = tax::us::fund_loss::CashCapitalHistory::new(bought);
        // A fresh metadata object alone is not issuer coverage.
        lot.fund_history = Some(h.clone());
        assert!(validate_opening_lot(&lot, at).is_err());
        h.record(at, 0.).unwrap();
        lot.fund_history = Some(h);
        validate_opening_lot(&lot, at).unwrap();
        lot.purchased_at = None;
        assert!(validate_opening_lot(&lot, at).is_err());
        lot.fund_history = None;
        lot.purchased_at = Some(Date::from_ymd(2026, 1, 1).unwrap());
        lot.acquired_at = lot.purchased_at.unwrap();
        validate_opening_lot(&lot, at).unwrap();
        // Immediate LT inherited/tacked holdings have no remaining ST loss
        // to reclassify, regardless of the six-month cash rule.
        lot.acquired_at = Date::from_ymd(2024, 1, 1).unwrap();
        lot.purchased_at = Some(bought);
        validate_opening_lot(&lot, at).unwrap();
    }

    fn coverage_book(kind: AccountType) -> (PortfolioState, AccountId, AccountId) {
        use domain::{currency::Currency, id::MemberId, tax_attribution::TaxAttribution};
        use portfolio::{
            Account,
            state::{AccountHoldings, Holdings},
        };
        use std::collections::BTreeSet;
        let named = AccountId::from_path_local(0, 1);
        let other = AccountId::from_path_local(0, 2);
        let owner = MemberId::new();
        let holdings = Holdings {
            per_account: [named, other]
                .into_iter()
                .map(|id| {
                    (
                        id,
                        AccountHoldings {
                            cash: Currency::zero(),
                            lots: vec![portfolio::state::Lot {
                                id: domain::id::LotId::new(),
                                symbol: Symbol::new("VT"),
                                quantity: domain::quantity::Quantity::new(
                                    rust_decimal::Decimal::from(10),
                                ),
                                us_basis: Currency::from_f64(1000.),
                                ca_cost: Currency::new(
                                    rust_decimal::Decimal::from(1000)
                                        / domain::currency::REFERENCE_CAD_USD,
                                ),
                                market_unit_price: Currency::from_f64(100.),
                                acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                                purchased_at: None,
                            }],
                        },
                    )
                })
                .collect(),
        };
        let accounts = [(named, AccountType::Taxable), (other, kind)]
            .into_iter()
            .map(|(id, account_type)| {
                (
                    id,
                    Account {
                        id,
                        legal_owners: BTreeSet::from([owner]),
                        tax_attribution: TaxAttribution::SoleOwner(owner),
                        account_type,
                        brokerage: None,
                        opened_at: Date::from_ymd(2026, 1, 1).unwrap(),
                        closed_at: None,
                        currency: CurrencyFacet::Usd,
                    },
                )
            })
            .collect();
        (
            PortfolioState::from_holdings_with_accounts(&holdings, &accounts),
            named,
            other,
        )
    }

    fn strict_routes(named: AccountId) -> AccountMarkets {
        AccountMarkets::new(
            &deck(0.),
            BTreeMap::from([(
                named,
                Route::BondFund {
                    fund: "BOND".into(),
                    income: IncomeKind::OrdinaryDividendUs,
                    capital_distributions: None,
                },
            )]),
        )
        .unwrap()
        .with_bond_coverage(BondCoverage::RequireNamed)
    }

    fn acquire_bonds(book: &mut PortfolioState, id: AccountId) {
        book.apply_rebalance(
            &id,
            100.,
            0.,
            Date::from_ymd(2026, 1, 1).unwrap(),
            0,
            &mut 0,
        );
        assert!(book.account(&id).unwrap().bond.value() > 0.);
    }

    #[test]
    fn strict_coverage_checks_bonds_acquired_after_admission_before_observation() {
        let (mut book, named, other) = coverage_book(AccountType::Taxable);
        let routes = strict_routes(named);
        assert_eq!(book.account(&other).unwrap().bond.value(), 0.);
        acquire_bonds(&mut book, named);
        assert!(routes.validate_book(&book, &BTreeMap::new()).is_ok());
        acquire_bonds(&mut book, other);
        assert_eq!(routes.uncovered_bonds(&book, &BTreeMap::new()), vec![other]);
        let expected = "market bond sleeve lacks a named fund route or supported credited contract";
        assert_eq!(routes.validate_book(&book, &BTreeMap::new()), Err(expected));
        let state = market::MarketState::empty();
        assert_eq!(
            routes
                .observe(
                    &MarketView::new(&state.projection),
                    Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap()),
                    &book,
                    &BTreeMap::new()
                )
                .unwrap_err(),
            expected
        );
        assert!(
            routes
                .with_bond_coverage(BondCoverage::AllowBaseFallback)
                .validate_book(&book, &BTreeMap::new())
                .is_ok()
        );
    }

    #[test]
    fn strict_coverage_rejects_unrouted_declared_future_bonds_before_any_purchase() {
        use crate::portfolio_state::purchases::{Instrument, PurchasePolicy};
        for kind in [AccountType::Taxable, AccountType::RothIra] {
            let (mut book, named, other) = coverage_book(kind);
            let policy = PurchasePolicy {
                equity: [(
                    Symbol::new("VT"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 100.,
                    },
                )]
                .into(),
                bond: [(
                    Symbol::new("VGSH"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 50.,
                    },
                )]
                .into(),
            };
            book.install_purchase_policies(&[(other, policy)].into())
                .unwrap();
            assert_eq!(book.account(&other).unwrap().bond.value(), 0.);
            let before = book.clone();
            let routes = strict_routes(named);
            assert_eq!(routes.uncovered_bonds(&book, &BTreeMap::new()), vec![other]);
            assert!(routes.validate_book(&book, &BTreeMap::new()).is_err());
            assert_eq!(
                book, before,
                "coverage check must not execute future purchases"
            );
            assert!(
                routes
                    .with_bond_coverage(BondCoverage::AllowBaseFallback)
                    .validate_book(&book, &BTreeMap::new())
                    .is_ok()
            );
        }
    }

    #[test]
    fn retained_total_returns_require_deferred_custody_not_a_taxable_income_label() {
        let months: Vec<_> = (1..=2).map(|m| YearMonth::new(2020, m).unwrap()).collect();
        let deck = DatedMarket::new(
            months.clone(),
            vec![Column::Sampled {
                symbol: Symbol::new(crate::inflation::US_CONTRACT),
                series: vec![ReturnRate::zero(); 2],
            }],
        )
        .unwrap()
        .with_reinvested_months(
            "TEST",
            &months
                .into_iter()
                .map(|month| market::historical::fund_history::ReinvestedMonth {
                    month,
                    nominal_total_return: -0.02,
                })
                .collect::<Vec<_>>(),
        )
        .unwrap();
        for kind in [
            AccountType::Plan457b,
            AccountType::RothIra,
            AccountType::Taxable,
            AccountType::Cash,
            AccountType::Ucrp,
        ] {
            let (book, _, id) = coverage_book(kind);
            for route in [
                Route::ReinvestingBondFund {
                    fund: "TEST".into(),
                },
                Route::ReinvestingFund {
                    fund: "TEST".into(),
                },
            ] {
                let whole = matches!(route, Route::ReinvestingFund { .. });
                let routes = AccountMarkets::new(&deck, BTreeMap::from([(id, route)])).unwrap();
                assert_eq!(
                    routes.validate_book(&book, &BTreeMap::new()).is_ok(),
                    matches!(kind, AccountType::Plan457b | AccountType::RothIra)
                );
                assert_eq!(routes.independent_accounts().count(), usize::from(whole));
                assert!(
                    routes
                        .validate_book(&book, &BTreeMap::from([(id, 0.06)]))
                        .is_err()
                );
            }
            assert!(
                AccountMarkets::new(
                    &deck,
                    BTreeMap::from([(
                        id,
                        Route::BondFund {
                            fund: "TEST".into(),
                            income: IncomeKind::OrdinaryDividendUs,
                            capital_distributions: None,
                        }
                    )])
                )
                .is_err()
            );
        }
    }

    #[test]
    fn strict_coverage_distinguishes_nonmarket_and_credited_assets_from_reserved_bonds() {
        for kind in [
            AccountType::Cash,
            AccountType::InsuranceCashValue,
            AccountType::RothIra,
            AccountType::Plan457b,
            AccountType::Ucrp,
            AccountType::Taxable,
        ] {
            let (mut book, named, other) = coverage_book(kind);
            acquire_bonds(&mut book, other);
            book.set_funding_policy(
                crate::portfolio_state::funding::FundingPolicy::UnrestrictedOnly,
            );
            let routes = strict_routes(named);
            let nonmarket = matches!(kind, AccountType::Cash | AccountType::InsuranceCashValue);
            assert_eq!(
                routes.validate_book(&book, &BTreeMap::new()).is_ok(),
                nonmarket,
                "{kind:?}"
            );
            let valid_credit = matches!(
                kind,
                AccountType::RothIra | AccountType::Plan457b | AccountType::Ucrp
            );
            assert_eq!(
                routes
                    .validate_book(&book, &BTreeMap::from([(other, 0.06)]))
                    .is_ok(),
                nonmarket || valid_credit,
                "{kind:?}"
            );
            if valid_credit {
                for invalid in [f64::NAN, -1.] {
                    assert!(
                        routes
                            .validate_book(&book, &BTreeMap::from([(other, invalid)]))
                            .is_err()
                    );
                }
            }
        }
    }
    fn deck(capital: f64) -> DatedMarket {
        let months: Vec<_> = (1..=2).map(|m| YearMonth::new(2020, m).unwrap()).collect();
        DatedMarket::new(
            months.clone(),
            vec![Column::Sampled {
                symbol: Symbol::new(crate::inflation::US_CONTRACT),
                series: vec![ReturnRate::zero(); 2],
            }],
        )
        .unwrap()
        .with_observed_fund(
            "BOND",
            &months
                .into_iter()
                .map(|month| FundMonth {
                    month,
                    nominal_total_return: -0.01,
                    distribution_yield: 0.005,
                    capital_gain_distribution_yield: capital,
                    quoted_price_return: -0.015 - capital,
                })
                .collect::<Vec<_>>(),
        )
        .unwrap()
    }
    #[test]
    fn source_character_account_and_current_month_must_all_be_supported() {
        let book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        let route = || Route::BondFund {
            fund: "BOND".into(),
            income: IncomeKind::OrdinaryDividendUs,
            capital_distributions: None,
        };
        let deck = deck(0.);
        let routes = AccountMarkets::new(&deck, BTreeMap::from([(id, route())])).unwrap();
        assert!(routes.validate_book(&book, &BTreeMap::new()).is_ok());
        assert!(
            routes
                .validate_book(&book, &BTreeMap::from([(id, 0.06)]))
                .is_err()
        );
        let whole = AccountMarkets::new(
            &deck,
            BTreeMap::from([(
                id,
                Route::ReinvestingFund {
                    fund: "BOND".into(),
                },
            )]),
        )
        .unwrap();
        assert!(whole.validate_book(&book, &BTreeMap::new()).is_err());
        assert!(
            AccountMarkets::new(
                &deck,
                BTreeMap::from([(
                    id,
                    Route::BondFund {
                        fund: "BOND".into(),
                        income: IncomeKind::Interest,
                        capital_distributions: None,
                    }
                )])
            )
            .is_err()
        );
        assert!(
            AccountMarkets::new(
                &deck,
                BTreeMap::from([(
                    id,
                    Route::ReinvestingFund {
                        fund: "MISSING".into()
                    }
                )])
            )
            .is_err()
        );
        let unknown =
            AccountMarkets::new(&deck, BTreeMap::from([(AccountId::new(), route())])).unwrap();
        assert!(unknown.validate_book(&book, &BTreeMap::new()).is_err());
        let at = Timestamp::from_date(Date::from_ymd(2026, 1, 1).unwrap());
        let mut state = market::MarketState::empty();
        let observe = |state: &market::MarketState| {
            routes.observe(
                &MarketView::new(&state.projection),
                at,
                &book,
                &BTreeMap::new(),
            )
        };
        assert!(observe(&state).is_err());
        for (i, column) in deck.columns().iter().enumerate() {
            let Column::Sampled { symbol, series } = column else {
                unreachable!()
            };
            let stale = Timestamp::from_date(Date::from_ymd(2025, 12, 1).unwrap());
            state.fold(&market::codec::encode(
                &market::MarketEvent::ReturnsObserved {
                    symbol: symbol.clone(),
                    return_: series[0],
                },
                domain::id::EventId::from_path_local(0, i as u64),
                stale,
                stale,
                events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
                    "route-test".into(),
                ))),
            ));
        }
        assert!(
            observe(&state).is_err(),
            "stale nonzero cash is not a current observation"
        );
        for (i, column) in deck.columns().iter().enumerate() {
            let Column::Sampled { symbol, series } = column else {
                unreachable!()
            };
            state.fold(&market::codec::encode(
                &market::MarketEvent::ReturnsObserved {
                    symbol: symbol.clone(),
                    return_: series[0],
                },
                domain::id::EventId::from_path_local(1, i as u64),
                at,
                at,
                events::Actor::System(events::SystemActor::Sampler(events::SamplerId(
                    "route-test".into(),
                ))),
            ));
        }
        let observed = observe(&state).unwrap()[&id];
        assert!((observed.real_return() + 0.01).abs() < 1e-12);
        assert!((observed.cash_fraction() - 0.005 / 0.99).abs() < 1e-12);
    }
    #[test]
    fn explicit_capital_contract_admits_only_the_declared_cash_character() {
        let book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        let deck = deck(0.01);
        let routes = AccountMarkets::new(
            &deck,
            BTreeMap::from([(
                id,
                Route::BondFund {
                    fund: "BOND".into(),
                    income: IncomeKind::OrdinaryDividendUs,
                    capital_distributions: Some(
                        CapitalDistributionTax::UsRicLongTermCaForeignIncome,
                    ),
                },
            )]),
        )
        .unwrap();
        assert!(routes.validate_book(&book, &BTreeMap::new()).is_ok());
        for income in [IncomeKind::Interest, IncomeKind::CapitalGainDistributionUs] {
            assert!(
                AccountMarkets::new(
                    &deck,
                    BTreeMap::from([(
                        id,
                        Route::BondFund {
                            fund: "BOND".into(),
                            income,
                            capital_distributions: Some(
                                CapitalDistributionTax::UsRicLongTermCaForeignIncome
                            ),
                        }
                    )])
                )
                .is_err()
            );
        }
        let old: Route = serde_json::from_str(
            r#"{"kind":"bond_fund","fund":"BOND","income":"ordinary_dividend_us"}"#,
        )
        .unwrap();
        assert!(
            AccountMarkets::new(&deck, BTreeMap::from([(id, old)]))
                .unwrap()
                .validate_book(&book, &BTreeMap::new())
                .is_err()
        );
        assert!(serde_json::from_str::<Route>(r#"{"kind":"bond_fund","fund":"BOND","income":"ordinary_dividend_us","capital_distributions":"guess"}"#).is_err());
    }

    #[test]
    fn unclassified_capital_distributions_fail_admission_before_any_draw() {
        let book = PortfolioState::new(1000., 0.);
        let id = *book.account_ids().next().unwrap();
        let routes = AccountMarkets::new(
            &deck(0.01),
            BTreeMap::from([(
                id,
                Route::BondFund {
                    fund: "BOND".into(),
                    income: IncomeKind::OrdinaryDividendUs,
                    capital_distributions: None,
                },
            )]),
        )
        .unwrap();
        assert!(routes.validate_book(&book, &BTreeMap::new()).is_err());
    }
}
