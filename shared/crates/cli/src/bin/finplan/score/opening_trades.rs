//! Exact opening brokerage trades, followed by the ordinary household scorer.
//! This module only constructs opening facts; it has no projection or tax formula.
use anyhow::{Context, Result, ensure};
use chrono::Datelike;
use domain::{
    asset_class::AssetClass,
    currency::{Currency, USD},
    id::{AccountId, EventId, LotId},
    quantity::Quantity,
    symbol::Symbol,
    time::{Date, Timestamp},
};
use events::{Actor, EventLog, SystemActor};
use portfolio::{AccountEvent, LotBasis, TradeEvent, build_account_event, build_trade_event};
use rust_decimal::Decimal;
use rust_decimal::prelude::{FromPrimitive, ToPrimitive};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[path = "opening_trades/batch.rs"]
pub(crate) mod batch;
#[cfg(test)]
#[path = "opening_trades/canadian_boundary_tests.rs"]
pub(crate) mod canadian_boundary_tests;
#[path = "opening_trades/cash.rs"]
mod cash;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Request {
    pub schema_version: u32,
    pub account: String,
    pub as_of: chrono::NaiveDate,
    pub source_revision: String,
    pub cash_usd: f64,
    pub cad_per_usd: f64,
    pub lots: Vec<Lot>,
    pub candidates: Vec<Candidate>,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Lot {
    pub symbol: String,
    pub quantity: f64,
    pub value_usd: f64,
    pub basis_usd: f64,
    pub basis_cad: f64,
    pub acquired: chrono::NaiveDate,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Candidate {
    pub id: String,
    pub sales: Vec<Sale>,
    pub buys: Vec<Buy>,
    pub fees_usd: f64,
    /// Hypothetical, non-taxable cash endowment for valuation only; never an order.
    #[serde(default)]
    pub cash_topup_usd: f64,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Sale {
    pub lot: usize,
    pub fraction: f64,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Buy {
    pub symbol: String,
    pub quantity: f64,
    pub value_usd: f64,
}

pub(crate) fn date(d: chrono::NaiveDate) -> Date {
    Date::from_ymd(d.year(), d.month(), d.day()).expect("valid date")
}
fn actor() -> Actor {
    Actor::System(SystemActor::InitialPlanIngest)
}
fn valid_amount(v: f64) -> bool {
    v.is_finite() && v >= 0.0
}

impl Request {
    pub(crate) fn valuation(&self) -> Result<cashflow::accounting::AccountingValuation> {
        cashflow::accounting::AccountingValuation::new(
            Decimal::ONE,
            Decimal::from_f64_retain(1.0 / self.cad_per_usd).context("invalid opening FX")?,
        )
        .context("opening snapshot exchange rate must be positive")
    }

    /// Observe the constructed opening facts, rather than recomputing gains in
    /// an adapter. Security quantities are the reported/finalized share counts.
    pub fn audit(&self, log: &EventLog, account: AccountId) -> Result<serde_json::Value> {
        let holdings = events::project(log, &portfolio::HoldingsProjection, None)?;
        let sources = events::project(log, &portfolio::OpeningLotSourcesProjection, None)?;
        let lots: Vec<_> = holdings.per_account[&account]
            .lots
            .iter()
            .map(|lot| {
                let q = lot.quantity.amount().to_f64().unwrap();
                serde_json::json!({"symbol":lot.symbol.as_str(), "quantity":q,
                "value_usd":q*lot.market_unit_price.amount().to_f64().unwrap(),
                "basis_usd":q*lot.basis.us_per_unit.amount().to_f64().unwrap(),
                "basis_cad":q*lot.basis.ca_per_unit.amount().to_f64().unwrap(),
                "acquired":format!("{:?}",lot.acquired_at),
                "purchased_at":lot.purchased_at,
                "reported_source":sources.get(&(account, lot.id))})
            })
            .collect();
        let realized: Vec<_> = log.iter().filter_map(|e| {
            if let Ok(cashflow::CashflowEvent::IncomeObserved {id, amount, facets, ..}) = cashflow::codec::decode(e) {
                if id.to_string().starts_with("opening-trade-") || id.to_string().starts_with("opening-currency-") {
                    return Some(serde_json::json!({"id":id.to_string(), "tax_facet":format!("{:?}",facets.tax),
                        "currency":format!("{:?}",facets.currency), "amount":amount.amount().to_f64().unwrap()}));
                }
            }
            None
        }).collect();
        let opening_sales: Vec<_> = log
            .iter()
            .filter_map(|env| {
                sim::opening_sales::OpeningSale::decode(env)
                    .ok()
                    .filter(|sale| sale.account == account)
            })
            .collect();
        let opening_purchases: Vec<_> = log
            .iter()
            .filter_map(|env| {
                sim::opening_sales::OpeningPurchase::decode(env)
                    .ok()
                    .filter(|buy| buy.account == account)
            })
            .collect();
        let cash_source = portfolio::broker_cash::openings(log)
            .map_err(anyhow::Error::msg)?
            .into_iter()
            .find(|s| s.investment_account == account);
        let cash_funding: Vec<_> = log
            .iter()
            .filter_map(|env| {
                sim::opening_sales::cash::FundingReceipt::decode(env)
                    .ok()
                    .filter(|r| r.investment_account == account)
            })
            .collect();
        let cash_balance = cash_source
            .as_ref()
            .and_then(|s| holdings.per_account.get(&s.cash_account))
            .map(|held| held.balance.amount().to_string());
        let cash_representation = if cash_source.is_some() {
            "Native USD cash account linked to its source broker report; no security lot"
        } else {
            "SYNTH_BONDS is the existing native cash proxy, not a broker order"
        };
        Ok(
            serde_json::json!({"lots":lots, "realized_income":realized, "opening_sales":opening_sales,
                "opening_purchases": opening_purchases,
            "broker_cash_source":cash_source, "cash_funding":cash_funding, "cash_balance_usd":cash_balance,
            "cash_representation":cash_representation,
            "scope":"Opening accounting facts only; not a household dominance certificate"}),
        )
    }

    pub fn validate(&self, loaded: &plan_loader::LoadedPlan) -> Result<AccountId> {
        ensure!(
            self.schema_version == 2,
            "opening-trade schema 2 with explicit share quantities is required"
        );
        ensure!(
            Some(self.as_of) == loaded.authored.evaluation_date,
            "opening trades require the household evaluation date to match the quote snapshot; reconcile opening-year income and tax prepayments before changing that date"
        );
        ensure!(
            loaded.authored.opening_tax_year.is_some(),
            "opening trades require explicit opening_tax_year facts (including estimates and provenance)"
        );
        ensure!(
            self.source_revision.len() == 64
                && self.source_revision.bytes().all(|c| c.is_ascii_hexdigit()),
            "invalid source revision"
        );
        ensure!(
            valid_amount(self.cash_usd) && self.cad_per_usd.is_finite() && self.cad_per_usd > 0.0,
            "invalid opening cash/FX"
        );
        let specs = loaded
            .authored
            .accounts
            .as_ref()
            .context("opening trades require named accounts")?;
        let index = specs
            .iter()
            .position(|a| a.name == self.account)
            .context("unknown opening-trade account")?;
        ensure!(
            specs[index].lots_file.is_some(),
            "opening trades require a sourced lot book"
        );
        let opened: Vec<_> = loaded
            .compiled
            .log
            .iter()
            .filter_map(|e| match portfolio::codec::account::decode(e) {
                Ok(AccountEvent::Opened {
                    id, account_type, ..
                }) => Some((id, account_type)),
                _ => None,
            })
            .collect();
        let (account, kind) = *opened.get(index).context("compiled account missing")?;
        ensure!(
            matches!(
                kind,
                domain::AccountType::Taxable | domain::AccountType::CaNonRegistered
            ),
            "opening trades support taxable accounts only"
        );
        let holdings = events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)?;
        let source = &holdings.per_account[&account].lots;
        let cash_sources =
            portfolio::broker_cash::openings(&loaded.compiled.log).map_err(anyhow::Error::msg)?;
        let native_cash = cash_sources
            .iter()
            .find(|s| s.investment_account == account);
        // Source conversion preserves security row order and separates cash.
        ensure!(
            source.len()
                == self.lots.len() + usize::from(self.cash_usd > 0.0 && native_cash.is_none()),
            "opening lot count differs from source report"
        );
        let mut cad_source = BTreeMap::<String, f64>::new();
        let mut cad_request = BTreeMap::<String, f64>::new();
        for (i, (input, original)) in self.lots.iter().zip(source).enumerate() {
            ensure!(
                !input.symbol.is_empty()
                    && valid_amount(input.quantity)
                    && input.quantity > 0.0
                    && valid_amount(input.value_usd)
                    && input.value_usd > 0.0
                    && valid_amount(input.basis_usd)
                    && valid_amount(input.basis_cad)
                    && input.acquired <= self.as_of,
                "invalid opening lot {i}"
            );
            let q = original.quantity.amount().to_f64().unwrap();
            ensure!(
                input.symbol == original.symbol.as_str()
                    && (input.quantity - q).abs() < 1e-8
                    && date(input.acquired) == original.acquired_at
                    && (input.basis_usd
                        - q * original.basis.us_per_unit.amount().to_f64().unwrap())
                    .abs()
                        < 0.02,
                "opening lot {i} does not match the sourced symbol, quantity, holding date and US basis"
            );
            *cad_source.entry(input.symbol.clone()).or_default() +=
                q * original.basis.ca_per_unit.amount().to_f64().unwrap();
            *cad_request.entry(input.symbol.clone()).or_default() += input.basis_cad;
        }
        ensure!(
            cad_source
                .iter()
                .all(|(s, v)| (v - cad_request[s]).abs() < 0.05),
            "opening CAD pools differ from household source bases"
        );
        if let Some(cash) = native_cash {
            let native = holdings
                .per_account
                .get(&cash.cash_account)
                .context("source broker cash account is missing")?;
            ensure!(
                cash.opening_at == date(self.as_of)
                    && cash.units.to_f64_lossy() == self.cash_usd
                    && native.balance == cash.units
                    && native.lots.is_empty(),
                "opening cash differs from its native source binding"
            );
        } else if self.cash_usd > 0.0 {
            let cash = source.last().unwrap();
            ensure!(
                cash.symbol.as_str() == "SYNTH_BONDS"
                    && (cash.quantity.amount().to_f64().unwrap() - self.cash_usd).abs() < 0.02,
                "opening cash differs from source report"
            );
        }
        let mut ids = BTreeSet::from(["hold"]);
        // An explicit sourced snapshot may contain no proposed trades. The
        // native hold arm still validates and retains its complete custody.
        for candidate in &self.candidates {
            ensure!(
                !candidate.id.is_empty()
                    && candidate
                        .id
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && ids.insert(candidate.id.as_str()),
                "duplicate, reserved or invalid candidate ID"
            );
            self.fractions(candidate)?;
        }
        Ok(account)
    }

    pub(crate) fn fractions(&self, c: &Candidate) -> Result<BTreeMap<usize, f64>> {
        ensure!(
            self.schema_version == 2
                && self
                    .lots
                    .iter()
                    .all(|lot| valid_amount(lot.quantity) && lot.quantity > 0.0),
            "explicit opening share quantities are required"
        );
        ensure!(valid_amount(c.fees_usd), "invalid fees");
        ensure!(
            valid_amount(c.cash_topup_usd),
            "invalid valuation cash top-up"
        );
        let mut fractions = BTreeMap::new();
        for s in &c.sales {
            ensure!(
                s.lot < self.lots.len()
                    && s.fraction.is_finite()
                    && s.fraction > 0.0
                    && s.fraction <= 1.0
                    && fractions.insert(s.lot, s.fraction).is_none(),
                "invalid or duplicate lot sale"
            );
        }
        ensure!(
            c.buys.iter().all(|b| !b.symbol.is_empty()
                && valid_amount(b.value_usd)
                && b.value_usd > 0.0
                && valid_amount(b.quantity)
                && b.quantity > 0.0),
            "invalid buy"
        );
        let proceeds: f64 = fractions
            .iter()
            .map(|(i, f)| self.lots[*i].value_usd * f)
            .sum();
        ensure!(
            self.cash_usd + proceeds - c.buys.iter().map(|b| b.value_usd).sum::<f64>() - c.fees_usd
                >= -0.005,
            "opening trades overspend cash"
        );
        Ok(fractions)
    }

    pub fn apply(&self, log: &EventLog, account: AccountId, c: &Candidate) -> Result<EventLog> {
        self.apply_accounted(log, account, c, None, &BTreeMap::new(), None)
    }

    /// Offline integration boundary. Preserve the caller's owner-wide source
    /// book, including fully disposed identities, rather than reconstructing it
    /// from the surviving snapshot. The caller installs the returned book before
    /// seeding opening receipts in either shared runner.
    ///
    /// An optional source-bound currency account funds the basket and retains
    /// its reserve. Without it this boundary remains securities-only.
    fn apply_accounted(
        &self,
        log: &EventLog,
        account: AccountId,
        c: &Candidate,
        book: Option<&mut tax::ca::acb_book::Book>,
        properties: &BTreeMap<Symbol, sim::portfolio_state::purchases::PurchaseProperty>,
        cash_input: Option<cash::Funding<'_>>,
    ) -> Result<EventLog> {
        self.apply_accounted_with_funds(log, account, c, book, properties, cash_input, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_accounted_with_funds(
        &self,
        log: &EventLog,
        account: AccountId,
        c: &Candidate,
        book: Option<&mut tax::ca::acb_book::Book>,
        properties: &BTreeMap<Symbol, sim::portfolio_state::purchases::PurchaseProperty>,
        cash_input: Option<cash::Funding<'_>>,
        fund_history: Option<&sim::opening_sales::fund_history::FundHistory>,
    ) -> Result<EventLog> {
        let mut staged_book = book.as_deref().cloned();
        if let Some(book) = &mut staged_book {
            ensure!(
                book.accounting_date().is_none(),
                "opening execution requires the original unaudited source snapshot"
            );
            // Preserve actual opening transactions, including retired lots,
            // before constructing the post-trade holdings view. A no-trade
            // snapshot remains unchanged, including its accounting identity.
            if c.sales.iter().any(|s| s.fraction > 0.) || !c.buys.is_empty() {
                book.begin_accounting_date(date(self.as_of))
                    .map_err(anyhow::Error::msg)?;
            }
        }
        ensure!(
            cash_input.is_some()
                || !portfolio::broker_cash::openings(log)
                    .map_err(anyhow::Error::msg)?
                    .iter()
                    .any(|s| s.investment_account == account),
            "source-bound broker cash requires the currency funding book"
        );
        ensure!(
            !log.iter()
                .any(|env| env.variant.starts_with("OpeningExecution::")),
            "opening trades must be applied to the original snapshot, not an executed candidate"
        );
        let fractions = self.fractions(c)?;
        let holdings = events::project(log, &portfolio::HoldingsProjection, None)?;
        let sources = events::project(log, &portfolio::OpeningLotSourcesProjection, None)?;
        let sourced_lots = &holdings
            .per_account
            .get(&account)
            .context("opening account has no holdings")?
            .lots;
        let at = Timestamp::from_date(date(self.as_of));
        let accounts = events::project(log, &portfolio::AccountProjection, None)?;
        let owner = match accounts[&account].tax_attribution {
            domain::tax_attribution::TaxAttribution::SoleOwner(owner) => owner,
            _ => anyhow::bail!("opening trades require a sole tax owner"),
        };
        let valuation = self.valuation()?;
        ensure!(
            cash_input.is_none() || staged_book.is_some(),
            "currency funding requires security accounting"
        );
        let mut staged_cash = cash_input
            .as_ref()
            .map(|input| {
                cash::Staged::new(
                    input,
                    log,
                    account,
                    self.cash_usd,
                    valuation,
                    &accounts,
                    &holdings,
                )
            })
            .transpose()?;
        if let Some(cash) = &staged_cash {
            ensure!(
                !log.iter()
                    .any(|env| match portfolio::codec::account::decode(env) {
                        Ok(AccountEvent::Withdrew { id, .. }) => id == cash.account(),
                        Ok(AccountEvent::Transferred { from, to, .. }) =>
                            from == cash.account() || to == cash.account(),
                        _ => false,
                    }),
                "opening funding requires a cash snapshot, not unreconciled transfer history"
            );
        }
        if let Some(book) = &staged_book {
            ensure!(
                (self.cash_usd == 0.0 || staged_cash.is_some())
                    && c.cash_topup_usd == 0.0
                    && sourced_lots.len() == self.lots.len()
                    && self
                        .lots
                        .iter()
                        .all(|lot| !lot.symbol.starts_with("SYNTH_"))
                    && c.buys.iter().all(|buy| !buy.symbol.starts_with("SYNTH_")),
                "pooled opening execution requires explicit securities without synthetic cash"
            );
            book.rebase_holdings(&holdings)
                .map_err(anyhow::Error::msg)?;
            for (id, owner) in book.tax_accounts() {
                ensure!(
                    accounts.get(&id).is_some_and(|a| a.tax_attribution
                        == domain::tax_attribution::TaxAttribution::SoleOwner(owner)),
                    "opening book ownership differs from the source log"
                );
            }
            ensure!(
                book.tax_owner(account).map_err(anyhow::Error::msg)? == owner,
                "opening book has the wrong tax owner"
            );
            let bought: BTreeSet<_> = c.buys.iter().map(|b| Symbol::new(&b.symbol)).collect();
            ensure!(
                bought == properties.keys().cloned().collect(),
                "opening purchases need exactly their declared property/unit bindings"
            );
            for (symbol, property) in properties {
                for lot in sourced_lots.iter().filter(|lot| &lot.symbol == symbol) {
                    let (key, scale) = book
                        .property_units(account, lot.id)
                        .map_err(anyhow::Error::msg)?;
                    ensure!(
                        key == property.property && scale == property.shares_per_native_unit,
                        "opening purchase property differs from existing custody"
                    );
                }
            }
            ensure!(
                self.lots
                    .iter()
                    .zip(sourced_lots)
                    .all(|(input, source)| source.quantity.amount().to_f64()
                        == Some(input.quantity)
                        && source.symbol.as_str() == input.symbol
                        && source.acquired_at == date(input.acquired)),
                "pooled opening instructions must preserve exact source custody coordinates"
            );
        }
        let mut result = EventLog::in_memory();
        for e in log.iter() {
            let replace = match portfolio::codec::account::decode(e) {
                // Rebuild the investment snapshot's balance once. Its prior
                // debits include native broker-cash separation; retaining
                // them after replacing contributions would debit cash twice.
                Ok(AccountEvent::Contributed { id, .. } | AccountEvent::Withdrew { id, .. }) => {
                    id == account
                        || staged_cash
                            .as_ref()
                            .is_some_and(|cash| id == cash.account())
                }
                _ => false,
            } || match portfolio::codec::trade::decode(e) {
                Ok(
                    TradeEvent::Buy { account: a, .. }
                    | TradeEvent::Sell { account: a, .. }
                    | TradeEvent::OpeningLotBasis { account: a, .. }
                    | TradeEvent::OpeningLotAcquisition { account: a, .. }
                    | TradeEvent::OpeningLotSource { account: a, .. },
                ) => a == account,
                _ => false,
            };
            if !replace {
                result.append(e.clone())?;
            }
        }
        let mut cash = self.cash_usd - c.fees_usd;
        for (i, lot) in self.lots.iter().enumerate() {
            let f = fractions.get(&i).copied().unwrap_or(0.0);
            if f > 0.0 {
                // Preserve this lot's quoted price and use the native explicit
                // quantity instruction, without converting it to a withdrawal.
                let sleeve = sim::portfolio_state::Sleeve::new(
                    lot.value_usd,
                    vec![sim::portfolio_state::RuntimeLot {
                        fund_history: fund_history
                            .map(|history| {
                                if !history.contains(account, &Symbol::new(&lot.symbol)) {
                                    return Ok(None);
                                }
                                let scale = staged_book
                                    .as_ref()
                                    .context("fund history requires native custody")?
                                    .property_units(account, sourced_lots[i].id)
                                    .map_err(anyhow::Error::msg)?
                                    .1
                                    .to_f64()
                                    .context("invalid fund share conversion")?;
                                history
                                    .for_lot(
                                        account,
                                        &Symbol::new(&lot.symbol),
                                        sourced_lots[i].purchased_at,
                                        date(self.as_of),
                                        scale,
                                    )
                                    .map_err(anyhow::Error::msg)
                            })
                            .transpose()?
                            .flatten(),
                        price_weight: 1.0,
                        id: sourced_lots[i].id,
                        symbol: Symbol::new(&lot.symbol),
                        quantity: lot.quantity,
                        basis: LotBasis {
                            us_per_unit: if staged_book.is_some() {
                                sourced_lots[i]
                                    .basis
                                    .us_per_unit
                                    .amount()
                                    .to_f64()
                                    .context("invalid source US basis")?
                            } else {
                                lot.basis_usd / lot.quantity
                            },
                            ca_per_unit: lot.basis_cad / lot.quantity,
                        },
                        acquired_at: date(lot.acquired),
                        purchased_at: sourced_lots[i].purchased_at,
                        asset_class: AssetClass::classify_symbol(&Symbol::new(&lot.symbol)),
                    }],
                );
                let selected = [sim::realization::LotDecrement {
                    lot_id: sourced_lots[i].id,
                    shares: lot.quantity * f,
                }];
                let realized = if let Some(book) = &mut staged_book {
                    sim::realization::pooled::realize_selected_lots(
                        account,
                        &sleeve,
                        &selected,
                        date(self.as_of),
                        valuation,
                        book,
                    )
                    .map_err(anyhow::Error::msg)?
                    .realization
                } else {
                    sim::realization::realize_selected_lots_at_fx(
                        &sleeve,
                        &selected,
                        date(self.as_of),
                        1.0 / self.cad_per_usd,
                    )
                    .map_err(anyhow::Error::msg)?
                };
                if staged_book.is_some() {
                    let proceeds = realized
                        .sells
                        .iter()
                        .map(|line| line.quantity * line.unit_proceeds)
                        .sum::<f64>();
                    cash += proceeds;
                    if let Some(funding) = &mut staged_cash {
                        funding.receive(proceeds)?;
                    }
                }
                for line in &realized.sells {
                    result.append(
                        sim::opening_sales::OpeningSale {
                            account,
                            owner,
                            line: line.clone(),
                            valuation,
                        }
                        .encode(EventId::new(), at, actor()),
                    )?;
                }
                for line in realized.income {
                    let event = cashflow::CashflowEvent::IncomeObserved {
                        id: format!("opening-trade-{i}-{:?}", line.facet).into(),
                        category: "investment".into(),
                        member: owner,
                        amount: Currency::<USD>::from_f64(line.amount),
                        at: date(self.as_of),
                        facets: cashflow::FacetBag {
                            category: cashflow::CategoryFacet::TaxObservation,
                            path_dependence: cashflow::PathDependenceFacet::Independent,
                            tax: line.facet,
                            social_insurance: Default::default(),
                            currency: sim::realization::gain_currency(line.facet),
                        },
                    };
                    result.append(cashflow::codec::encode_accounted(
                        &event,
                        valuation,
                        EventId::new(),
                        at,
                        at,
                        actor(),
                    ))?;
                }
            }
            let purchased_at = sourced_lots
                .get(i)
                .context("opening lot has no sourced acquisition record")?
                .purchased_at;
            let retained_id = if let Some(book) = &staged_book {
                let source = &sourced_lots[i];
                let remaining = book
                    .native_position(account, source.id)
                    .map_err(anyhow::Error::msg)?
                    .1;
                let source_lot = Lot {
                    symbol: lot.symbol.clone(),
                    quantity: lot.quantity,
                    value_usd: lot.value_usd,
                    basis_usd: source
                        .basis
                        .us_per_unit
                        .amount()
                        .to_f64()
                        .context("invalid source US basis")?
                        * lot.quantity,
                    basis_cad: lot.basis_cad,
                    acquired: lot.acquired,
                };
                seed_lot_with_identity(
                    &mut result,
                    account,
                    &source_lot,
                    1.0 - f,
                    at,
                    purchased_at,
                    Some(RetainedLot {
                        id: source.id,
                        quantity: remaining,
                        us_per_unit: source.basis.us_per_unit,
                    }),
                )?
            } else {
                seed_lot(&mut result, account, lot, 1.0 - f, at, purchased_at)?
            };
            if let (Some((lot_id, _)), Some(source)) =
                (retained_id, sources.get(&(account, sourced_lots[i].id)))
            {
                result.append(build_trade_event(
                    &TradeEvent::OpeningLotSource {
                        account,
                        lot_id,
                        source: source.clone(),
                    },
                    EventId::new(),
                    at,
                    actor(),
                ))?;
            }
            if staged_book.is_none() {
                cash += lot.value_usd * f;
            }
        }
        if let Some(funding) = &mut staged_cash {
            funding.pay(c.fees_usd, true, &mut result, at, "opening-currency-fees")?;
        }
        for (index, b) in c.buys.iter().enumerate() {
            if let Some(funding) = &mut staged_cash {
                funding.pay(
                    b.value_usd,
                    false,
                    &mut result,
                    at,
                    &format!("opening-currency-purchase-{index}"),
                )?;
            }
            let (lot_id, quantity) = seed_lot(
                &mut result,
                account,
                &Lot {
                    symbol: b.symbol.clone(),
                    quantity: b.quantity,
                    value_usd: b.value_usd,
                    basis_usd: b.value_usd,
                    basis_cad: b.value_usd * self.cad_per_usd,
                    acquired: self.as_of,
                },
                1.0,
                at,
                Some(date(self.as_of)),
            )?
            .context("positive opening purchase did not create a lot")?;
            if let Some(book) = &mut staged_book {
                let symbol = Symbol::new(&b.symbol);
                let property = &properties[&symbol];
                sim::realization::pooled::record_acquisition(
                    tax::ca::acb_book::PropertyBinding {
                        account,
                        lot: lot_id,
                        property: property.property.clone(),
                        shares_per_native_unit: property.shares_per_native_unit,
                    },
                    symbol,
                    Quantity::new(
                        Decimal::from_f64(b.quantity).context("invalid purchase quantity")?,
                    ),
                    b.value_usd,
                    valuation,
                    book,
                )
                .map_err(anyhow::Error::msg)?;
            }
            result.append(
                sim::opening_sales::OpeningPurchase {
                    account,
                    lot_id,
                    symbol: Symbol::new(&b.symbol),
                    quantity,
                    valuation: cashflow::accounting::AccountingValuation::new(
                        Decimal::ONE,
                        Decimal::from_f64_retain(1. / self.cad_per_usd).unwrap(),
                    )
                    .expect("validated opening FX"),
                }
                .encode(EventId::new(), at, actor()),
            )?;
            cash -= b.value_usd;
        }
        // Endowments cannot finance the proposed orders: fractions() checked
        // their budget first. They enter afterward for a cash compensation test.
        cash += c.cash_topup_usd;
        if staged_book.is_some() && staged_cash.is_none() {
            ensure!(
                cash == 0.0,
                "pooled opening execution requires zero residual cash; cash custody is not yet admitted"
            );
        }
        if cash > 0.0 && staged_cash.is_none() {
            seed_lot(
                &mut result,
                account,
                &Lot {
                    symbol: "SYNTH_BONDS".into(),
                    quantity: cash,
                    value_usd: cash,
                    basis_usd: cash,
                    basis_cad: cash * self.cad_per_usd,
                    acquired: self.as_of,
                },
                1.0,
                at,
                None,
            )?;
        }
        if let Some(funding) = &mut staged_cash {
            funding.finish(&mut result, at, &accounts)?;
        }
        if let Some(staged) = staged_book {
            let held = events::project(&result, &portfolio::HoldingsProjection, None)?;
            let rebased = staged.rebase_holdings(&held).map_err(anyhow::Error::msg)?;
            // A purchase can change the same owner's pool in other accounts.
            // Publish authoritative pooled display bases throughout the log.
            for (id, _) in staged.tax_accounts() {
                for lot in rebased
                    .per_account
                    .get(&id)
                    .into_iter()
                    .flat_map(|held| &held.lots)
                {
                    if lot.quantity.amount() <= Decimal::ZERO {
                        continue;
                    }
                    result.append(build_trade_event(
                        &TradeEvent::OpeningLotBasis {
                            account: id,
                            lot_id: lot.id,
                            us_per_unit: lot.basis.us_per_unit,
                            ca_per_unit: lot.basis.ca_per_unit,
                            market_unit_price: lot.market_unit_price,
                            provenance: portfolio::events::OpeningBasisProvenance(
                                "Source-bound owner-wide pooled opening execution".into(),
                            ),
                        },
                        EventId::new(),
                        at,
                        actor(),
                    ))?;
                }
            }
            // Commit only after every receipt, retained lot and new acquisition
            // has passed validation. A later failure leaves the source untouched.
            *book.expect("staged book has a caller-owned source") = staged;
        }
        if let Some(funding) = staged_cash {
            funding.commit(cash_input.expect("staged funding has source custody"));
        }
        Ok(result)
    }
}

fn seed_lot(
    log: &mut EventLog,
    account: AccountId,
    lot: &Lot,
    fraction: f64,
    at: Timestamp,
    purchased_at: Option<Date>,
) -> Result<Option<(LotId, f64)>> {
    seed_lot_with_identity(log, account, lot, fraction, at, purchased_at, None)
}

#[derive(Clone, Copy)]
struct RetainedLot {
    id: LotId,
    quantity: Decimal,
    us_per_unit: Currency<USD>,
}

fn seed_lot_with_identity(
    log: &mut EventLog,
    account: AccountId,
    lot: &Lot,
    fraction: f64,
    at: Timestamp,
    purchased_at: Option<Date>,
    identity: Option<RetainedLot>,
) -> Result<Option<(LotId, f64)>> {
    let quantity = if let Some(retained) = identity {
        retained.quantity
    } else {
        if fraction <= 0.0 {
            return Ok(None);
        }
        // Modeled purchases use the same event-boundary conversion as native
        // in-path acquisitions. Retaining binary f64 noise can exhaust the
        // decimal pool's precision when otherwise ordinary shares are added.
        // Source custody above keeps its original exact decimal quantity.
        Decimal::from_f64(lot.quantity * fraction).context("invalid lot quantity")?
    };
    if quantity == Decimal::ZERO {
        return Ok(None);
    }
    ensure!(quantity > Decimal::ZERO, "invalid retained lot quantity");
    // Use the native ledger's quantity on both sides of opening admission.
    // Decimal -> f64 can differ by one ULP from the request's original f64;
    // independently retaining that original value makes exact checks fail.
    let runtime_quantity = quantity.to_f64().context("invalid runtime lot quantity")?;
    let fraction = if identity.is_some() {
        runtime_quantity / lot.quantity
    } else {
        fraction
    };
    let value = lot.value_usd * fraction;
    log.append(build_account_event(
        &AccountEvent::Contributed {
            id: account,
            amount: Currency::from_f64(value + lot.basis_usd * fraction),
            source: None,
        },
        EventId::new(),
        at,
        actor(),
    ))?;
    let id = identity.map_or_else(LotId::new, |retained| retained.id);
    let us_per_unit = identity.map_or_else(
        || Currency::from_f64(lot.basis_usd / lot.quantity),
        |retained| retained.us_per_unit,
    );
    log.append(build_trade_event(
        &TradeEvent::Buy {
            account,
            symbol: Symbol::new(&lot.symbol),
            lot_id: id,
            quantity: Quantity::new(quantity),
            unit_cost: us_per_unit,
        },
        EventId::new(),
        Timestamp::from_date(date(lot.acquired)),
        actor(),
    ))?;
    log.append(build_trade_event(
        &TradeEvent::OpeningLotBasis {
            account,
            lot_id: id,
            us_per_unit,
            ca_per_unit: Currency::from_f64(lot.basis_cad / lot.quantity),
            market_unit_price: Currency::from_f64(lot.value_usd / lot.quantity),
            provenance: portfolio::events::OpeningBasisProvenance(
                "Exact proposed opening trade; shared native basis snapshot".into(),
            ),
        },
        EventId::new(),
        at,
        actor(),
    ))?;
    log.append(build_trade_event(
        &TradeEvent::OpeningLotAcquisition {
            account,
            lot_id: id,
            purchased_at,
        },
        EventId::new(),
        at,
        actor(),
    ))?;
    Ok(Some((id, runtime_quantity)))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::batch::{CustodySource, PreparedBatch};
    use super::*;
    fn fixture() -> (tempfile::TempDir, plan_loader::LoadedPlan, Request) {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("lots.csv"), "Symbol,Quantity,PositionValue,CostBasisMoney,OpenDateTime,HoldingPeriodDateTime,AssetClass,OriginatingTransactionID,OriginatingOrderID\nABC,100,10000,8000,20261001;120000,20200102;120000,STK,transaction-1,order-1\n").unwrap();
        let path = dir.path().join("plan.yaml");
        std::fs::write(
            &path,
            r#"
evaluation_date: 2026-10-05
tax: proportional
members: [{name: alice, birth_year: 1940, sex: female}]
accounts:
  - {name: broker, owner: alice, type: taxable, lots_file: lots.csv}
  - {name: other, owner: alice, type: taxable, balance: 10000}
income: []
expenses: {essential: [], flexible: []}
opening_tax_year:
  as_of: 2026-10-05
  provenance: synthetic fixture
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: fixture}
  tax_paid_cad: {}
  remaining_income: {}
"#,
        )
        .unwrap();
        let loaded = plan_loader::load_for_scoring(&path, Some(dir.path()), None, 0, None).unwrap();
        let req = Request {
            schema_version: 2,
            account: "broker".into(),
            as_of: chrono::NaiveDate::from_ymd_opt(2026, 10, 5).unwrap(),
            source_revision: "a".repeat(64),
            cash_usd: 0.0,
            cad_per_usd: 1.5,
            lots: vec![Lot {
                symbol: "ABC".into(),
                quantity: 100.0,
                value_usd: 10000.0,
                basis_usd: 8000.0,
                basis_cad: 8000.0 / 0.73,
                acquired: chrono::NaiveDate::from_ymd_opt(2020, 1, 2).unwrap(),
            }],
            candidates: vec![Candidate {
                id: "sell".into(),
                sales: vec![Sale {
                    lot: 0,
                    fraction: 0.5,
                }],
                buys: vec![Buy {
                    symbol: "VTI".into(),
                    quantity: 10.0,
                    value_usd: 1000.0,
                }],
                fees_usd: 100.0,
                cash_topup_usd: 0.0,
            }],
        };
        (dir, loaded, req)
    }
    fn pooled_fixture() -> (
        tempfile::TempDir,
        plan_loader::LoadedPlan,
        Request,
        AccountId,
        tax::ca::acb_book::Book,
    ) {
        let (dir, _, mut req) = fixture();
        let csv = std::fs::read_to_string(dir.path().join("lots.csv")).unwrap();
        std::fs::write(
            dir.path().join("lots.csv"),
            csv.replace(",8000,", ",16000,"),
        )
        .unwrap();
        std::fs::write(
            dir.path().join("other.csv"),
            csv.replace(",8000,", ",18000,"),
        )
        .unwrap();
        let path = dir.path().join("plan.yaml");
        let plan = std::fs::read_to_string(&path).unwrap().replace(
            "type: taxable, balance: 10000",
            "type: taxable, lots_file: other.csv",
        );
        std::fs::write(&path, plan).unwrap();
        let loaded = plan_loader::load_for_scoring(&path, Some(dir.path()), None, 0, None).unwrap();
        req.lots[0].basis_usd = 16000.;
        req.lots[0].basis_cad = 16000. / 0.73;
        req.candidates[0].fees_usd = 0.;
        req.candidates[0].buys[0] = Buy {
            symbol: "ABC".into(),
            quantity: 50.,
            value_usd: 5000.,
        };
        let account = req.validate(&loaded).unwrap();
        let accounts =
            events::project(&loaded.compiled.log, &portfolio::AccountProjection, None).unwrap();
        let holdings =
            events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None).unwrap();
        // Explicit synthetic identity evidence: both accounts hold the SAME
        // property, with one canonical share per reported share.
        let bindings: Vec<_> = holdings
            .per_account
            .iter()
            .flat_map(|(id, held)| {
                held.lots
                    .iter()
                    .map(|lot| tax::ca::acb_book::PropertyBinding {
                        account: *id,
                        lot: lot.id,
                        property: "fixture-ABC-common".into(),
                        shares_per_native_unit: Decimal::ONE,
                    })
            })
            .collect();
        let book = tax::ca::acb_book::Book::from_holdings(&accounts, &holdings, &bindings).unwrap();
        (dir, loaded, req, account, book)
    }

    fn abc_property() -> BTreeMap<Symbol, sim::portfolio_state::purchases::PurchaseProperty> {
        BTreeMap::from([(
            Symbol::new("ABC"),
            sim::portfolio_state::purchases::PurchaseProperty {
                property: "fixture-ABC-common".into(),
                shares_per_native_unit: Decimal::ONE,
            },
        )])
    }

    struct CashFixture {
        _dir: tempfile::TempDir,
        loaded: plan_loader::LoadedPlan,
        req: Request,
        account: AccountId,
        securities: tax::ca::acb_book::Book,
        cash_account: AccountId,
        currency: tax::ca::currency::usd_cash::Book,
    }

    fn cash_fixture() -> CashFixture {
        cash_fixture_with_expenses(false)
    }

    fn cash_fixture_with_expenses(expenses: bool) -> CashFixture {
        cash_fixture_with_dates(expenses, false)
    }

    fn cash_fixture_with_dates(expenses: bool, recent_holding: bool) -> CashFixture {
        let (dir, _, mut req, _, _) = pooled_fixture();
        if recent_holding {
            let file = dir.path().join("lots.csv");
            let text = std::fs::read_to_string(&file).unwrap();
            std::fs::write(file, text.replace("20200102;120000", "20261001;120000")).unwrap();
            req.lots[0].acquired = chrono::NaiveDate::from_ymd_opt(2026, 10, 1).unwrap();
        }
        let positions = dir.path().join("lots.csv");
        let securities_csv = std::fs::read_to_string(&positions).unwrap();
        std::fs::write(&positions, format!(
            "CurrencyPrimary,EndingCash,BaseCurrency,ReportDate\nUSD,2000,USD,20261002\nBASE_SUMMARY,2000,USD,20261002\n{securities_csv}"
        )).unwrap();
        let path = dir.path().join("plan.yaml");
        if expenses {
            let plan = std::fs::read_to_string(&path).unwrap().replace(
                "expenses: {essential: [], flexible: []}",
                "expenses:\n  essential: [{name: rent, amount_per_yr: 1200, end_year: 2027}]\n  flexible: [{name: travel, amount_per_yr: 600, end_year: 2027}]",
            );
            std::fs::write(&path, plan).unwrap();
        }
        let mut loaded =
            plan_loader::load_for_scoring(&path, Some(dir.path()), None, 0, None).unwrap();
        req.cash_usd = 2000.;
        let account = req.validate(&loaded).unwrap();
        let bound = plan_loader::broker_cash::bind_usd(
            &loaded.compiled.log,
            account,
            &positions,
            Date::from_ymd(2026, 10, 2).unwrap(),
            date(req.as_of),
            Decimal::from_f64_retain(1. / req.cad_per_usd).unwrap(),
        )
        .unwrap();
        let owner = bound.source.owner;
        let cash_account = bound.source.cash_account;
        loaded.compiled.log = bound.log;
        let accounts =
            events::project(&loaded.compiled.log, &portfolio::AccountProjection, None).unwrap();
        let holdings =
            events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None).unwrap();
        let bindings: Vec<_> = holdings
            .per_account
            .iter()
            .flat_map(|(id, held)| {
                held.lots
                    .iter()
                    .map(|lot| tax::ca::acb_book::PropertyBinding {
                        account: *id,
                        lot: lot.id,
                        property: "fixture-ABC-common".into(),
                        shares_per_native_unit: Decimal::ONE,
                    })
            })
            .collect();
        let securities =
            tax::ca::acb_book::Book::from_holdings(&accounts, &holdings, &bindings).unwrap();
        let currency = tax::ca::currency::usd_cash::Book::from_opening(
            BTreeMap::from([(
                cash_account,
                tax::ca::currency::usd_cash::Custody {
                    owner,
                    units: Currency::from_f64(2000.),
                },
            )]),
            &BTreeMap::from([(owner, Currency::from_f64(2000.))]),
        )
        .unwrap();
        req.cash_usd = 2000.;
        req.candidates[0].fees_usd = 10.;
        req.candidates[0].buys[0].value_usd = 4990.;
        req.candidates[0].buys[0].quantity = 49.9;
        assert_eq!(req.validate(&loaded).unwrap(), account);
        CashFixture {
            _dir: dir,
            loaded,
            req,
            account,
            securities,
            cash_account,
            currency,
        }
    }

    fn continuation_input(
        book: &tax::ca::acb_book::Book,
        valuation: cashflow::accounting::AccountingValuation,
        currency: Option<(AccountId, tax::ca::currency::usd_cash::Book)>,
    ) -> sim::opening_sales::PooledOpening {
        use sim::portfolio_state::purchases::{Instrument, PurchasePolicy, PurchaseProperty};
        let policy = PurchasePolicy {
            equity: BTreeMap::from([(
                Symbol::new("ABC"),
                Instrument {
                    fraction: 1.,
                    opening_price_usd: 100.,
                },
            )]),
            bond: BTreeMap::from([(
                Symbol::new("VGSH"),
                Instrument {
                    fraction: 1.,
                    opening_price_usd: 50.,
                },
            )]),
        };
        let mut properties = abc_property();
        properties.insert(
            Symbol::new("VGSH"),
            PurchaseProperty {
                property: "fixture-VGSH".into(),
                shares_per_native_unit: Decimal::ONE,
            },
        );
        sim::opening_sales::PooledOpening {
            fund_history: Default::default(),
            canadian_loss_policy: None,
            acquisition_history: Default::default(),
            cash_reserve: None,
            purchase_policies: book
                .tax_accounts()
                .map(|(id, _)| (id, policy.clone()))
                .collect(),
            purchase_properties: book
                .tax_accounts()
                .map(|(id, _)| (id, properties.clone()))
                .collect(),
            book: book.clone(),
            valuation,
            cash_growth: currency
                .iter()
                .map(|(id, _)| (*id, sim::portfolio_state::cash::CashGrowth::ConstantNominal))
                .collect(),
            cad_cash: None,
            usd_cash: currency.map(|(_, book)| book),
        }
    }

    #[test]
    fn opening_fund_payouts_control_sale_character_and_survive_into_both_arms() {
        use sim::opening_sales::fund_history::{Contract, Payout, Series};
        let f = cash_fixture_with_dates(false, true);
        let mut source = CustodySource {
            canadian_loss_policy: None,
            names: None,
            minimum_cash_usd: Currency::from_f64(2000.),
            opening: continuation_input(
                &f.securities,
                f.req.valuation().unwrap(),
                Some((f.cash_account, f.currency)),
            ),
        };
        let unbound = source.opening.binding_sha256().unwrap();
        source
            .opening
            .fund_history
            .insert(
                f.account,
                Symbol::new("ABC"),
                Series {
                    source_sha256: "a".repeat(64),
                    contract: Contract::OrdinaryUnhedgedUsRicCashConstantShares,
                    observed_from: Date::from_ymd(2026, 9, 1).unwrap(),
                    observed_through: date(f.req.as_of),
                    capital: vec![Payout {
                        ex_date: Date::from_ymd(2026, 10, 3).unwrap(),
                        usd_per_share: 2.,
                    }],
                },
            )
            .unwrap();
        assert_ne!(source.opening.binding_sha256().unwrap(), unbound);
        let bound = source.opening.binding_sha256().unwrap();
        let prepared =
            PreparedBatch::new(&f.req, &f.loaded.compiled.log, f.account, Some(&source)).unwrap();
        let arm = prepared.arm(&f.req.candidates[0].id).unwrap();
        let sale = arm
            .log
            .iter()
            .find_map(|e| sim::opening_sales::OpeningSale::decode(e).ok())
            .unwrap();
        assert_eq!(sale.line.tax.us_gain, -3000.);
        assert_eq!(sale.line.tax.us_facet, cashflow::TaxFacet::RealizedSTCGUS);
        assert_eq!(sale.line.tax.us_short_term_loss_as_long_term, 100.);
        assert_eq!(sale.line.tax.us_income()[1].amount, -2900.);
        for (id, expected_earned) in [("hold", 200.), (f.req.candidates[0].id.as_str(), 100.)] {
            let arm = prepared.arm(id).unwrap();
            let input = arm.custody.as_ref().unwrap().executed().clone();
            let state =
                sim::opening_sales::initial_state(&arm.log, Some(date(f.req.as_of)), Some(input))
                    .unwrap();
            let account = state.account(&f.account).unwrap();
            let earned: f64 = account
                .equity
                .lots
                .iter()
                .map(|lot| lot.quantity * lot.fund_history.as_ref().unwrap().capital_per_unit)
                .sum();
            assert!((earned - expected_earned).abs() < 1e-10);
            if id != "hold" {
                assert!(
                    account
                        .equity
                        .lots
                        .iter()
                        .any(|l| l.purchased_at == Some(date(f.req.as_of))
                            && l.fund_history.as_ref().unwrap().capital_per_unit == 0.)
                );
            }
        }
        assert_eq!(source.opening.binding_sha256().unwrap(), bound);
        let mut incomplete = source.opening.clone();
        incomplete.fund_history = Default::default();
        incomplete
            .fund_history
            .insert(
                f.account,
                Symbol::new("ABC"),
                Series {
                    source_sha256: "b".repeat(64),
                    contract: Contract::OrdinaryUnhedgedUsRicCashConstantShares,
                    observed_from: Date::from_ymd(2026, 10, 2).unwrap(),
                    observed_through: date(f.req.as_of),
                    capital: vec![],
                },
            )
            .unwrap();
        assert!(
            sim::opening_sales::PairedOpening::new(source.opening.clone(), incomplete.clone())
                .is_err()
        );
        source.opening = incomplete;
        let before = source.opening.binding_sha256().unwrap();
        assert!(
            PreparedBatch::new(&f.req, &f.loaded.compiled.log, f.account, Some(&source))
                .err()
                .unwrap()
                .to_string()
                .contains("pre-simulation distribution history")
        );
        assert_eq!(source.opening.binding_sha256().unwrap(), before);
    }

    #[test]
    fn opening_cash_funds_fees_and_purchases_and_carries_its_reserve_into_the_runner() {
        let mut f = cash_fixture();
        let original_currency = f.currency.clone();
        let original_securities = f.securities.clone();
        let mut log = f
            .req
            .apply_accounted(
                &f.loaded.compiled.log,
                f.account,
                &f.req.candidates[0],
                Some(&mut f.securities),
                &abc_property(),
                Some(cash::Funding {
                    account: f.cash_account,
                    book: &mut f.currency,
                    minimum_reserve: Currency::from_f64(2000.),
                }),
            )
            .unwrap();
        let receipt = log
            .iter()
            .find_map(|e| sim::opening_sales::cash::FundingReceipt::decode(e).ok())
            .unwrap();
        assert_eq!(receipt.opening.amount(), Decimal::from(2000));
        assert_eq!(receipt.sale_proceeds.amount(), Decimal::from(5000));
        assert_eq!(receipt.purchases.amount(), Decimal::from(4990));
        assert_eq!(receipt.fees.amount(), Decimal::from(10));
        assert_eq!(receipt.closing.amount(), Decimal::from(2000));
        let audit = f.req.audit(&log, f.account).unwrap();
        assert_eq!(audit["cash_balance_usd"], "2000");
        assert_eq!(audit["cash_funding"].as_array().unwrap().len(), 1);
        assert_eq!(
            audit["realized_income"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|e| e["tax_facet"] == "CurrencyCapitalGainCA")
                .count(),
            2
        );
        let holdings = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
        assert!(holdings.per_account[&f.cash_account].lots.is_empty());
        assert_eq!(
            holdings.per_account[&f.cash_account].balance.amount(),
            Decimal::from(2000)
        );
        assert_eq!(
            holdings
                .per_account
                .values()
                .map(|h| h.balance.amount())
                .sum::<Decimal>(),
            Decimal::from(21990)
        );
        assert_eq!(
            original_currency
                .custody(f.cash_account)
                .unwrap()
                .units
                .amount(),
            Decimal::from(2000)
        );
        assert_ne!(f.currency, original_currency);
        let currency_gains: Vec<_> = log
            .iter()
            .filter_map(|e| match cashflow::codec::decode(e) {
                Ok(cashflow::CashflowEvent::IncomeObserved { amount, facets, .. })
                    if facets.tax == cashflow::TaxFacet::CurrencyCapitalGainCA =>
                {
                    Some(amount.to_f64_lossy())
                }
                _ => None,
            })
            .collect();
        assert_eq!(currency_gains.len(), 2);
        assert!((currency_gains.iter().sum::<f64>() - 5000. / 7.).abs() < 1e-8);
        assert!(
            (f.currency.owner_cost(receipt.owner).unwrap().to_f64_lossy() - 19000. / 7.).abs()
                < 1e-8
        );
        let at = Timestamp::from_date(date(f.req.as_of));
        let input = continuation_input(
            &f.securities,
            receipt.valuation,
            Some((f.cash_account, f.currency.clone())),
        );
        let state =
            sim::opening_sales::initial_state(&log, Some(at.date()), Some(input.clone())).unwrap();
        assert_eq!(state.usd_cash_book(), Some(&f.currency));
        assert!((state.total_balance() - 21990.).abs() < 1e-8);
        let mut duplicate = EventLog::in_memory();
        for event in log.iter() {
            duplicate.append(event.clone()).unwrap();
        }
        duplicate
            .append(receipt.encode(EventId::new(), at, actor()))
            .unwrap();
        assert!(
            sim::opening_sales::initial_state(&duplicate, Some(at.date()), Some(input.clone()))
                .is_err()
        );
        assert!(sim::opening_sales::initial_state(&log, Some(at.date()), None).is_err());
        let original_input = continuation_input(
            &original_securities,
            receipt.valuation,
            Some((f.cash_account, original_currency)),
        );
        let reference = sim::opening_sales::initial_state(
            &f.loaded.compiled.log,
            Some(at.date()),
            Some(original_input),
        )
        .unwrap();
        assert!((reference.total_balance() - 22000.).abs() < 1e-8);
        log.append(market::codec::encode(
            &market::MarketEvent::ReturnsObserved {
                symbol: Symbol::new("SYNTH_CADUSD"),
                return_: domain::rate::ReturnRate::new(receipt.valuation.cad_to_usd()),
            },
            EventId::new(),
            at,
            at,
            actor(),
        ))
        .unwrap();
        let result = sim::MCRunner::with_strategy_from_pooled_log(
            sim::MockSampler::new(vec![]),
            sim::NoStrategy,
            vec![
                at,
                Timestamp::from_date(Date::from_ymd(2026, 11, 5).unwrap()),
            ],
            &log,
            input,
        )
        .unwrap()
        .run_path(&log, 11);
        assert_eq!(
            result.portfolio_state.usd_cash_book(),
            state.usd_cash_book()
        );
        assert!((result.portfolio_state.total_balance() - 21990.).abs() < 1e-8);
    }

    #[test]
    fn failed_cash_reserve_and_source_binding_leave_both_books_unchanged() {
        let mut f = cash_fixture();
        let original_currency = f.currency.clone();
        let original_securities = f.securities.clone();
        assert!(
            f.req
                .apply(&f.loaded.compiled.log, f.account, &f.req.candidates[0])
                .unwrap_err()
                .to_string()
                .contains("currency funding book")
        );
        // The entire sell/purchase sequence has been staged when reserve fails.
        for reserve in [2001., 10000.] {
            assert!(
                f.req
                    .apply_accounted(
                        &f.loaded.compiled.log,
                        f.account,
                        &f.req.candidates[0],
                        Some(&mut f.securities),
                        &abc_property(),
                        Some(cash::Funding {
                            account: f.cash_account,
                            book: &mut f.currency,
                            minimum_reserve: Currency::from_f64(reserve),
                        })
                    )
                    .unwrap_err()
                    .to_string()
                    .contains("reserve")
            );
            assert_eq!(f.securities, original_securities);
            assert_eq!(f.currency, original_currency);
        }
        // The legacy dollar preflight tolerates a sub-cent discrepancy; the
        // exact funding book must still reject an unfunded purchase, atomically.
        f.req.candidates[0].buys[0].value_usd = 6990.004;
        assert!(f.req.fractions(&f.req.candidates[0]).is_ok());
        assert!(
            f.req
                .apply_accounted(
                    &f.loaded.compiled.log,
                    f.account,
                    &f.req.candidates[0],
                    Some(&mut f.securities),
                    &abc_property(),
                    Some(cash::Funding {
                        account: f.cash_account,
                        book: &mut f.currency,
                        minimum_reserve: Currency::zero(),
                    }),
                )
                .is_err()
        );
        assert_eq!(f.securities, original_securities);
        assert_eq!(f.currency, original_currency);
        f.req.candidates[0].buys[0].value_usd = 4990.;
        f.req.cash_usd = 2001.;
        assert!(
            f.req
                .apply_accounted(
                    &f.loaded.compiled.log,
                    f.account,
                    &f.req.candidates[0],
                    Some(&mut f.securities),
                    &abc_property(),
                    Some(cash::Funding {
                        account: f.cash_account,
                        book: &mut f.currency,
                        minimum_reserve: Currency::from_f64(2000.),
                    })
                )
                .unwrap_err()
                .to_string()
                .contains("declared broker cash")
        );
        assert_eq!(f.securities, original_securities);
        assert_eq!(f.currency, original_currency);
    }

    #[test]
    fn source_bound_cash_cannot_be_replaced_with_another_account() {
        let mut f = cash_fixture();
        let original_currency = f.currency.clone();
        let original_securities = f.securities.clone();
        let mut log = EventLog::in_memory();
        for env in f.loaded.compiled.log.iter() {
            if env.variant == portfolio::broker_cash::VARIANT {
                let mut source = portfolio::broker_cash::Opening::decode(env).unwrap();
                source.cash_account = AccountId::new();
                log.append(source.encode(EventId::new(), actor())).unwrap();
            } else {
                log.append(env.clone()).unwrap();
            }
        }
        assert!(
            f.req
                .apply_accounted(
                    &log,
                    f.account,
                    &f.req.candidates[0],
                    Some(&mut f.securities),
                    &abc_property(),
                    Some(cash::Funding {
                        account: f.cash_account,
                        book: &mut f.currency,
                        minimum_reserve: Currency::from_f64(2000.),
                    })
                )
                .unwrap_err()
                .to_string()
                .contains("declared broker cash")
        );
        assert_eq!(f.securities, original_securities);
        assert_eq!(f.currency, original_currency);
    }

    /// Shared broker fixture; the scoring-only test lives with the scorer so
    /// the lightweight preview does not depend on the full CLI test modules.
    pub(crate) fn with_native_source_fixture(
        check: impl FnOnce(plan_loader::LoadedPlan, Request, CustodySource, std::path::PathBuf),
    ) {
        let f = cash_fixture_with_expenses(true);
        let source = CustodySource {
            canadian_loss_policy: None,
            names: None,
            opening: continuation_input(
                &f.securities,
                f.req.valuation().unwrap(),
                Some((f.cash_account, f.currency)),
            ),
            minimum_cash_usd: Currency::from_f64(2000.),
        };
        check(f.loaded, f.req, source, f._dir.path().join("plan.yaml"));
    }

    pub(crate) fn with_paired_custody_fixture(
        check: impl FnOnce(&EventLog, &EventLog, sim::opening_sales::PairedOpening, Timestamp),
    ) {
        with_native_source_fixture(|loaded, req, source, _| {
            let account = req.validate(&loaded).unwrap();
            let before = source.opening.binding_sha256().unwrap();
            let prepared =
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
            let arm = prepared.arm(&req.candidates[0].id).unwrap();
            let pair = arm.custody.clone().unwrap();
            assert_ne!(
                pair.adopted().binding_sha256().unwrap(),
                pair.executed().binding_sha256().unwrap()
            );
            assert_eq!(
                pair.adopted().binding_sha256().unwrap(),
                pair.for_reference().executed().binding_sha256().unwrap()
            );
            check(
                &prepared.arm("hold").unwrap().log,
                &arm.log,
                pair,
                Timestamp::from_date(date(req.as_of)),
            );
            assert_eq!(source.opening.binding_sha256().unwrap(), before);
        });
    }

    #[test]
    fn current_holdings_need_no_candidate_and_preserve_native_custody() {
        with_native_source_fixture(|loaded, mut request, source, _| {
            request.candidates.clear();
            let account = request.validate(&loaded).unwrap();
            let prepared =
                PreparedBatch::new(&request, &loaded.compiled.log, account, Some(&source)).unwrap();
            let hold = prepared.arm("hold").unwrap();
            let pair = hold.custody.as_ref().unwrap();
            assert_eq!(
                pair.adopted().binding_sha256().unwrap(),
                pair.executed().binding_sha256().unwrap()
            );
            let state = sim::opening_sales::initial_state(
                &hold.log,
                Some(date(request.as_of)),
                Some(pair.executed().clone()),
            )
            .unwrap();
            assert!((state.total_balance() - 22000.).abs() < 1e-8);
            assert!(prepared.arm("trade").is_err());
            request.cash_usd += 1.;
            assert!(
                request.validate(&loaded).is_err(),
                "hold still requires sourced cash equality"
            );
        });
    }

    #[test]
    fn opening_purchase_can_use_custody_without_changing_future_purchase_policy() {
        with_native_source_fixture(|loaded, req, mut source, _| {
            let account = req.validate(&loaded).unwrap();
            let future = Symbol::new("FUTURE");
            let policy = source.opening.purchase_policies.get_mut(&account).unwrap();
            let instrument = policy.equity.remove(&Symbol::new("ABC")).unwrap();
            policy.equity.insert(future.clone(), instrument);
            let properties = source
                .opening
                .purchase_properties
                .get_mut(&account)
                .unwrap();
            let mut property = properties.remove(&Symbol::new("ABC")).unwrap();
            property.property = "fixture-FUTURE".into();
            properties.insert(future, property);
            let original = source.opening.binding_sha256().unwrap();
            let prepared =
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
            let executed = prepared
                .arm(&req.candidates[0].id)
                .unwrap()
                .custody
                .as_ref()
                .unwrap()
                .executed();
            assert_eq!(executed.purchase_policies, source.opening.purchase_policies);
            assert_eq!(
                executed.purchase_properties,
                source.opening.purchase_properties
            );
            assert_eq!(source.opening.binding_sha256().unwrap(), original);
        });
    }

    #[test]
    fn opening_purchase_rejects_missing_or_conflicting_property_evidence() {
        with_native_source_fixture(|loaded, mut req, mut source, _| {
            let account = req.validate(&loaded).unwrap();
            let original = req.candidates[0].buys[0].symbol.clone();
            req.candidates[0].buys[0].symbol = "UNBOUND".into();
            let error = PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source))
                .err()
                .unwrap();
            assert!(error.to_string().contains("lacks an admitted custody"));
            req.candidates[0].buys[0].symbol = original.clone();
            source
                .opening
                .purchase_properties
                .get_mut(&account)
                .unwrap()
                .get_mut(&Symbol::new(original))
                .unwrap()
                .shares_per_native_unit = Decimal::from(2);
            assert!(
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).is_err()
            );
        });
    }

    #[test]
    fn opening_history_binds_every_sale_and_rejects_forged_or_missing_receipts() {
        with_native_source_fixture(|loaded, req, source, _| {
            let account = req.validate(&loaded).unwrap();
            let prepared =
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
            let arm = prepared.arm(&req.candidates[0].id).unwrap();
            let executed = arm.custody.as_ref().unwrap().executed();
            let at = date(req.as_of);
            let sale = arm
                .log
                .iter()
                .find_map(|env| sim::opening_sales::OpeningSale::decode(env).ok())
                .unwrap();
            let id = sale.line.acb_transaction.expect("actual opening operation");
            let recorded = executed.book.recorded_sale(id).unwrap();
            assert_eq!(recorded.at, at);
            assert_eq!(recorded.account, account);
            assert_eq!(recorded.lot, sale.line.lot_id);
            assert_eq!(Some(recorded.native_units), sale.line.exact_quantity);
            let buys: Vec<_> = arm
                .log
                .iter()
                .filter_map(|env| sim::opening_sales::OpeningPurchase::decode(env).ok())
                .map(|b| (b.account, b.lot_id))
                .collect();
            executed
                .book
                .validate_opening_execution(at, &[id], &buys)
                .unwrap();
            for defect in 0..7 {
                let mut changed = EventLog::in_memory();
                for env in arm.log.iter() {
                    if defect == 6 && sim::opening_sales::OpeningPurchase::decode(env).is_ok() {
                        continue;
                    }
                    if let Ok(mut receipt) = sim::opening_sales::OpeningSale::decode(env) {
                        match defect {
                            0 => receipt.line.acb_transaction = Some(id + 999),
                            1 => receipt.line.lot_id = LotId::new(),
                            2 => receipt.line.unit_proceeds += 1.,
                            3 => receipt.line.tax.ca_gain += 1.,
                            4 => receipt.line.acb_transaction = None,
                            5 => continue,
                            _ => {}
                        }
                        changed
                            .append(receipt.encode(env.id, env.occurred_at, env.actor.clone()))
                            .unwrap();
                    } else {
                        changed.append(env.clone()).unwrap();
                    }
                }
                assert!(
                    sim::opening_sales::initial_state(&changed, Some(at), Some(executed.clone()))
                        .is_err(),
                    "defect {defect}"
                );
            }
            let mut later = executed.clone();
            later
                .book
                .begin_accounting_date(Date::from_ymd(2027, 1, 1).unwrap())
                .unwrap();
            assert!(sim::opening_sales::initial_state(&arm.log, Some(at), Some(later)).is_err());
            assert!(
                sim::opening_sales::initial_state(&arm.log, Some(at), Some(source.opening.clone()))
                    .is_err()
            );
            sim::opening_sales::initial_state(&arm.log, Some(at), Some(executed.clone())).unwrap();
        });
    }

    #[test]
    fn prepared_candidates_start_from_one_source_and_retain_exact_opening_identity() {
        with_native_source_fixture(|loaded, mut req, source, _| {
            let account = req.validate(&loaded).unwrap();
            let mut second: Candidate =
                serde_json::from_value(serde_json::to_value(&req.candidates[0]).unwrap()).unwrap();
            second.id = "second".into();
            req.candidates.push(second);
            let before = source.opening.binding_sha256().unwrap();
            let log_ids: Vec<_> = loaded.compiled.log.iter().map(|e| e.id).collect();
            let prepared =
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
            let adopted = prepared
                .arm("hold")
                .unwrap()
                .custody
                .as_ref()
                .unwrap()
                .adopted()
                .binding_sha256()
                .unwrap();
            for id in [req.candidates[0].id.as_str(), "second"] {
                let arm = prepared.arm(id).unwrap();
                let pair = arm.custody.as_ref().unwrap();
                assert_eq!(pair.adopted().binding_sha256().unwrap(), adopted);
                let state = sim::opening_sales::initial_state(
                    &arm.log,
                    Some(date(req.as_of)),
                    Some(pair.executed().clone()),
                )
                .unwrap();
                assert!((state.total_balance() - 21990.).abs() < 1e-8);
                let hash = pair.executed().binding_sha256().unwrap();
                let ids: Vec<_> = arm.log.iter().map(|e| e.id).collect();
                for _ in 0..2 {
                    let again = prepared.arm(id).unwrap();
                    assert_eq!(
                        again
                            .custody
                            .as_ref()
                            .unwrap()
                            .executed()
                            .binding_sha256()
                            .unwrap(),
                        hash
                    );
                    assert_eq!(again.log.iter().map(|e| e.id).collect::<Vec<_>>(), ids);
                }
            }
            assert_eq!(source.opening.binding_sha256().unwrap(), before);
            assert_eq!(
                loaded.compiled.log.iter().map(|e| e.id).collect::<Vec<_>>(),
                log_ids
            );
            // A failure in a later candidate publishes no partial batch and
            // changes neither the original currency nor security custody.
            req.candidates[1].fees_usd += 1.;
            assert!(
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).is_err()
            );
            assert_eq!(source.opening.binding_sha256().unwrap(), before);
            assert_eq!(
                loaded.compiled.log.iter().map(|e| e.id).collect::<Vec<_>>(),
                log_ids
            );
        });
    }

    #[test]
    fn hold_is_a_source_snapshot_even_when_it_misses_the_trade_cash_minimum() {
        with_native_source_fixture(|loaded, mut req, mut source, _| {
            let account = req.validate(&loaded).unwrap();
            source.minimum_cash_usd = Currency::from_f64(2500.);
            req.candidates[0].buys[0].value_usd = 4000.;
            req.candidates[0].buys[0].quantity = 40.;
            let prepared =
                PreparedBatch::new(&req, &loaded.compiled.log, account, Some(&source)).unwrap();
            let held = prepared.arm("hold").unwrap();
            assert!(
                !held
                    .log
                    .iter()
                    .any(|e| e.variant.starts_with("OpeningExecution::"))
            );
            let cash = held
                .custody
                .as_ref()
                .unwrap()
                .adopted()
                .usd_cash
                .as_ref()
                .unwrap();
            assert_eq!(
                Currency::<USD>::new(
                    cash.accounts()
                        .fold(tax::quantity::ExactUnits::default(), |sum, (_, c)| sum
                            .add(&c.units.amount()))
                        .to_decimal()
                        .unwrap()
                ),
                Currency::from_f64(2000.)
            );
            let traded = prepared.arm(&req.candidates[0].id).unwrap();
            let funding = traded
                .log
                .iter()
                .find_map(|e| sim::opening_sales::cash::FundingReceipt::decode(e).ok())
                .unwrap();
            assert_eq!(funding.minimum_reserve, Currency::from_f64(2500.));
            assert_eq!(funding.closing, Currency::from_f64(2990.));
        });
    }

    #[test]
    fn pooled_executor_preserves_custody_and_carries_owner_pool_into_shared_runner() {
        use sim::portfolio_state::purchases::{Instrument, PurchasePolicy, PurchaseProperty};
        for fraction in [0.5, 1.0] {
            let (_dir, loaded, mut req, account, mut book) = pooled_fixture();
            req.candidates[0].sales[0].fraction = fraction;
            req.candidates[0].buys[0].quantity = 100. * fraction;
            req.candidates[0].buys[0].value_usd = 10000. * fraction;
            let original = book.clone();
            let held = events::project(&loaded.compiled.log, &portfolio::HoldingsProjection, None)
                .unwrap();
            let source = &held.per_account[&account].lots[0];
            let mut log = req
                .apply_accounted(
                    &loaded.compiled.log,
                    account,
                    &req.candidates[0],
                    Some(&mut book),
                    &abc_property(),
                    None,
                )
                .unwrap();
            assert_eq!(
                book.native_position(account, source.id).unwrap().1,
                Decimal::from_f64_retain(100. * (1. - fraction)).unwrap()
            );
            let after = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
            book.rebase_holdings(&after).unwrap();
            assert_eq!(
                after.per_account[&account]
                    .lots
                    .iter()
                    .any(|lot| lot.id == source.id),
                fraction < 1.
            );
            let sale = log
                .iter()
                .find_map(|e| sim::opening_sales::OpeningSale::decode(e).ok())
                .unwrap();
            assert_eq!(
                sale.line.exact_quantity.unwrap().amount(),
                Decimal::from_f64_retain(100. * fraction).unwrap()
            );
            assert!((sale.line.tax.us_gain + 6000. * fraction).abs() < 1e-8);
            let pooled_loss = (17000. / 0.73 - 15000.) * fraction;
            assert!((sale.line.tax.ca_gain + pooled_loss).abs() < 1e-8);
            assert!((sale.line.tax.ca_gain - (15000. - 16000. / 0.73) * fraction).abs() > 600.);
            for (id, old) in &held.per_account {
                if *id != account {
                    assert_eq!(after.per_account[id].lots[0].id, old.lots[0].id);
                    assert_eq!(after.per_account[id].lots[0].quantity, old.lots[0].quantity);
                    assert_ne!(
                        after.per_account[id].lots[0].basis.ca_per_unit,
                        old.lots[0].basis.ca_per_unit
                    );
                }
            }
            let at = Timestamp::from_date(date(req.as_of));
            let valuation = sale.valuation;
            log.append(market::codec::encode(
                &market::MarketEvent::ReturnsObserved {
                    symbol: Symbol::new("SYNTH_CADUSD"),
                    return_: domain::rate::ReturnRate::new(valuation.cad_to_usd()),
                },
                EventId::new(),
                at,
                at,
                actor(),
            ))
            .unwrap();
            let policy = PurchasePolicy {
                equity: BTreeMap::from([(
                    Symbol::new("ABC"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 100.,
                    },
                )]),
                bond: BTreeMap::from([(
                    Symbol::new("VGSH"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 50.,
                    },
                )]),
            };
            let mut properties = abc_property();
            properties.insert(
                Symbol::new("VGSH"),
                PurchaseProperty {
                    property: "fixture-VGSH".into(),
                    shares_per_native_unit: Decimal::ONE,
                },
            );
            let input = sim::opening_sales::PooledOpening {
                fund_history: Default::default(),
                canadian_loss_policy: None,
                acquisition_history: Default::default(),
                cash_reserve: None,
                cad_cash: None,
                usd_cash: None,
                cash_growth: BTreeMap::new(),
                purchase_policies: book
                    .tax_accounts()
                    .map(|(id, _)| (id, policy.clone()))
                    .collect(),
                purchase_properties: book
                    .tax_accounts()
                    .map(|(id, _)| (id, properties.clone()))
                    .collect(),
                book: book.clone(),
                valuation,
            };
            let state =
                sim::opening_sales::initial_state(&log, Some(at.date()), Some(input.clone()))
                    .unwrap();
            assert!((state.total_balance() - 20000.).abs() < 1e-8);
            let ca_cost: f64 = state
                .accounts()
                .map(|(id, a)| {
                    a.equity
                        .lots
                        .iter()
                        .map(|l| {
                            state
                                .pooled_book()
                                .unwrap()
                                .basis_for_lot(*id, l.id)
                                .unwrap()
                                .amount()
                                .to_f64()
                                .unwrap()
                                * l.quantity
                        })
                        .sum::<f64>()
                })
                .sum();
            // Without a legal-scope policy, source-backed execution retains
            // the raw pooled sale and purchase. It cannot infer a Canadian
            // denied-loss basis addition from same-symbol replacement alone.
            assert!((ca_cost - (34000. / 0.73 - pooled_loss)).abs() < 1e-7);
            let result = sim::MCRunner::with_strategy_from_pooled_log(
                sim::MockSampler::new(vec![]),
                sim::NoStrategy,
                vec![
                    at,
                    Timestamp::from_date(Date::from_ymd(2026, 11, 5).unwrap()),
                ],
                &log,
                input,
            )
            .unwrap()
            .run_path(&log, 19);
            let reversals: Vec<_> = result
                .log
                .iter()
                .filter_map(|e| match cashflow::codec::decode(e) {
                    Ok(cashflow::CashflowEvent::IncomeObserved {
                        id, amount, facets, ..
                    }) if id.to_string() == "wash_sale_reversal" => {
                        Some((facets.tax, amount.to_f64_lossy()))
                    }
                    _ => None,
                })
                .collect();
            let closed: Vec<_> = result
                .log
                .iter()
                .filter_map(|env| sim::portfolio_state::CanadianWindowObservation::decode(env).ok())
                .collect();
            assert_eq!(closed.len(), 1);
            assert_eq!(
                closed[0].source_sale.acb_transaction,
                sale.line.acb_transaction
            );
            assert!(sale.line.acb_transaction.is_some());
            let source_gain = closed[0]
                .accounted_sale(result.portfolio_state.pooled_book().unwrap())
                .unwrap();
            assert_eq!(source_gain.at, at.date());
            assert_eq!(source_gain.lot, source.id);
            assert_eq!(Some(source_gain.native_units), sale.line.exact_quantity);
            assert_eq!(
                reversals.len(),
                1,
                "only the US opening reversal is established, exactly once"
            );
            assert!(
                reversals
                    .iter()
                    .all(|(facet, _)| *facet != cashflow::TaxFacet::RealizedGainCA)
            );
            assert!((reversals[0].1 - 6000. * fraction).abs() < 1e-8);
            assert_eq!(
                result
                    .portfolio_state
                    .canadian_finalization_status()
                    .closed_unresolved_sales,
                1
            );
            assert!((result.portfolio_state.total_balance() - 20000.).abs() < 1e-8);
            assert_eq!(
                original.native_position(account, source.id).unwrap().1,
                Decimal::from(100)
            );
        }
    }

    #[test]
    fn pooled_executor_rejects_unsupported_cash_and_rolls_back_late_failure() {
        let (_dir, loaded, mut req, account, mut book) = pooled_fixture();
        let before = book.clone();
        let properties = abc_property();
        // The sale and acquisition both execute on staged ledgers before this
        // unsupported cash remainder is discovered. Nothing may escape.
        req.candidates[0].buys[0].value_usd = 4999.;
        assert!(
            req.apply_accounted(
                &loaded.compiled.log,
                account,
                &req.candidates[0],
                Some(&mut book),
                &properties,
                None
            )
            .unwrap_err()
            .to_string()
            .contains("residual cash")
        );
        assert_eq!(book, before);
        req.candidates[0].buys[0].value_usd = 5000.;
        let mut wrong = properties.clone();
        wrong
            .get_mut(&Symbol::new("ABC"))
            .unwrap()
            .shares_per_native_unit = Decimal::from(2);
        assert!(
            req.apply_accounted(
                &loaded.compiled.log,
                account,
                &req.candidates[0],
                Some(&mut book),
                &wrong,
                None
            )
            .is_err()
        );
        assert_eq!(book, before);
        req.cash_usd = 2000.;
        assert!(
            req.apply_accounted(
                &loaded.compiled.log,
                account,
                &req.candidates[0],
                Some(&mut book),
                &properties,
                None
            )
            .unwrap_err()
            .to_string()
            .contains("synthetic cash")
        );
        assert_eq!(book, before);
    }

    #[test]
    fn exact_partial_lot_native_gains_fees_and_remaining_bases() {
        let (_dir, loaded, req) = fixture();
        let id = req.validate(&loaded).unwrap();
        let log = req
            .apply(&loaded.compiled.log, id, &req.candidates[0])
            .unwrap();
        let holdings = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
        let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
        let state = sim::PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        assert!((state.total_balance() - 19900.0).abs() < 1e-6);
        let holdings = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
        let lots = &holdings.per_account[&id].lots;
        let abc = lots.iter().find(|l| l.symbol.as_str() == "ABC").unwrap();
        assert_eq!(abc.quantity.amount().to_f64().unwrap(), 50.0);
        assert_eq!(abc.purchased_at, Some(Date::from_ymd(2026, 10, 1).unwrap()));
        assert_eq!(abc.acquired_at, Date::from_ymd(2020, 1, 2).unwrap());
        let vti = lots.iter().find(|l| l.symbol.as_str() == "VTI").unwrap();
        assert_eq!(vti.quantity.amount().to_f64().unwrap(), 10.0);
        assert_eq!(vti.purchased_at, Some(date(req.as_of)));
        let cash = lots
            .iter()
            .find(|l| l.symbol.as_str() == "SYNTH_BONDS")
            .unwrap();
        assert_eq!(cash.purchased_at, None);
        let original_sources = events::project(
            &loaded.compiled.log,
            &portfolio::OpeningLotSourcesProjection,
            None,
        )
        .unwrap();
        let sources = events::project(&log, &portfolio::OpeningLotSourcesProjection, None).unwrap();
        assert_eq!(sources.len(), 1);
        let source = &sources[&(id, abc.id)];
        assert_eq!(Some(source), original_sources.values().next());
        assert_eq!(
            source.originating_transaction_id.as_deref(),
            Some("transaction-1")
        );
        assert_eq!(source.originating_order_id.as_deref(), Some("order-1"));
        assert_eq!(source.position_row, 0);
        assert!(!sources.contains_key(&(id, vti.id)));
        assert!(!sources.contains_key(&(id, cash.id)));
        // A complete exit leaves neither a source annotation referencing the
        // removed opening lot nor historical provenance on its replacement.
        let mut exit: Candidate =
            serde_json::from_value(serde_json::to_value(&req.candidates[0]).unwrap()).unwrap();
        exit.sales[0].fraction = 1.0;
        let exited = req.apply(&loaded.compiled.log, id, &exit).unwrap();
        events::project(&exited, &portfolio::HoldingsProjection, None).unwrap();
        assert!(
            events::project(&exited, &portfolio::OpeningLotSourcesProjection, None)
                .unwrap()
                .is_empty()
        );
        let audit = req.audit(&log, id).unwrap();
        let sales = audit["opening_sales"].as_array().unwrap();
        assert_eq!(sales.len(), 1);
        assert_eq!(audit["opening_purchases"].as_array().unwrap().len(), 1);
        assert_eq!(audit["opening_purchases"][0]["quantity"], 10.0);
        assert_eq!(audit["opening_purchases"][0]["symbol"], "VTI");
        assert_eq!(sales[0]["line"]["quantity"], 50.0);
        assert_eq!(sales[0]["line"]["tax"]["us_gain"], 1000.0);
        assert!(req.apply(&log, id, &req.candidates[0]).is_err());
        let exit_audit = req.audit(&exited, id).unwrap();
        assert_eq!(exit_audit["opening_sales"][0]["line"]["quantity"], 100.0);
        assert!(
            req.audit(&loaded.compiled.log, id).unwrap()["opening_sales"]
                .as_array()
                .unwrap()
                .is_empty()
        );
        assert_eq!(audit["lots"][0]["purchased_at"], "2026-10-01");
        assert_eq!(
            audit["lots"][0]["reported_source"]["originating_transaction_id"],
            "transaction-1"
        );
        assert!(
            (abc.quantity.amount().to_f64().unwrap()
                * abc.basis.us_per_unit.amount().to_f64().unwrap()
                - 4000.0)
                .abs()
                < 1e-6
        );
        assert!(
            (abc.quantity.amount().to_f64().unwrap()
                * abc.basis.ca_per_unit.amount().to_f64().unwrap()
                - 4000.0 / 0.73)
                .abs()
                < 1e-6
        );
        let gains: Vec<_> = log
            .iter()
            .filter_map(|e| match cashflow::codec::decode(e) {
                Ok(cashflow::CashflowEvent::IncomeObserved { amount, facets, .. }) => {
                    Some((facets.tax, amount.amount().to_f64().unwrap()))
                }
                _ => None,
            })
            .collect();
        assert_eq!(gains.len(), 2);
        for env in log
            .iter()
            .filter(|e| e.variant == "CashflowEvent::IncomeObserved")
        {
            let (event, valuation) = cashflow::codec::decode_with_valuation(env).unwrap();
            let valuation = valuation.expect("opening trades must retain their snapshot valuation");
            assert_eq!(valuation.usd_price_level(), Decimal::ONE);
            assert!(
                (valuation.cad_to_usd().to_f64().unwrap() - 1. / req.cad_per_usd).abs() < 1e-12
            );
            let cashflow::CashflowEvent::IncomeObserved { facets, .. } = event else {
                unreachable!()
            };
            assert_eq!(facets.category, cashflow::CategoryFacet::TaxObservation);
        }
        let audit = req.audit(&log, id).unwrap();
        assert_eq!(audit["realized_income"].as_array().unwrap().len(), 2);
        let book = audit["lots"].as_array().unwrap();
        assert!(
            (book
                .iter()
                .map(|l| l["value_usd"].as_f64().unwrap())
                .sum::<f64>()
                - 9900.0)
                .abs()
                < 1e-6
        );
        let replacement = book.iter().find(|l| l["symbol"] == "VTI").unwrap();
        assert_eq!(replacement["basis_usd"], 1000.0);
        assert_eq!(replacement["basis_cad"], 1500.0);
        assert!(gains.iter().any(|(_, v)| (*v - 1000.0).abs() < 1e-6));
        assert!(
            gains
                .iter()
                .any(|(_, v)| (*v - (7500.0 - 4000.0 / 0.73)).abs() < 1e-6)
        );
    }

    #[test]
    fn reconstructed_candidate_keeps_unknown_purchase_date_unknown() {
        let (dir, _, req) = fixture();
        let csv = dir.path().join("lots.csv");
        std::fs::write(
            &csv,
            std::fs::read_to_string(&csv)
                .unwrap()
                .replace("20261001;120000", ""),
        )
        .unwrap();
        let loaded = plan_loader::load_for_scoring(
            dir.path().join("plan.yaml"),
            Some(dir.path()),
            None,
            0,
            None,
        )
        .unwrap();
        let id = req.validate(&loaded).unwrap();
        let result = req
            .apply(&loaded.compiled.log, id, &req.candidates[0])
            .unwrap();
        let holdings = events::project(&result, &portfolio::HoldingsProjection, None).unwrap();
        let abc = holdings.per_account[&id]
            .lots
            .iter()
            .find(|lot| lot.symbol.as_str() == "ABC")
            .unwrap();
        assert_eq!(abc.purchased_at, None);
        assert_eq!(abc.acquired_at, date(req.lots[0].acquired));
    }

    #[test]
    fn market_dollars_cannot_substitute_for_reported_shares() {
        let (_, loaded, mut req) = fixture();
        req.lots[0].quantity = req.lots[0].value_usd;
        assert!(
            req.validate(&loaded)
                .unwrap_err()
                .to_string()
                .contains("quantity")
        );
    }

    #[test]
    fn fractional_opening_purchase_matches_the_projected_native_book() {
        let (_dir, loaded, mut req) = fixture();
        req.candidates[0].buys[0].quantity = 49.999;
        let account = req.validate(&loaded).unwrap();
        let log = req
            .apply(&loaded.compiled.log, account, &req.candidates[0])
            .unwrap();
        let holdings = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
        let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
        let mut book = sim::PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        for env in log
            .iter()
            .filter(|env| env.variant == "OpeningExecution::Purchase")
        {
            let purchase = sim::opening_sales::OpeningPurchase::decode(env).unwrap();
            let lot = book
                .account(&account)
                .unwrap()
                .lots_iter()
                .find(|lot| lot.id == purchase.lot_id)
                .unwrap();
            assert_eq!(lot.quantity, purchase.quantity);
            assert_eq!(lot.purchased_at, Some(date(req.as_of)));
        }
        sim::opening_sales::seed(&mut book, &log, &accounts, Some(date(req.as_of))).unwrap();
    }

    #[test]
    fn dollar_only_protocol_and_invalid_buy_quantities_are_rejected() {
        let (_, loaded, mut req) = fixture();
        req.schema_version = 1;
        assert!(req.validate(&loaded).is_err());
        req.schema_version = 2;
        for quantity in [0.0, -1.0, f64::NAN, f64::INFINITY] {
            req.candidates[0].buys[0].quantity = quantity;
            assert!(req.validate(&loaded).is_err());
        }
    }
    #[test]
    fn realized_gains_and_losses_are_tax_observations_not_spendable_income() {
        let (_dir, loaded, mut req) = fixture();
        let account = req.validate(&loaded).unwrap();
        for basis in [8000.0, 12000.0] {
            for acquired in ["2020-01-02", "2026-09-01"] {
                req.lots[0].basis_usd = basis;
                req.lots[0].basis_cad = basis * 1.5;
                req.lots[0].acquired = acquired.parse().unwrap();
                let log = req
                    .apply(&loaded.compiled.log, account, &req.candidates[0])
                    .unwrap();
                let state = cashflow::CashflowState::from_log(&log);
                let view = cashflow::CashflowView::new(&state);
                let income = view.net_income_at_mfn(cashflow::view::MfnWindow::from_origin(
                    cashflow::schedule::YearMonth::new(2026, 10).unwrap(),
                    1,
                ));
                assert_eq!(income, vec![0.0], "basis {basis}, acquired {acquired}");
                // The same events still carry signed gains to native taxes.
                let audit = req.audit(&log, account).unwrap();
                let us = audit["realized_income"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|e| e["currency"] == "Usd")
                    .unwrap();
                assert!((us["amount"].as_f64().unwrap() - (10000.0 - basis) * 0.5).abs() < 1e-6);
            }
        }
    }

    #[test]
    fn valuation_cash_adds_basis_without_tax_and_cannot_finance_orders() {
        let (_dir, loaded, mut req) = fixture();
        req.candidates[0].cash_topup_usd = 1234.0;
        let id = req.validate(&loaded).unwrap();
        let log = req
            .apply(&loaded.compiled.log, id, &req.candidates[0])
            .unwrap();
        let holdings = events::project(&log, &portfolio::HoldingsProjection, None).unwrap();
        let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
        let state = sim::PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
        assert!((state.total_balance() - 21134.0).abs() < 1e-6);
        let cash = holdings.per_account[&id]
            .lots
            .iter()
            .find(|l| l.symbol.as_str() == "SYNTH_BONDS")
            .unwrap();
        assert!((cash.quantity.amount().to_f64().unwrap() - 5134.0).abs() < 1e-6);
        assert_eq!(cash.basis.us_per_unit.amount().to_f64().unwrap(), 1.0);
        let gains = log
            .iter()
            .filter(|e| {
                matches!(
                    cashflow::codec::decode(e),
                    Ok(cashflow::CashflowEvent::IncomeObserved { .. })
                )
            })
            .count();
        assert_eq!(gains, 2);
        req.candidates[0].buys[0].value_usd = 5500.0;
        assert!(req.validate(&loaded).is_err());
        req.candidates[0].buys[0].value_usd = 1000.0;
        req.candidates[0].cash_topup_usd = -1.0;
        assert!(req.validate(&loaded).is_err());
    }
    #[test]
    fn reject_mismatched_sources_dates_overspending_and_duplicate_lots() {
        let (_dir, loaded, mut req) = fixture();
        req.lots[0].basis_usd += 1.0;
        assert!(req.validate(&loaded).is_err());
        req.lots[0].basis_usd -= 1.0;
        req.as_of = req.as_of.succ_opt().unwrap();
        assert!(req.validate(&loaded).is_err());
        req.as_of = req.as_of.pred_opt().unwrap();
        req.candidates[0].fees_usd = 10000.0;
        assert!(req.validate(&loaded).is_err());
        req.candidates[0].fees_usd = 0.0;
        req.candidates[0].sales.push(Sale {
            lot: 0,
            fraction: 0.5,
        });
        assert!(req.validate(&loaded).is_err());
    }
}
