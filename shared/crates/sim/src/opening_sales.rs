//! Canonical opening disposal receipts carried by the intervened event log.
//! The ordinary tax income has already been booked by the opening executor.
//! These receipts initialize the same replacement-loss journal used in-path;
//! they neither realize the sale again nor attest household deductibility.
use cashflow::{TaxFacet, accounting::AccountingValuation};
use domain::{
    AccountType,
    id::{AccountId, EventId, LotId, MemberId},
    time::{Date, Timestamp},
};
use events::{Actor, EventEnvelope, EventLog};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::{PortfolioState, realization::SellLine};

pub mod cash;
pub mod fund_history;
pub mod history;
mod v2;

const VARIANT: &str = "OpeningExecution::Sale";
const VERSION: u32 = 1;
const EXACT_SALE_VERSION: u32 = 2;
const AUDITED_SALE_VERSION: u32 = 3;

/// An already-executed source book, including retired opening-sale identities.
/// The caller owns property/ownership evidence and actual opening execution;
/// this admission neither reconstructs sold history nor executes a trade.
#[derive(Clone, Serialize)]
pub struct PooledOpening {
    pub fund_history: fund_history::FundHistory,
    /// Who owns each account the opening binds, and what property each lot
    /// is. Each owner's Canadian cost of each property is the proved books'.
    pub custody: tax::custody::Custody,
    pub valuation: AccountingValuation,
    pub purchase_policies: BTreeMap<AccountId, crate::portfolio_state::purchases::PurchasePolicy>,
    pub purchase_properties: crate::portfolio_state::purchases::PurchaseProperties,
    pub cash_growth: BTreeMap<AccountId, crate::portfolio_state::cash::CashGrowth>,
    pub usd_cash: Option<tax::ca::currency::usd_cash::Book>,
    pub cad_cash: Option<crate::portfolio_state::cad_cash::InvestmentCash>,
    pub cash_reserve: Option<BoundCashReserve>,
    pub acquisition_history: history::AcquisitionHistory,
}

/// Existing continuation reserve, stated in today's USD, held in an explicitly
/// identified currency account. Independent of an opening order's nominal
/// minimum cash constraint; installation changes no balance or cost.
#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
pub struct BoundCashReserve {
    pub account: AccountId,
    pub target_real_usd: f64,
    pub coverage: crate::portfolio_state::CashReserveCoverage,
}

impl PooledOpening {
    /// Bind every book field through explicit source names. No runtime UUID,
    /// tax cost, retired position or continuation contract is regenerated.
    pub fn named_binding_sha256(
        &self,
        names: &tax::custody_identity::Names,
    ) -> Result<String, String> {
        use sha2::{Digest, Sha256};
        names.validate()?;
        let Self {
            fund_history,
            custody,
            valuation,
            purchase_policies,
            purchase_properties,
            cash_growth,
            usd_cash,
            cad_cash,
            cash_reserve,
            acquisition_history,
        } = self;
        let policies = purchase_policies
            .iter()
            .map(|(id, value)| Ok((names.account(*id)?, value)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let properties = purchase_properties
            .iter()
            .map(|(id, value)| Ok((names.account(*id)?, value)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let growth = cash_growth
            .iter()
            .map(|(id, value)| Ok((names.account(*id)?, value)))
            .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
        let cash = usd_cash
            .as_ref()
            .map(|book| book.named_binding(names))
            .transpose()?;
        let cad = cad_cash
            .as_ref()
            .map(|cash| cash.named_binding(names))
            .transpose()?;
        let reserve = cash_reserve
            .as_ref()
            .map(|reserve| {
                let BoundCashReserve {
                    account,
                    target_real_usd,
                    coverage,
                } = reserve;
                Ok::<_, &'static str>((names.account(*account)?, target_real_usd, coverage))
            })
            .transpose()?;
        let bytes = bincode::serialize(&(
            "named-custody-opening-v9",
            fund_history.named_binding(names)?,
            custody.named_binding(names)?,
            valuation,
            policies,
            properties,
            growth,
            cash,
            cad,
            reserve,
            acquisition_history.named_binding(names)?,
        ))
        .map_err(|e| e.to_string())?;
        Ok(format!("{:x}", Sha256::digest(bytes)))
    }

    /// Commit to the complete execution state, including retired lot IDs and
    /// exact currency costs. This is an invocation identity, not a portable
    /// checkpoint decoder or a claim of cross-compilation UUID stability.
    pub fn binding_sha256(&self) -> Result<String, bincode::Error> {
        use sha2::{Digest, Sha256};
        let bytes = bincode::serialize(&("custody-opening-v7", self))?;
        Ok(format!("{:x}", Sha256::digest(bytes)))
    }
}

/// Adopted and executed opening books travel together. Reference construction
/// selects the adopted state explicitly; cloning scoring arguments must not
/// turn candidate losses or currency costs into the reference's starting point.
#[derive(Clone)]
pub struct PairedOpening {
    adopted: PooledOpening,
    executed: PooledOpening,
    named_identity: Option<CustodyIdentity>,
}

#[derive(Clone, Serialize)]
pub struct CustodyIdentity {
    pub adopted_sha256: String,
    pub executed_sha256: String,
    pub identity_scope: &'static str,
}
impl PairedOpening {
    pub fn new(adopted: PooledOpening, executed: PooledOpening) -> Result<Self, &'static str> {
        if adopted.valuation != executed.valuation
            || adopted.fund_history != executed.fund_history
            || adopted.purchase_policies != executed.purchase_policies
            || adopted.purchase_properties != executed.purchase_properties
            || adopted.cash_growth != executed.cash_growth
            || adopted.cash_reserve != executed.cash_reserve
            || adopted.acquisition_history != executed.acquisition_history
            || !adopted
                .custody
                .tax_accounts()
                .eq(executed.custody.tax_accounts())
            || match (&adopted.cad_cash, &executed.cad_cash) {
                (None, None) => false,
                (Some(a), Some(b)) => !a
                    .book()
                    .accounts()
                    .map(|(id, c)| (id, c.owner))
                    .eq(b.book().accounts().map(|(id, c)| (id, c.owner))),
                _ => true,
            }
            || match (&adopted.usd_cash, &executed.usd_cash) {
                (None, None) => false,
                (Some(a), Some(b)) => !a
                    .accounts()
                    .map(|(id, c)| (id, c.owner))
                    .eq(b.accounts().map(|(id, c)| (id, c.owner))),
                _ => true,
            }
        {
            return Err("paired openings differ in ownership, valuation or continuation contracts");
        }
        Ok(Self {
            adopted,
            executed,
            named_identity: None,
        })
    }
    pub fn with_names(
        mut self,
        adopted: &tax::custody_identity::Names,
        executed: &tax::custody_identity::Names,
    ) -> Result<Self, String> {
        if adopted.accounts != executed.accounts
            || adopted.members != executed.members
            || adopted
                .lots
                .iter()
                .any(|(id, name)| executed.lots.get(id) != Some(name))
        {
            return Err("paired custody names changed source identities".into());
        }
        self.named_identity = Some(CustodyIdentity {
            adopted_sha256: self.adopted.named_binding_sha256(adopted)?,
            executed_sha256: self.executed.named_binding_sha256(executed)?,
            identity_scope: "named_source_custody_v1",
        });
        Ok(self)
    }
    pub fn comparison_identity(&self) -> Result<CustodyIdentity, bincode::Error> {
        match &self.named_identity {
            Some(identity) => Ok(identity.clone()),
            None => Ok(CustodyIdentity {
                adopted_sha256: self.adopted.binding_sha256()?,
                executed_sha256: self.executed.binding_sha256()?,
                identity_scope: "exact_invocation_custody",
            }),
        }
    }
    pub fn adopted(&self) -> &PooledOpening {
        &self.adopted
    }
    pub fn executed(&self) -> &PooledOpening {
        &self.executed
    }
    pub fn for_reference(&self) -> Self {
        Self {
            adopted: self.adopted.clone(),
            executed: self.adopted.clone(),
            named_identity: self
                .named_identity
                .as_ref()
                .map(|identity| CustodyIdentity {
                    adopted_sha256: identity.adopted_sha256.clone(),
                    executed_sha256: identity.adopted_sha256.clone(),
                    identity_scope: identity.identity_scope,
                }),
        }
    }
}

/// One log-to-runtime boundary. A custody opening binds its accounts' owners,
/// its lots' properties and its purchase declarations BEFORE initializing the
/// opening's replacement history; its costs are the proved books' (each lot's
/// Canadian cost its share of its owner's pool, as the holdings projection
/// gives it), and a runner opens the proved books on the state, realizing
/// unless told otherwise ([`PortfolioState::opened_from_custody`]). Each loss
/// is matched as the law matches it, the US's at once and Canada's at the end
/// of the period after it (ITA s. 54), from the purchases the opening's
/// history and the path make, a spouse's included, and the books defer it.
/// Live and replayed paths use this same opening state.
pub fn initial_state(
    log: &EventLog,
    start: Option<Date>,
    pooled: Option<PooledOpening>,
) -> Result<PortfolioState, portfolio::PortfolioError> {
    initial_state_routed(
        log,
        start,
        pooled,
        &crate::account_market::FundRoutes::default(),
    )
}

/// [`initial_state`] for a plan that routes accounts to their own funds or
/// credits them: its routes are bound before the opening trades are matched,
/// so a routed sleeve is its fund's from the first trade.
pub fn initial_state_routed(
    log: &EventLog,
    start: Option<Date>,
    pooled: Option<PooledOpening>,
    routes: &crate::account_market::FundRoutes,
) -> Result<PortfolioState, portfolio::PortfolioError> {
    initial_state_with_opening_books(log, start, pooled, routes, false)
}

/// The same admitted opening for a read-only pretrade inspection. Keep proved
/// books at the opening boundary so the existing matcher posts each observed
/// replacement to them before inspection, without starting a runner.
pub fn initial_state_for_pretrade(
    log: &EventLog,
    start: Date,
    pooled: PooledOpening,
) -> Result<PortfolioState, portfolio::PortfolioError> {
    initial_state_with_opening_books(
        log,
        Some(start),
        Some(pooled),
        &crate::account_market::FundRoutes::default(),
        true,
    )
}

fn initial_state_with_opening_books(
    log: &EventLog,
    start: Option<Date>,
    pooled: Option<PooledOpening>,
    routes: &crate::account_market::FundRoutes,
    opening_books: bool,
) -> Result<PortfolioState, portfolio::PortfolioError> {
    let invalid = |message: &str| {
        portfolio::PortfolioError::from(portfolio::error::ProjectionError::MissingPrerequisite(
            message.into(),
        ))
    };
    let mut holdings = portfolio::project_holdings(log).map_err(portfolio::PortfolioError::from)?;
    if pooled.is_none() {
        // The loader and opening-trade cash remainder use one SYNTH_BONDS
        // unit per dollar as a cash proxy. Exchange only these modeled units
        // for the index's shares before pricing. Keep both total costs, lot
        // identity and source log intact. Never rescale bound custody.
        let price = rust_decimal::Decimal::from(portfolio::units::SYNTHETIC_SHARE_PRICE);
        for account in holdings.per_account.values_mut() {
            for lot in &mut account.lots {
                if lot.symbol.as_str() == "SYNTH_BONDS"
                    && lot.purchased_at.is_none()
                    && lot.market_unit_price.amount() == rust_decimal::Decimal::ONE
                    && lot.us_basis.amount() == lot.quantity.amount()
                {
                    lot.quantity = domain::quantity::Quantity::new(lot.quantity.amount() / price);
                    lot.market_unit_price = domain::currency::Currency::new(price);
                }
            }
        }
    }
    let accounts = events::project(log, &portfolio::AccountProjection, None)
        .map_err(portfolio::PortfolioError::from)?;
    let mut state = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
    let mut source = None;
    if let Some(input) = pooled {
        input
            .acquisition_history
            .validate_executed(log, start)
            .map_err(|message| invalid(&message))?;
        // The history of a custody opening is always installed, so a loss its
        // reports and declarations do not cover is known to be unresolved.
        state
            .install_original_acquisition_history(input.acquisition_history.clone().of_opening(
                input.custody.clone(),
                start.ok_or_else(|| invalid("a custody opening needs a dated horizon"))?,
            ))
            .map_err(invalid)?;
        if input.usd_cash.is_none()
            && input.cad_cash.is_none()
            && input.cash_growth.values().any(|contract| {
                *contract == crate::portfolio_state::cash::CashGrowth::ConstantNominal
            })
        {
            return Err(invalid(
                "nominal cash in pooled accounting requires its source currency cost book",
            ));
        }
        let at = start.ok_or_else(|| invalid("pooled opening needs a dated horizon"))?;
        if input.valuation.usd_price_level() != rust_decimal::Decimal::ONE {
            return Err(invalid(
                "opening holdings must be nominal at the plan-date numeraire",
            ));
        }
        // A country taxes what arises in a TFSA, a 529 plan or an HSA: one
        // the book does not bind would sell with its gains taxed nowhere.
        if accounts.iter().any(|(id, account)| {
            account.account_type != AccountType::Cash
                && !tax::treatment::BOTH
                    .iter()
                    .all(|t| t.shelters(account.account_type))
                && !matches!(
                    account.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                )
                && input.custody.custody_owner(*id).is_err()
        }) {
            return Err(invalid(
                "pooled opening requires every TFSA, 529 plan or HSA bound in its book",
            ));
        }
        // The custody must be the log's: every lot holding shares bound, at
        // the units it holds.
        input.custody.check_custody(&holdings).map_err(invalid)?;
        for (id, owner) in input.custody.tax_accounts() {
            let account = accounts
                .get(&id)
                .ok_or_else(|| invalid("source book account is missing from the log"))?;
            if account.tax_attribution != domain::tax_attribution::TaxAttribution::SoleOwner(owner)
                || !input.purchase_properties.contains_key(&id)
                || !input.purchase_policies.contains_key(&id)
            {
                return Err(invalid(
                    "pooled opening requires matching ownership and complete future purchase declarations",
                ));
            }
        }
        state
            .install_cash_growth(&input.cash_growth)
            .map_err(invalid)?;
        state.set_tax_fx_pinned(false);
        state.set_cad_to_usd(Some(domain::currency::ExchangeRate::new(
            input.valuation.cad_to_usd(),
            Timestamp::from_date(at),
        )));
        state
            .install_purchase_policies(&input.purchase_policies)
            .map_err(invalid)?;
        let properties = custody_properties(
            &input.custody,
            &input.purchase_properties,
            &holdings,
            &accounts,
        )
        .map_err(invalid)?;
        state
            .check_purchase_properties(&input.purchase_properties)
            .map_err(invalid)?;
        state
            .install_opening_fund_history(&input.fund_history, at, &|_, _, symbol| {
                properties
                    .get(symbol)
                    .map(|(_, scale)| *scale)
                    .ok_or("opening fund lot has no declared property")
            })
            .map_err(invalid)?;
        if input.usd_cash.is_some() || input.cad_cash.is_some() {
            let owners = accounts
                .iter()
                .filter_map(|(id, account)| match account.tax_attribution {
                    domain::tax_attribution::TaxAttribution::SoleOwner(owner) => Some((*id, owner)),
                    _ => None,
                })
                .collect();
            state
                .install_currency_cash_books(input.usd_cash, input.cad_cash, &owners)
                .map_err(invalid)?;
        }
        if let Some(reserve) = input.cash_reserve {
            state
                .install_bound_cash_reserve(
                    reserve.account,
                    reserve.target_real_usd,
                    reserve.coverage,
                )
                .map_err(invalid)?;
        }
        state.keep_custody_books(
            properties
                .into_iter()
                .map(|(symbol, (property, _))| (symbol, property))
                .collect(),
        );
        source = Some(input.custody);
    }
    state.bind_fund_routes(routes);
    state.bind_index_quotes().map_err(invalid)?;
    seed_with_policy(
        &mut state,
        log,
        &accounts,
        start,
        source.as_ref(),
        opening_books,
    )?;
    Ok(state)
}

/// The property each security held, or named for a future purchase, in an
/// account Canada pools in is, as the opening declares it, with its shares
/// per native unit: one property a security, and one security a property, so
/// the books key each owner's pool by the security (ITA s. 47(1)). Each lot
/// of every ordinary account must be bound. An account Canada shelters keeps
/// each lot's cost on its own, so what it names its securities does not
/// count.
fn custody_properties(
    custody: &tax::custody::Custody,
    purchases: &crate::portfolio_state::purchases::PurchaseProperties,
    holdings: &portfolio::Holdings,
    accounts: &BTreeMap<AccountId, portfolio::Account>,
) -> Result<BTreeMap<domain::symbol::Symbol, (String, rust_decimal::Decimal)>, &'static str> {
    let mut named = BTreeMap::new();
    let mut name = |symbol: &domain::symbol::Symbol,
                    property: &str,
                    scale: rust_decimal::Decimal|
     -> Result<(), &'static str> {
        match named.insert(symbol.clone(), (property.to_owned(), scale)) {
            Some(was) if was != (property.to_owned(), scale) => {
                Err("a security is declared two properties or unit scales")
            }
            _ => Ok(()),
        }
    };
    let pools = |id: &AccountId| {
        accounts
            .get(id)
            .is_some_and(|a| tax::custody::pools_canadian_cost(a.account_type))
    };
    for (id, held) in holdings.per_account.iter().filter(|(id, _)| pools(id)) {
        if custody.custody_owner(*id).is_err() {
            if accounts.get(id).is_some_and(|a| {
                matches!(
                    a.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                )
            }) && held.lots.iter().any(|lot| !lot.quantity.amount().is_zero())
            {
                return Err("an ordinary account's lots are not bound in the opening custody");
            }
            continue;
        }
        for lot in held
            .lots
            .iter()
            .filter(|lot| !lot.quantity.amount().is_zero())
        {
            let (property, scale) = custody.property_units(*id, lot.id)?;
            name(&lot.symbol, property, scale)?;
        }
    }
    for declared in purchases
        .iter()
        .filter_map(|(id, declared)| pools(id).then_some(declared))
    {
        for (symbol, property) in declared {
            name(symbol, &property.property, property.shares_per_native_unit)?;
        }
    }
    let mut securities = BTreeMap::new();
    for (symbol, (property, _)) in &named {
        if securities.insert(property, symbol).is_some() {
            return Err("two securities are declared one property");
        }
    }
    Ok(named)
}

// Frozen v1 binary shape. Adding exact custody to the runtime SellLine must
// neither reinterpret nor rewrite historical/frozen opening-sale payloads.
#[derive(Serialize, Deserialize)]
struct OpeningSaleV1 {
    account: AccountId,
    owner: MemberId,
    line: SellLineV1,
    valuation: AccountingValuation,
}
#[derive(Serialize, Deserialize)]
struct SellLineV1 {
    lot_id: LotId,
    quantity: f64,
    unit_proceeds: f64,
    tax: crate::realization::legacy::Tax,
}

impl From<&OpeningSale> for OpeningSaleV1 {
    fn from(sale: &OpeningSale) -> Self {
        Self {
            account: sale.account,
            owner: sale.owner,
            valuation: sale.valuation,
            line: SellLineV1 {
                lot_id: sale.line.lot_id,
                quantity: sale.line.quantity,
                unit_proceeds: sale.line.unit_proceeds,
                tax: (&sale.line.tax).into(),
            },
        }
    }
}

impl From<OpeningSaleV1> for OpeningSale {
    fn from(sale: OpeningSaleV1) -> Self {
        Self {
            account: sale.account,
            owner: sale.owner,
            valuation: sale.valuation,
            line: SellLine {
                lot_id: sale.line.lot_id,
                quantity: sale.line.quantity,
                exact_quantity: None,
                acb_transaction: None,
                unit_proceeds: sale.line.unit_proceeds,
                tax: sale.line.tax.into(),
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpeningSale {
    pub account: AccountId,
    pub owner: MemberId,
    pub line: SellLine,
    pub valuation: AccountingValuation,
}

#[derive(Serialize, Deserialize)]
struct OpeningSaleV3 {
    account: AccountId,
    owner: MemberId,
    line: crate::realization::legacy::Line,
    valuation: AccountingValuation,
}
impl From<&OpeningSale> for OpeningSaleV3 {
    fn from(s: &OpeningSale) -> Self {
        Self {
            account: s.account,
            owner: s.owner,
            line: (&s.line).into(),
            valuation: s.valuation,
        }
    }
}
impl From<OpeningSaleV3> for OpeningSale {
    fn from(s: OpeningSaleV3) -> Self {
        Self {
            account: s.account,
            owner: s.owner,
            line: s.line.into(),
            valuation: s.valuation,
        }
    }
}

impl OpeningSale {
    pub fn encode(&self, id: EventId, at: Timestamp, actor: Actor) -> EventEnvelope {
        if self.line.tax.us_short_term_loss_as_long_term != 0. {
            events::encode_payload(self, VARIANT.into(), 4, id, at, at, actor)
        } else if self.line.acb_transaction.is_some() {
            events::encode_payload(
                &OpeningSaleV3::from(self),
                VARIANT.into(),
                AUDITED_SALE_VERSION,
                id,
                at,
                at,
                actor,
            )
        } else if self.line.exact_quantity.is_some() {
            events::encode_payload(
                &v2::Sale::from(self),
                VARIANT.into(),
                EXACT_SALE_VERSION,
                id,
                at,
                at,
                actor,
            )
        } else {
            events::encode_payload(
                &OpeningSaleV1::from(self),
                VARIANT.into(),
                VERSION,
                id,
                at,
                at,
                actor,
            )
        }
    }

    pub fn decode(env: &EventEnvelope) -> Result<Self, events::CodecError> {
        if env.variant != VARIANT {
            return Err(events::CodecError::UnknownVariant(env.variant.clone()));
        }
        match env.schema_version {
            VERSION => {
                events::decode_payload::<OpeningSaleV1>(env, VARIANT, VERSION).map(Into::into)
            }
            EXACT_SALE_VERSION => {
                events::decode_payload::<v2::Sale>(env, VARIANT, EXACT_SALE_VERSION).map(Into::into)
            }
            AUDITED_SALE_VERSION => {
                events::decode_payload::<OpeningSaleV3>(env, VARIANT, AUDITED_SALE_VERSION)
                    .map(Into::into)
            }
            _ => events::decode_payload(env, VARIANT, 4),
        }
    }

    fn validate(&self, at: Date, accounts: &BTreeMap<AccountId, portfolio::Account>) -> bool {
        use rust_decimal::{
            Decimal,
            prelude::{FromPrimitive, ToPrimitive},
        };
        accounts.get(&self.account).is_some_and(|account| {
            matches!(
                account.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) && account.tax_attribution
                == domain::tax_attribution::TaxAttribution::SoleOwner(self.owner)
        }) && self.line.quantity.is_finite()
            && self.line.quantity > 0.
            && self.line.exact_quantity.is_none_or(|q| {
                q.amount() > Decimal::ZERO
                    && (q.amount().to_f64() == Some(self.line.quantity)
                        || Some(q.amount()) == Decimal::from_f64(self.line.quantity))
            })
            && self.line.unit_proceeds.is_finite()
            && self.line.unit_proceeds >= 0.
            && self.line.tax.valid_us_character()
            && self.line.tax.ca_gain.is_finite()
            && self.line.tax.acquired_at <= at
            && self
                .line
                .tax
                .purchased_at
                .is_none_or(|purchased| purchased <= at)
            && !self.line.tax.symbol.as_str().trim().is_empty()
            && matches!(
                self.line.tax.us_facet,
                TaxFacet::RealizedSTCGUS | TaxFacet::RealizedLTCGUS
            )
    }
}

const PURCHASE_VARIANT: &str = "OpeningExecution::Purchase";

/// Actual proposed buy, distinct from the Buy events reconstructing a snapshot.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpeningPurchase {
    pub account: AccountId,
    pub lot_id: LotId,
    pub symbol: domain::symbol::Symbol,
    pub quantity: f64,
    pub valuation: AccountingValuation,
}
impl OpeningPurchase {
    pub fn encode(&self, id: EventId, at: Timestamp, actor: Actor) -> EventEnvelope {
        events::encode_payload(self, PURCHASE_VARIANT.into(), VERSION, id, at, at, actor)
    }
    pub fn decode(env: &EventEnvelope) -> Result<Self, events::CodecError> {
        if env.variant != PURCHASE_VARIANT {
            return Err(events::CodecError::UnknownVariant(env.variant.clone()));
        }
        events::decode_payload(env, PURCHASE_VARIANT, VERSION)
    }
    fn validate(&self, at: Date, book: &PortfolioState) -> bool {
        self.quantity.is_finite()
            && self.quantity > 0.
            && !self.symbol.as_str().trim().is_empty()
            && book.account(&self.account).is_some_and(|account| {
                matches!(
                    account.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                ) && account.lots_iter().any(|lot| {
                    lot.id == self.lot_id
                        && lot.symbol == self.symbol
                        && lot.quantity == self.quantity
                        && lot.purchased_at == Some(at)
                })
            })
    }
}

/// Bind all receipts before mutating state. The adopted reference log has no
/// proposed-sale receipts; it cannot inherit the candidate's losses through
/// shared scoring arguments. A reconstructed snapshot Buy is never inspected.
pub fn seed(
    book: &mut PortfolioState,
    log: &EventLog,
    accounts: &BTreeMap<AccountId, portfolio::Account>,
    start: Option<Date>,
) -> Result<(), portfolio::PortfolioError> {
    seed_with_policy(book, log, accounts, start, None, false)
}

/// `source`: the opening's custody, which its opening sales and purchases are
/// checked against.
fn seed_with_policy(
    book: &mut PortfolioState,
    log: &EventLog,
    accounts: &BTreeMap<AccountId, portfolio::Account>,
    start: Option<Date>,
    source: Option<&tax::custody::Custody>,
    opening_books: bool,
) -> Result<(), portfolio::PortfolioError> {
    let invalid = |message: &str| {
        portfolio::PortfolioError::from(portfolio::error::ProjectionError::MissingPrerequisite(
            message.into(),
        ))
    };
    let mut funded_accounts = BTreeSet::new();
    let mut funded_investments = BTreeSet::new();
    let sources = portfolio::broker_cash::openings(log).map_err(invalid)?;
    for env in log.iter().filter(|env| env.variant == cash::VARIANT) {
        let receipt = cash::FundingReceipt::decode(env)
            .map_err(|_| invalid("invalid opening cash funding receipt"))?;
        receipt.validate().map_err(invalid)?;
        let currency = book
            .usd_cash_book()
            .ok_or_else(|| invalid("opening cash funding requires its executed currency book"))?;
        let held = currency.custody(receipt.cash_account).map_err(invalid)?;
        let source_matches = sources.iter().any(|source| {
            source.investment_account == receipt.investment_account
                && source.cash_account == receipt.cash_account
                && source.owner == receipt.owner
                && source.units == receipt.opening
        });
        if start != Some(env.occurred_at.date())
            || !source_matches
            || !funded_accounts.insert(receipt.cash_account)
            || !funded_investments.insert(receipt.investment_account)
            || held.units != receipt.closing
            || held.owner != receipt.owner
            || Some(receipt.valuation.cad_to_usd()) != book.cad_to_usd().map(|rate| rate.rate())
            || !accounts
                .get(&receipt.investment_account)
                .is_some_and(|account| {
                    matches!(
                        account.account_type,
                        AccountType::Taxable | AccountType::CaNonRegistered
                    ) && account.tax_attribution
                        == domain::tax_attribution::TaxAttribution::SoleOwner(receipt.owner)
                })
        {
            return Err(invalid(
                "opening funding differs from the executed source custody",
            ));
        }
    }
    for source in sources {
        let currency = book
            .usd_cash_book()
            .ok_or_else(|| invalid("broker cash source requires its currency cost book"))?;
        let held = currency.custody(source.cash_account).map_err(invalid)?;
        if start != Some(source.opening_at)
            || held.owner != source.owner
            || (!funded_accounts.contains(&source.cash_account) && held.units != source.units)
            || !accounts.get(&source.investment_account).is_some_and(|a| {
                matches!(
                    a.account_type,
                    AccountType::Taxable | AccountType::CaNonRegistered
                ) && a.tax_attribution
                    == domain::tax_attribution::TaxAttribution::SoleOwner(source.owner)
            })
        {
            return Err(invalid("broker cash source differs from opening custody"));
        }
    }
    use rust_decimal::prelude::ToPrimitive;
    // What the books hold after the opening, which each sale's record is
    // checked against.
    let holdings = match source {
        Some(_) => portfolio::project_holdings(log).map_err(portfolio::PortfolioError::from)?,
        None => Default::default(),
    };
    let mut records = Vec::new();
    let mut purchases = Vec::new();
    let mut seen = BTreeSet::<(AccountId, LotId)>::new();
    let mut seen_purchases = BTreeSet::new();
    for env in log
        .iter()
        .filter(|env| env.variant.starts_with("OpeningExecution::"))
    {
        let at = env.occurred_at.date();
        if Some(at) != start {
            return Err(invalid("misdated opening execution receipt"));
        }
        if env.variant == cash::VARIANT {
            continue;
        }
        if env.variant == PURCHASE_VARIANT {
            let buy = OpeningPurchase::decode(env)?;
            if !buy.validate(at, book)
                || seen.contains(&(buy.account, buy.lot_id))
                || !seen_purchases.insert((buy.account, buy.lot_id))
            {
                return Err(invalid(
                    "opening purchase differs from its new lot or is duplicated",
                ));
            }
            purchases.push((buy, at));
        } else {
            let sale = OpeningSale::decode(env)?;
            if !purchases.is_empty()
                || !sale.validate(at, accounts)
                || !seen.insert((sale.account, sale.line.lot_id))
            {
                return Err(invalid(
                    "invalid, duplicate or unordered opening sale receipt",
                ));
            }
            // A sale's cost was taken on the proved books when it was made;
            // no sale is audited against a pooled cost book any more.
            if sale.line.acb_transaction.is_some() {
                return Err(invalid(
                    "an opening sale audited on a pooled cost book is no longer supported",
                ));
            }
            if let Some(source) = source
                && (source.tax_owner(sale.account).map_err(invalid)? != sale.owner
                    || source
                        .native_position(sale.account, sale.line.lot_id)
                        .map_err(invalid)?
                        .0
                        != &sale.line.tax.symbol
                    || sale.line.exact_quantity.is_none()
                    || sale.valuation.usd_price_level()
                        != book.accounting_valuation().usd_price_level()
                    || sale.valuation.cad_to_usd().to_f64() != Some(book.tax_cad_to_usd()))
            {
                return Err(invalid(
                    "a custody opening's sale requires its custody identity, exact shares and source valuation",
                ));
            }
            if let Some(source) = source {
                audit_receipt(source, &sale, &holdings).map_err(invalid)?;
            }
            records.push((sale, at));
        }
    }
    // Every sale the books made has its receipt.
    if let Some(source) = source
        && source
            .booked_sales()
            .any(|((account, lot), _)| !seen.contains(&(account, lot)))
    {
        return Err(invalid("an opening sale the books made has no receipt"));
    }
    if source.is_some() {
        for (buy, _) in &purchases {
            if buy.valuation.usd_price_level() != book.accounting_valuation().usd_price_level()
                || buy.valuation.cad_to_usd().to_f64() != Some(book.tax_cad_to_usd())
            {
                return Err(invalid(
                    "a custody opening's purchase valuation differs from its source",
                ));
            }
        }
    }
    // A loss is matched as the law matches it, at the end of the period
    // after it in Canada (ITA s. 54), from the purchases the opening's
    // history and the path make, a spouse's included; the proved books
    // defer it into the pool. A plan whose marriages cannot be read matches
    // each owner's own.
    if let Ok(Some(household)) = events::project(log, &plan::HouseholdProjection, None) {
        let _ = book.bind_unbound_replacement_household(&household);
    }
    // Opening loss matches must reach the same proved books as later trades.
    // The holdings already contain the executed purchases; open them before
    // the journal posts matches so their basis changes are taken only once.
    if opening_books {
        if !book.opened_from_custody() {
            return Err(invalid(
                "pretrade requires admitted custody on proved books",
            ));
        }
        book.open_proved_books(true);
    }
    book.initialize_opening_executions(&records, &purchases)
        .map_err(invalid)
}

/// Recompute an opening sale's receipt from the sale the proved books made
/// (`tax::custody::BookedSale`), and check that sale against what the books
/// hold after it: its shares, its gain in each country (the proceeds less
/// the cost each country's record gave up, in cents) and its proceeds must
/// be the books', and a lot left holding shares must have given up its US
/// basis as the books do, its part of the lot's cost before the sale rounded
/// down. Restores the checks a receipt had against its executed source book.
fn audit_receipt(
    source: &tax::custody::Custody,
    sale: &OpeningSale,
    after: &portfolio::Holdings,
) -> Result<(), &'static str> {
    use rust_decimal::prelude::ToPrimitive;
    let differs = "an opening receipt differs from the sale the books made";
    let booked = source
        .booked_sale(sale.account, sale.line.lot_id)
        .ok_or("an opening receipt names no sale the books made")?;
    let units = sale
        .line
        .exact_quantity
        .and_then(|q| portfolio::units::to_share_units(q.amount()));
    let us_gain = (booked.proceeds as f64 - booked.us_basis as f64) / 100.0;
    let ca_gain = ((rust_decimal::Decimal::from(booked.ca_proceeds)
        - rust_decimal::Decimal::from(booked.ca_basis))
        / rust_decimal::Decimal::ONE_HUNDRED)
        .to_f64();
    let proceeds = sale.line.unit_proceeds * sale.line.quantity * 100.0;
    if units != Some(booked.units)
        || sale.line.tax.us_gain != us_gain
        || Some(sale.line.tax.ca_gain) != ca_gain
        || (proceeds - booked.proceeds as f64).abs().is_nan()
        || (proceeds - booked.proceeds as f64).abs() >= 0.5
    {
        return Err(differs);
    }
    // The lot's US basis is its own (Pub. 550): what is left of it holds the
    // rest of the cost it had, so the sale's part of the whole is the books'.
    let left = after
        .per_account
        .get(&sale.account)
        .and_then(|held| held.lots.iter().find(|lot| lot.id == sale.line.lot_id));
    if let Some(left) = left
        && let Some(shares) = portfolio::units::to_share_units(left.quantity.amount())
        && shares > 0
    {
        let basis = (left.us_basis.amount() * rust_decimal::Decimal::ONE_HUNDRED)
            .round()
            .to_u64()
            .ok_or(differs)?;
        let whole = u128::from(basis) + u128::from(booked.us_basis);
        let given =
            whole * u128::from(booked.units) / (u128::from(shares) + u128::from(booked.units));
        if given != u128::from(booked.us_basis) {
            return Err(differs);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portfolio_state::purchases::{Instrument, PurchasePolicy};
    use domain::{asset_class::AssetClass, symbol::Symbol, tax_attribution::TaxAttribution};
    use rust_decimal::Decimal;

    fn at(day: u32) -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, 6, day).unwrap())
    }
    fn actor() -> Actor {
        Actor::System(events::SystemActor::InitialPlanIngest)
    }
    fn fixture() -> (
        PortfolioState,
        EventLog,
        BTreeMap<AccountId, portfolio::Account>,
        OpeningSale,
    ) {
        let mut book = PortfolioState::new(980., 1.);
        let account = *book.accounts().next().unwrap().0;
        let owner = MemberId::new();
        let mut log = EventLog::in_memory();
        log.append(portfolio::build_account_event(
            &portfolio::AccountEvent::Opened {
                id: account,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::Taxable,
                brokerage: None,
                opened_at: at(1).date(),
                currency: domain::currency::CurrencyFacet::Usd,
            },
            EventId::new(),
            at(1),
            actor(),
        ))
        .unwrap();
        let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
        book.install_purchase_policies(&BTreeMap::from([(
            account,
            PurchasePolicy {
                equity: BTreeMap::from([(
                    Symbol::new("VTI"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 100.,
                    },
                )]),
                bond: BTreeMap::from([(
                    Symbol::new("VGSH"),
                    Instrument {
                        fraction: 1.,
                        opening_price_usd: 100.,
                    },
                )]),
            },
        )]))
        .unwrap();
        let sale = OpeningSale {
            account,
            owner,
            line: SellLine {
                lot_id: LotId::new(),
                exact_quantity: None,
                acb_transaction: None,
                quantity: 100.,
                unit_proceeds: 98.,
                tax: crate::realization::SoldLotTax {
                    symbol: Symbol::new("VGSH"),
                    acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                    purchased_at: Some(Date::from_ymd(2020, 1, 1).unwrap()),
                    us_short_term_loss_as_long_term: 0.,
                    us_facet: TaxFacet::RealizedLTCGUS,
                    us_gain: -200.,
                    ca_gain: -300.,
                },
            },
            valuation: AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
        };
        (book, log, accounts, sale)
    }

    #[test]
    fn opening_cash_proxy_takes_index_units_without_changing_custody_or_cost() {
        use domain::{currency::Currency, quantity::Quantity};
        let (_, mut log, _, sale) = fixture();
        let account = sale.account;
        let cash = LotId::new();
        let other = AccountId::new();
        let owner = MemberId::new();
        log.append(portfolio::build_account_event(
            &portfolio::AccountEvent::Opened {
                id: other,
                legal_owners: BTreeSet::from([owner]),
                tax_attribution: TaxAttribution::SoleOwner(owner),
                account_type: AccountType::RothIra,
                brokerage: None,
                opened_at: at(1).date(),
                currency: domain::currency::CurrencyFacet::Usd,
            },
            EventId::new(),
            at(1),
            actor(),
        ))
        .unwrap();
        for (account, lot_id, quantity, price) in
            [(account, cash, 250, 1), (other, LotId::new(), 2, 100)]
        {
            log.append(portfolio::build_trade_event(
                &portfolio::TradeEvent::OpeningLot {
                    account,
                    symbol: Symbol::new("SYNTH_BONDS"),
                    lot_id,
                    quantity: Quantity::new(Decimal::from(quantity)),
                    us_basis: Currency::new(Decimal::from(quantity * price)),
                    ca_cost: Currency::new(Decimal::from(375)),
                    market_unit_price: Currency::new(Decimal::from(price)),
                },
                EventId::new(),
                at(1),
                actor(),
            ))
            .unwrap();
        }
        let state = initial_state(&log, Some(at(1).date()), None).unwrap();
        let lot = state
            .account(&account)
            .unwrap()
            .lots_iter()
            .find(|l| l.id == cash)
            .unwrap();
        assert_eq!(lot.quantity, 2.5);
        assert_eq!(lot.quantity * lot.basis.us_per_unit, 250.);
        assert_eq!(lot.quantity * lot.basis.ca_per_unit, 375.);
        assert_eq!(state.total_balance(), 450.);
        let source = portfolio::project_holdings(&log).unwrap();
        let proxy = source.per_account[&account]
            .lots
            .iter()
            .find(|l| l.id == cash)
            .unwrap();
        assert_eq!(proxy.quantity.amount(), Decimal::from(250));
        assert_eq!(proxy.market_unit_price.amount(), Decimal::ONE);
    }

    fn acquire(book: &mut PortfolioState, account: AccountId) -> (f64, f64) {
        let mut counter = 0;
        let ids = book.apply_rebalance_with_acquisitions(
            &account,
            500.,
            0.,
            at(2).date(),
            17,
            &mut counter,
        );
        assert_eq!(ids.len(), 1);
        // The US decides as soon as both trades are past; Canada once the
        // period has ended, on July 2, from what is held then.
        book.capture_rebalance_acquisitions(account, AssetClass::Bond, ids, at(2).date());
        let us = book
            .take_acquisition_reversals()
            .iter()
            .map(|r| r.amount)
            .sum();
        book.settle_unbound_canada(Date::from_ymd(2026, 7, 2).unwrap());
        let ca = book
            .take_acquisition_reversals()
            .iter()
            .map(|r| r.amount)
            .sum();
        (us, ca)
    }

    fn proposed_buy(book: &mut PortfolioState, account: AccountId) -> OpeningPurchase {
        let ids =
            book.apply_rebalance_with_acquisitions(&account, 500., 0., at(1).date(), 41, &mut 0);
        assert_eq!(ids.len(), 1);
        OpeningPurchase {
            account,
            lot_id: ids[0],
            symbol: Symbol::new("VGSH"),
            quantity: 5.,
            valuation: book.accounting_valuation(),
        }
    }

    #[test]
    fn explicit_opening_buys_match_losses_but_reconstructed_positions_do_not() {
        let (mut candidate, mut log, accounts, sale) = fixture();
        let purchase = proposed_buy(&mut candidate, sale.account);
        let mut reference = candidate.clone();
        seed(&mut reference, &log, &accounts, Some(at(1).date())).unwrap();
        log.append(sale.encode(EventId::new(), at(1), actor()))
            .unwrap();
        let env = purchase.encode(EventId::new(), at(1), actor());
        assert_eq!(OpeningPurchase::decode(&env).unwrap(), purchase);
        log.append(env).unwrap();
        seed(&mut candidate, &log, &accounts, Some(at(1).date())).unwrap();
        assert_eq!(candidate.total_balance(), reference.total_balance());
        let lot = candidate
            .account(&sale.account)
            .unwrap()
            .bond
            .lots
            .iter()
            .find(|lot| lot.id == purchase.lot_id)
            .unwrap();
        assert_eq!(lot.quantity, 5.);
        assert_eq!(lot.basis.us_per_unit, 102.);
        // Canada decides once the period has ended, on July 2, from what is
        // held then (ITA s. 54(b)).
        let ca_basis = lot.basis.ca_per_unit;
        candidate.settle_unbound_canada(Date::from_ymd(2026, 7, 2).unwrap());
        let lot = candidate
            .account(&sale.account)
            .unwrap()
            .bond
            .lots
            .iter()
            .find(|lot| lot.id == purchase.lot_id)
            .unwrap();
        let original_ca_basis = reference
            .account(&sale.account)
            .unwrap()
            .bond
            .lots
            .iter()
            .find(|lot| lot.id == purchase.lot_id)
            .unwrap()
            .basis
            .ca_per_unit;
        assert_eq!(ca_basis, original_ca_basis);
        assert_eq!(lot.basis.ca_per_unit, original_ca_basis + 3.);
        assert_eq!(lot.purchased_at, Some(at(1).date()));
        assert_eq!(lot.acquired_at, sale.line.tax.acquired_at);
        let reversals = candidate.take_acquisition_reversals();
        assert_eq!(reversals.len(), 2);
        assert_eq!(reversals.iter().map(|r| r.amount).sum::<f64>(), 25.);
        assert!(reference.take_acquisition_reversals().is_empty());
        assert!(candidate.take_acquisition_reversals().is_empty());
    }

    /// A plan's fund routes are bound at the opening (`initial_state_routed`),
    /// before its trades are matched, so an opening trade matches as they say.
    /// One owner's taxable account sells 10 shares of the model's bond sleeve
    /// at a $200 loss at the opening, and another, whose bond sleeve the plan
    /// routes to a named fund, buys 10 of its own. Routed, the purchase is of
    /// that fund and replaces nothing; unrouted, it is the model's sleeve and
    /// replaces the whole loss.
    #[test]
    fn an_opening_trade_matches_as_the_plans_routes_say() {
        use domain::{currency::Currency, quantity::Quantity};
        for (routed, deferred) in [(true, 0.), (false, 200.)] {
            let owner = MemberId::new();
            let (sold, bought) = (AccountId::new(), AccountId::new());
            let mut log = EventLog::in_memory();
            let mut holdings = portfolio::Holdings::default();
            let bought_lot = LotId::new();
            for (id, lot, on) in [
                (sold, LotId::new(), Date::from_ymd(2020, 1, 1).unwrap()),
                (bought, bought_lot, at(1).date()),
            ] {
                log.append(portfolio::build_account_event(
                    &portfolio::AccountEvent::Opened {
                        id,
                        legal_owners: BTreeSet::from([owner]),
                        tax_attribution: TaxAttribution::SoleOwner(owner),
                        account_type: AccountType::Taxable,
                        brokerage: None,
                        opened_at: at(1).date(),
                        currency: domain::currency::CurrencyFacet::Usd,
                    },
                    EventId::new(),
                    at(1),
                    actor(),
                ))
                .unwrap();
                holdings.per_account.insert(
                    id,
                    portfolio::AccountHoldings {
                        cash: Currency::zero(),
                        lots: vec![portfolio::Lot {
                            id: lot,
                            symbol: Symbol::new("SYNTH_BONDS"),
                            quantity: Quantity::new(Decimal::from(10)),
                            us_basis: Currency::from_f64(980.),
                            ca_cost: Currency::from_f64(980.),
                            market_unit_price: Currency::from_f64(98.),
                            acquired_at: on,
                            purchased_at: Some(on),
                        }],
                    },
                );
            }
            let accounts = events::project(&log, &portfolio::AccountProjection, None).unwrap();
            let mut book = PortfolioState::from_holdings_with_accounts(&holdings, &accounts);
            let routes = if routed {
                crate::account_market::FundRoutes::new([], [(bought, false)])
            } else {
                Default::default()
            };
            let sale = OpeningSale {
                account: sold,
                owner,
                line: SellLine {
                    lot_id: LotId::new(),
                    exact_quantity: None,
                    acb_transaction: None,
                    quantity: 10.,
                    unit_proceeds: 78.,
                    tax: crate::realization::SoldLotTax {
                        symbol: Symbol::new("SYNTH_BONDS"),
                        acquired_at: Date::from_ymd(2020, 1, 1).unwrap(),
                        purchased_at: Some(Date::from_ymd(2020, 1, 1).unwrap()),
                        us_short_term_loss_as_long_term: 0.,
                        us_facet: TaxFacet::RealizedLTCGUS,
                        us_gain: -200.,
                        ca_gain: -200.,
                    },
                },
                valuation: AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
            };
            let purchase = OpeningPurchase {
                account: bought,
                lot_id: bought_lot,
                symbol: Symbol::new("SYNTH_BONDS"),
                quantity: 10.,
                valuation: book.accounting_valuation(),
            };
            log.append(sale.encode(EventId::new(), at(1), actor()))
                .unwrap();
            log.append(purchase.encode(EventId::new(), at(1), actor()))
                .unwrap();
            // What `initial_state_routed` does, on a book built by hand.
            book.bind_fund_routes(&routes);
            seed(&mut book, &log, &accounts, Some(at(1).date())).unwrap();
            let us: f64 = book
                .take_acquisition_reversals()
                .iter()
                .map(|r| r.amount)
                .sum();
            assert_eq!(us, deferred, "routed: {routed}");
        }
    }

    #[test]
    fn opening_adjustments_are_visible_at_path_initialization_and_emitted_once() {
        struct InspectOpening;
        impl crate::Sampler for InspectOpening {
            type PathState = ();
            fn init_path(&self, view: &crate::SimView, _seed: u64) {
                assert_eq!(
                    view.log()
                        .iter()
                        .filter(|env| matches!(
                    cashflow::codec::decode(env),
                    Ok(cashflow::CashflowEvent::IncomeObserved { id, .. })
                        if id.to_string() == "wash_sale_reversal"))
                        .count(),
                    1
                );
            }
            fn sample(
                &self,
                _view: &crate::SimView,
                _state: &mut (),
                _at: Timestamp,
                _seed: u64,
                _counter: &mut u64,
            ) -> Vec<EventEnvelope> {
                vec![]
            }
        }
        let (mut book, mut log, accounts, sale) = fixture();
        let purchase = proposed_buy(&mut book, sale.account);
        log.append(sale.encode(EventId::new(), at(1), actor()))
            .unwrap();
        log.append(purchase.encode(EventId::new(), at(1), actor()))
            .unwrap();
        seed(&mut book, &log, &accounts, Some(at(1).date())).unwrap();
        // The US reverses its part at the opening; Canada decides at the
        // first turn after the period ends, July 2.
        let runner = crate::MCRunner::with_strategy_and_portfolio(
            InspectOpening,
            crate::NoStrategy,
            vec![
                at(1),
                Timestamp::from_date(Date::from_ymd(2026, 7, 2).unwrap()),
            ],
            book,
        );
        let result = runner.run_path(&log, 7721);
        assert_eq!(
            result
                .log
                .iter()
                .filter(|env| matches!(cashflow::codec::decode(env),
            Ok(cashflow::CashflowEvent::IncomeObserved {id, ..})
                if id.to_string() == "wash_sale_reversal"))
                .count(),
            2
        );
        assert_eq!(
            log.iter()
                .filter(|env| env.variant == "CashflowEvent::IncomeObserved")
                .count(),
            0
        );
    }

    #[test]
    fn opening_purchase_admission_is_atomic_for_quantity_identity_order_and_date() {
        for bad in 0..6 {
            let (mut book, mut log, accounts, sale) = fixture();
            let mut purchase = proposed_buy(&mut book, sale.account);
            let before = book.clone();
            if bad != 5 {
                log.append(sale.encode(EventId::new(), at(1), actor()))
                    .unwrap();
            }
            match bad {
                0 => purchase.quantity = 4.,
                1 => purchase.lot_id = LotId::new(),
                2 => purchase.symbol = Symbol::new("VTI"),
                _ => {}
            }
            log.append(purchase.encode(
                EventId::new(),
                if bad == 3 { at(2) } else { at(1) },
                actor(),
            ))
            .unwrap();
            if bad == 4 {
                log.append(purchase.encode(EventId::new(), at(1), actor()))
                    .unwrap();
            }
            if bad == 5 {
                log.append(sale.encode(EventId::new(), at(1), actor()))
                    .unwrap();
            }
            assert!(seed(&mut book, &log, &accounts, Some(at(1).date())).is_err());
            assert_eq!(book, before);
        }
    }

    #[test]
    fn mixed_character_opening_receipt_and_replacement_preserve_one_sale_and_basis_increase() {
        let (mut book, mut log, accounts, mut sale) = fixture();
        sale.line.tax.us_facet = TaxFacet::RealizedSTCGUS;
        sale.line.tax.us_short_term_loss_as_long_term = 150.;
        let purchase = proposed_buy(&mut book, sale.account);
        let encoded = sale.encode(EventId::new(), at(1), actor());
        assert_eq!(encoded.schema_version, 4);
        assert_eq!(OpeningSale::decode(&encoded).unwrap(), sale);
        assert!(sale.validate(at(1).date(), &accounts));
        log.append(encoded).unwrap();
        log.append(purchase.encode(EventId::new(), at(1), actor()))
            .unwrap();
        seed(&mut book, &log, &accounts, Some(at(1).date())).unwrap();
        book.settle_unbound_canada(Date::from_ymd(2026, 7, 2).unwrap());
        let posted = book.take_acquisition_reversals();
        let amount = |facet| {
            posted
                .iter()
                .filter(|r| r.facet == facet)
                .map(|r| r.amount)
                .sum::<f64>()
        };
        assert_eq!(amount(TaxFacet::RealizedLTCGUS), 7.5);
        assert_eq!(amount(TaxFacet::RealizedSTCGUS), 2.5);
        assert_eq!(amount(TaxFacet::RealizedGainCA), 15.);
        let lot = book
            .account(&sale.account)
            .unwrap()
            .bond
            .lots
            .iter()
            .find(|l| l.id == purchase.lot_id)
            .unwrap();
        assert_eq!(lot.quantity, 5.);
        assert_eq!(lot.basis.us_per_unit, 102.);
        // Reclassification doesn't fabricate a longer holding period.
        assert_eq!(lot.acquired_at, sale.line.tax.acquired_at);
        for bad in [-1., 201., f64::NAN, f64::INFINITY] {
            sale.line.tax.us_short_term_loss_as_long_term = bad;
            assert!(!sale.validate(at(1).date(), &accounts));
        }
    }

    #[test]
    fn exact_opening_quantity_round_trips_without_changing_legacy_payload_version() {
        let (_, _, accounts, mut sale) = fixture();
        let legacy = sale.encode(EventId::new(), at(1), actor());
        assert_eq!(legacy.schema_version, 1);
        assert_eq!(OpeningSale::decode(&legacy).unwrap(), sale);
        let exact = domain::quantity::Quantity::new(Decimal::from(100) - Decimal::new(1, 15));
        sale.line.exact_quantity = Some(exact);
        let current = sale.encode(EventId::new(), at(1), actor());
        assert_eq!(current.schema_version, 2);
        // Independently spell the pre-audit binary field order. A round-trip
        // against only the live type would miss an incompatible v2 writer.
        assert_eq!(
            current.payload,
            bincode::serialize(&(
                sale.account,
                sale.owner,
                (
                    sale.line.lot_id,
                    sale.line.quantity,
                    sale.line.exact_quantity,
                    sale.line.unit_proceeds,
                    (
                        &sale.line.tax.symbol,
                        sale.line.tax.acquired_at,
                        sale.line.tax.purchased_at,
                        sale.line.tax.us_facet,
                        sale.line.tax.us_gain,
                        sale.line.tax.ca_gain
                    )
                ),
                sale.valuation,
            ))
            .unwrap()
        );
        let restored = OpeningSale::decode(&current).unwrap();
        assert_eq!(restored, sale);
        assert_eq!(restored.line.native_quantity(), exact);
        assert!(restored.validate(at(1).date(), &accounts));
        // An unrelated exact debit cannot override the displayed source lot.
        sale.line.exact_quantity = Some(domain::quantity::Quantity::new(Decimal::from(99)));
        assert!(!sale.validate(at(1).date(), &accounts));
        sale.line.exact_quantity = Some(domain::quantity::Quantity::new(Decimal::ZERO));
        assert!(!sale.validate(at(1).date(), &accounts));
    }

    #[test]
    fn opening_receipts_cannot_alias_the_continuations_acb_operation_ids() {
        let (mut book, mut log, accounts, mut sale) = fixture();
        sale.line.acb_transaction = Some(0);
        let envelope = sale.encode(EventId::new(), at(1), actor());
        assert_eq!(envelope.schema_version, 3);
        assert_eq!(OpeningSale::decode(&envelope).unwrap(), sale);
        log.append(envelope).unwrap();
        let before = book.clone();
        assert!(seed(&mut book, &log, &accounts, Some(at(1).date())).is_err());
        assert_eq!(book, before);
    }

    #[test]
    fn candidate_opening_loss_reaches_shared_journal_but_not_the_reference() {
        let (mut candidate, mut log, accounts, sale) = fixture();
        let mut reference = candidate.clone();
        seed(&mut reference, &log, &accounts, Some(at(1).date())).unwrap();
        let env = sale.encode(EventId::new(), at(1), actor());
        assert_eq!(OpeningSale::decode(&env).unwrap(), sale);
        log.append(env).unwrap();
        let before = candidate.total_balance();
        seed(&mut candidate, &log, &accounts, Some(at(1).date())).unwrap();
        assert!(seed(&mut candidate, &log, &accounts, Some(at(1).date())).is_err());
        assert_eq!(candidate.total_balance(), before);
        // Five actual $100 shares replace five percent of the hundred-share
        // opening loss. This calls the ordinary journal, not a second formula.
        assert_eq!(acquire(&mut candidate, sale.account), (10., 15.));
        assert_eq!(acquire(&mut reference, sale.account), (0., 0.));
    }

    #[test]
    fn invalid_or_duplicate_receipts_fail_before_any_journal_mutation() {
        for invalid in 0..5 {
            let (mut book, mut log, accounts, sale) = fixture();
            log.append(sale.encode(EventId::new(), at(1), actor()))
                .unwrap();
            let mut bad = sale.clone();
            match invalid {
                0 => {} // Same disposal twice.
                1 => {
                    bad.line.lot_id = LotId::new();
                    bad.owner = MemberId::new();
                }
                2 => {
                    bad.line.lot_id = LotId::new();
                    bad.line.quantity = 0.;
                }
                3 => {
                    bad.line.lot_id = LotId::new();
                    bad.line.tax.us_gain = f64::NAN;
                }
                _ => {
                    bad.line.lot_id = LotId::new();
                }
            }
            let time = if invalid == 4 { at(2) } else { at(1) };
            log.append(bad.encode(EventId::new(), time, actor()))
                .unwrap();
            assert!(seed(&mut book, &log, &accounts, Some(at(1).date())).is_err());
            assert_eq!(acquire(&mut book, sale.account), (0., 0.));
        }
    }

    #[test]
    fn unrecognized_execution_versions_and_missing_horizon_are_rejected() {
        let (mut book, mut log, accounts, sale) = fixture();
        let mut env = sale.encode(EventId::new(), at(1), actor());
        env.schema_version = EXACT_SALE_VERSION + 1;
        assert!(OpeningSale::decode(&env).is_err());
        env.schema_version = VERSION;
        env.variant = "OpeningExecution::Unknown".into();
        assert!(OpeningSale::decode(&env).is_err());
        log.append(sale.encode(EventId::new(), at(1), actor()))
            .unwrap();
        assert!(seed(&mut book, &log, &accounts, None).is_err());
    }
}
