//! Convert one verified opening cash proxy into native currency custody.
use super::{Error, Snapshot};
use domain::{
    AccountType,
    currency::{Currency, CurrencyFacet},
    id::{AccountId, EventId},
    tax_attribution::TaxAttribution,
    time::{Date, Timestamp},
};
use events::{Actor, EventLog, SystemActor};
use portfolio::{AccountEvent, TradeEvent, broker_cash::Opening, build_account_event};
use rust_decimal::Decimal;
use sha2::{Digest, Sha256};
use std::path::Path;

pub struct BoundOpening {
    pub log: EventLog,
    pub source: Opening,
    pub snapshot: Snapshot,
}

/// Separate the cash in a lots-backed snapshot without changing securities or
/// total wealth. This is an offline conversion, not activation or tax-cost
/// inference. The source CSV must be the one already bound to every security
/// lot. Reports may predate the planning epoch; both dates remain explicit.
pub fn bind_usd(
    log: &EventLog,
    investment_account: AccountId,
    positions: &Path,
    reported_at: Date,
    opening_at: Date,
    report_cad_to_usd: Decimal,
) -> Result<BoundOpening, Error> {
    let result = bind_currencies(
        log,
        investment_account,
        positions,
        reported_at,
        opening_at,
        report_cad_to_usd,
    )?;
    if result.source.cad.is_some() {
        return Err(Error::Invalid(
            "CAD cash needs its own admitted currency accounting",
        ));
    }
    Ok(result)
}

/// Preserve native USD and CAD separately. This does not supply the historical
/// tax cost of either currency; both books must be admitted before simulation.
pub fn bind_currencies(
    log: &EventLog,
    investment_account: AccountId,
    positions: &Path,
    reported_at: Date,
    opening_at: Date,
    report_cad_to_usd: Decimal,
) -> Result<BoundOpening, Error> {
    use Error::Invalid;
    if reported_at > opening_at
        || log
            .iter()
            .any(|e| e.variant.starts_with("OpeningExecution::"))
        || portfolio::broker_cash::openings(log)
            .map_err(Invalid)?
            .iter()
            .any(|s| s.investment_account == investment_account)
    {
        return Err(Invalid(
            "cash binding requires an unmodified adopted snapshot",
        ));
    }
    crate::broker_evidence::inputs(positions)
        .map_err(|_| Invalid("cash report bundle failed source verification"))?;
    let bytes = std::fs::read(positions).map_err(csv::Error::from)?;
    let hash = format!("{:x}", Sha256::digest(&bytes));
    let snapshot = super::parse(bytes.as_slice(), reported_at, report_cad_to_usd)?;
    let accounts = events::project(log, &portfolio::AccountProjection, None)
        .map_err(|_| Invalid("invalid opening accounts"))?;
    let account = accounts
        .get(&investment_account)
        .ok_or(Invalid("missing broker account"))?;
    let TaxAttribution::SoleOwner(owner) = account.tax_attribution else {
        return Err(Invalid("broker cash requires a sole tax owner"));
    };
    if !matches!(
        account.account_type,
        AccountType::Taxable | AccountType::CaNonRegistered
    ) || account.currency != CurrencyFacet::Usd
        || account.closed_at.is_some()
    {
        return Err(Invalid("unsupported broker cash account"));
    }
    let books = events::project(log, &portfolio::HoldingsProjection, None)
        .map_err(|_| Invalid("invalid opening holdings"))?;
    let holdings = books.holdings();
    let held = holdings
        .per_account
        .get(&investment_account)
        .ok_or(Invalid("missing broker holdings"))?;
    let sources = events::project(log, &portfolio::OpeningLotSourcesProjection, None)
        .map_err(|_| Invalid("invalid source lot bindings"))?;
    // The loader holds the cash as $1 units, rounded to a cent where it reads
    // the report.
    let reported_total = portfolio::units::round_cents(snapshot.reported_total_usd.amount());
    let mut proxy = None;
    let mut sourced = 0;
    for lot in &held.lots {
        if let Some(source) = sources.get(&(investment_account, lot.id)) {
            if source.positions_sha256 != hash {
                return Err(Invalid("cash report differs from the securities source"));
            }
            sourced += 1;
        } else if proxy.is_none()
            && lot.symbol.as_str() == "SYNTH_BONDS"
            && lot.quantity.amount() == reported_total
            && lot.market_unit_price.amount() == Decimal::ONE
            && lot.us_basis.amount() == lot.quantity.amount()
        {
            proxy = Some(lot.id);
        } else {
            return Err(Invalid("unrecognized or mismatched broker cash proxy"));
        }
    }
    if sourced == 0 || (snapshot.reported_total_usd.amount() > Decimal::ZERO) != proxy.is_some() {
        return Err(Invalid("cash report does not match the compiled opening"));
    }
    let at = Timestamp::from_date(opening_at);
    let actor = || Actor::System(SystemActor::InitialPlanIngest);
    let mut result = EventLog::in_memory();
    for env in log.iter() {
        let skip = match portfolio::codec::account::decode(env) {
            Ok(AccountEvent::Contributed { id, .. }) if id == investment_account => {
                return Err(Invalid(
                    "broker cash requires a snapshot, not contribution history",
                ));
            }
            Ok(AccountEvent::Withdrew { id, .. }) if id == investment_account => {
                return Err(Invalid(
                    "broker cash requires a snapshot, not withdrawal history",
                ));
            }
            Ok(AccountEvent::Transferred { from, to, .. })
                if from == investment_account || to == investment_account =>
            {
                return Err(Invalid(
                    "broker cash requires a snapshot, not transfer history",
                ));
            }
            _ => match portfolio::codec::trade::decode(env) {
                Ok(TradeEvent::OpeningLot {
                    account,
                    lot_id,
                    quantity,
                    us_basis,
                    market_unit_price,
                    ..
                }) if account == investment_account && Some(lot_id) == proxy => {
                    if quantity.amount() != reported_total
                        || us_basis.amount() != quantity.amount()
                        || market_unit_price.amount() != Decimal::ONE
                    {
                        return Err(Invalid("cash proxy differs from source"));
                    }
                    // Drop the bond lot that stood in for the cash. The
                    // native currency accounts below hold it instead.
                    true
                }
                Ok(TradeEvent::Buy { account, .. }) if account == investment_account => {
                    return Err(Invalid(
                        "broker cash requires a snapshot, not purchase history",
                    ));
                }
                Ok(TradeEvent::Sell { account, .. }) if account == investment_account => {
                    return Err(Invalid("broker cash requires an untraded snapshot"));
                }
                _ => false,
            },
        };
        if !skip {
            result
                .append(env.clone())
                .map_err(|_| Invalid("invalid source log"))?;
        }
    }
    let source = Opening {
        investment_account,
        cash_account: AccountId::new(),
        owner,
        positions_sha256: hash,
        reported_at,
        opening_at,
        units: snapshot.usd,
        cad: (snapshot.cad.amount() > Decimal::ZERO).then(|| portfolio::broker_cash::CadOpening {
            account: AccountId::new(),
            units: snapshot.cad,
        }),
    };
    for event in [
        AccountEvent::Opened {
            id: source.cash_account,
            legal_owners: account.legal_owners.clone(),
            tax_attribution: account.tax_attribution.clone(),
            account_type: AccountType::Cash,
            brokerage: account.brokerage,
            opened_at: opening_at,
            currency: CurrencyFacet::Usd,
        },
        AccountEvent::OpeningCash {
            id: source.cash_account,
            amount: snapshot.usd,
        },
    ] {
        result
            .append(build_account_event(&event, EventId::new(), at, actor()))
            .map_err(|_| Invalid("invalid cash opening log"))?;
    }
    if let Some(cad) = &source.cad {
        for event in [
            AccountEvent::Opened {
                id: cad.account,
                legal_owners: account.legal_owners.clone(),
                tax_attribution: account.tax_attribution.clone(),
                account_type: AccountType::Cash,
                brokerage: account.brokerage,
                opened_at: opening_at,
                currency: CurrencyFacet::Cad,
            },
            AccountEvent::OpeningCash {
                id: cad.account,
                amount: Currency::new(cad.units.amount()),
            },
        ] {
            result
                .append(build_account_event(&event, EventId::new(), at, actor()))
                .map_err(|_| Invalid("invalid CAD cash opening log"))?;
        }
    }
    result
        .append(source.encode(EventId::new(), actor()))
        .map_err(|_| Invalid("invalid cash source receipt"))?;
    let mut expected = holdings.clone();
    let target = expected.per_account.get_mut(&investment_account).unwrap();
    target.lots.retain(|lot| Some(lot.id) != proxy);
    expected.per_account.insert(
        source.cash_account,
        portfolio::AccountHoldings {
            cash: snapshot.usd,
            lots: vec![],
        },
    );
    if let Some(cad) = &source.cad {
        expected.per_account.insert(
            cad.account,
            portfolio::AccountHoldings {
                cash: Currency::new(cad.units.amount()),
                lots: vec![],
            },
        );
    }
    let converted = events::project(&result, &portfolio::HoldingsProjection, None)
        .map_err(|_| Invalid("converted cash holdings failed projection"))?;
    // Canada pools an owner's identical properties across their accounts
    // (ITA s. 47(1)), so dropping the proxy can move a cent of Canadian cost
    // between the other lots of its pool. What must not change is every
    // other lot's shares, US basis and quote, and every Canadian cost the
    // opening states but the proxy's: so each owner's pools are the opening's
    // without the proxy.
    let without_canadian_cost = |mut held: portfolio::Holdings| {
        for lot in held.per_account.values_mut().flat_map(|a| &mut a.lots) {
            lot.ca_cost = Currency::zero();
        }
        held
    };
    let dropped: std::collections::BTreeSet<_> = proxy.into_iter().collect();
    if without_canadian_cost(converted.holdings()) != without_canadian_cost(expected)
        || converted.canadian_pools_stated(&Default::default())
            != books.canadian_pools_stated(&dropped)
    {
        return Err(Invalid(
            "cash conversion changed securities or household wealth",
        ));
    }
    Ok(BoundOpening {
        log: result,
        source,
        snapshot,
    })
}
