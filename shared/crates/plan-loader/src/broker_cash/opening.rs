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
    let holdings = events::project(log, &portfolio::HoldingsProjection, None)
        .map_err(|_| Invalid("invalid opening holdings"))?;
    let held = holdings
        .per_account
        .get(&investment_account)
        .ok_or(Invalid("missing broker holdings"))?;
    let sources = events::project(log, &portfolio::OpeningLotSourcesProjection, None)
        .map_err(|_| Invalid("invalid source lot bindings"))?;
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
            && lot.quantity.amount() == snapshot.reported_total_usd.amount()
            && lot.market_unit_price.amount() == Decimal::ONE
            && lot.basis.us_per_unit.amount() == Decimal::ONE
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
            Ok(AccountEvent::Contributed { id, source, .. }) if id == investment_account => {
                if env.occurred_at != at || source.is_some() {
                    return Err(Invalid("broker cash requires opening contributions only"));
                }
                false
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
                Ok(TradeEvent::Buy {
                    account,
                    lot_id,
                    quantity,
                    unit_cost,
                    ..
                }) if account == investment_account && Some(lot_id) == proxy => {
                    if quantity.amount() != snapshot.reported_total_usd.amount()
                        || unit_cost.amount() != Decimal::ONE
                    {
                        return Err(Invalid("cash proxy acquisition differs from source"));
                    }
                    // Preserve the original fold's exact debit, but do not
                    // create a fictitious bond lot. Regrouping contributions
                    // changes Decimal rounding for fractional security lots.
                    result
                        .append(build_account_event(
                            &AccountEvent::Withdrew {
                                id: investment_account,
                                amount: snapshot.reported_total_usd,
                                target: None,
                            },
                            EventId::new(),
                            env.occurred_at,
                            actor(),
                        ))
                        .map_err(|_| Invalid("invalid proxy removal log"))?;
                    true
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
        // This final debit moves the opening cash out of the investment
        // account. The corresponding native currency accounts follow below.
        AccountEvent::Withdrew {
            id: investment_account,
            amount: snapshot.reported_total_usd,
            target: None,
        },
        AccountEvent::Opened {
            id: source.cash_account,
            legal_owners: account.legal_owners.clone(),
            tax_attribution: account.tax_attribution.clone(),
            account_type: AccountType::Cash,
            brokerage: account.brokerage,
            opened_at: opening_at,
            currency: CurrencyFacet::Usd,
        },
        AccountEvent::Contributed {
            id: source.cash_account,
            amount: snapshot.usd,
            source: None,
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
            AccountEvent::Contributed {
                id: cad.account,
                amount: Currency::new(cad.units.amount()),
                source: None,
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
    target.balance = Currency::new(
        target
            .balance
            .amount()
            .checked_sub(snapshot.reported_total_usd.amount())
            .ok_or(Invalid("cash balance subtraction overflow"))?,
    );
    target.lots.retain(|lot| Some(lot.id) != proxy);
    expected.per_account.insert(
        source.cash_account,
        portfolio::AccountHoldings {
            balance: snapshot.usd,
            lots: vec![],
        },
    );
    if let Some(cad) = &source.cad {
        expected.per_account.insert(
            cad.account,
            portfolio::AccountHoldings {
                balance: Currency::new(cad.units.amount()),
                lots: vec![],
            },
        );
    }
    let actual = events::project(&result, &portfolio::HoldingsProjection, None)
        .map_err(|_| Invalid("converted cash holdings failed projection"))?;
    if actual != expected {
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
