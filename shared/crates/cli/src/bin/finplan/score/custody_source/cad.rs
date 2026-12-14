//! Explicit CAD bank evidence for the native source path. The ordinary loader
//! retains USD-equivalent display balances; this admission replaces only the
//! untouched cash opening, after reconciling native units to that USD value.
use super::*;
use domain::{id::AccountId, tax_attribution::TaxAttribution};
use portfolio::AccountEvent;
use sim::portfolio_state::cad_cash::InvestmentCash;

#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    pub owner: String,
    pub reported_at: Date,
    pub provenance: String,
    pub units_cad: Currency<CAD>,
    pub cost_usd: Currency<USD>,
    pub basis_method: tax::us::currency::BasisMethod,
    pub treatment: Treatment,
}

#[derive(Deserialize, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Treatment {
    Section988Investment,
}

pub(super) fn admit(
    loaded: &mut plan_loader::LoadedPlan,
    ids: &BTreeMap<String, AccountId>,
    evidence: &BTreeMap<String, Evidence>,
    broker: &BTreeMap<AccountId, &Evidence>,
    as_of: Date,
    fx: Decimal,
) -> Result<Option<InvestmentCash>> {
    let declared: BTreeMap<_, _> = loaded
        .expanded
        .accounts
        .iter()
        .flatten()
        .filter(|a| {
            a.account_type == plan_loader::schema::AccountTypeYaml::Cash
                && a.currency.to_facet() == CurrencyFacet::Cad
        })
        .map(|a| (a.name.clone(), a))
        .collect();
    ensure!(
        declared.keys().eq(evidence.keys()),
        "cash accounts need native CAD custody evidence for exactly the authored CAD accounts"
    );
    if declared.is_empty() && broker.is_empty() {
        return Ok(None);
    }
    ensure!(fx > Decimal::ZERO, "CAD cash needs positive opening FX");
    ensure!(
        !loaded
            .compiled
            .log
            .iter()
            .any(|e| e.variant.starts_with("OpeningExecution::")),
        "CAD cash admission requires an untouched opening"
    );
    let accounts = events::project(&loaded.compiled.log, &portfolio::AccountProjection, None)?;
    let holdings = portfolio::project_holdings(&loaded.compiled.log)?;
    let mut custody = BTreeMap::new();
    for (name, spec) in declared {
        let source = &evidence[&name];
        // Exhaustive: adding another supported tax/basis choice must update
        // this source-to-engine mapping, not silently reuse investment rules.
        match source.treatment {
            Treatment::Section988Investment => {}
        }
        match source.basis_method {
            tax::us::currency::BasisMethod::ConsistentProRataBankAccounts => {}
        }
        let id = *ids.get(&name).context("CAD account name is not bound")?;
        let account = accounts
            .get(&id)
            .context("CAD opening account is missing")?;
        let held = holdings
            .per_account
            .get(&id)
            .context("CAD opening holdings are missing")?;
        let owner = *loaded
            .compiled
            .members
            .get(&source.owner)
            .context("CAD owner is not bound")?;
        ensure!(
            spec.sole_owner() == Some(source.owner.as_str())
                && source.reported_at <= as_of
                && !source.provenance.trim().is_empty(),
            "CAD cash needs matching owner, dated evidence and provenance"
        );
        ensure!(
            account.account_type == AccountType::Cash
                && account.currency == CurrencyFacet::Usd
                && account.tax_attribution == TaxAttribution::SoleOwner(owner)
                && account.closed_at.is_none()
                && held.lots.is_empty()
                && spec.lots_file.is_none(),
            "CAD cash requires an unmodified lot-free opening"
        );
        let usd = source
            .units_cad
            .amount()
            .checked_mul(fx)
            .context("CAD cash valuation overflow")?;
        ensure!(
            (usd - held.cash.amount()).abs() <= Decimal::new(1, 2),
            "CAD units do not reconcile to the saved USD opening balance at opening FX"
        );
        if let Some(native) = spec.native_balance {
            ensure!(
                native.is_finite()
                    && native >= 0.
                    && (Currency::<CAD>::from_f64(native).amount() - source.units_cad.amount())
                        .abs()
                        <= Decimal::new(1, 2),
                "CAD evidence differs from the saved native balance"
            );
        }
        custody.insert(
            id,
            tax::us::currency::Custody {
                owner,
                units: source.units_cad,
                cost: source.cost_usd,
            },
        );
    }
    // The broker adapter has already separated native units. Reuse the same
    // currency book and tax treatment, never value CAD as extra USD funding.
    for (id, source) in broker {
        match source.treatment {
            Treatment::Section988Investment => {}
        }
        match source.basis_method {
            tax::us::currency::BasisMethod::ConsistentProRataBankAccounts => {}
        }
        let owner = *loaded
            .compiled
            .members
            .get(&source.owner)
            .context("broker CAD owner is not bound")?;
        let account = accounts.get(id).context("broker CAD account is missing")?;
        let held = holdings
            .per_account
            .get(id)
            .context("broker CAD holdings are missing")?;
        ensure!(
            source.reported_at <= as_of
                && !source.provenance.trim().is_empty()
                && account.account_type == AccountType::Cash
                && account.currency == CurrencyFacet::Cad
                && account.tax_attribution == TaxAttribution::SoleOwner(owner)
                && account.closed_at.is_none()
                && held.lots.is_empty()
                && held.cash.amount() == source.units_cad.amount(),
            "broker CAD evidence differs from native opening custody"
        );
        ensure!(
            custody
                .insert(
                    *id,
                    tax::us::currency::Custody {
                        owner,
                        units: source.units_cad,
                        cost: source.cost_usd,
                    }
                )
                .is_none(),
            "duplicate CAD currency custody"
        );
    }
    let book = tax::us::currency::Book::from_opening(
        tax::us::currency::BasisMethod::ConsistentProRataBankAccounts,
        custody,
    )
    .map_err(anyhow::Error::msg)?;
    let mut result = events::EventLog::in_memory();
    let mut opened = std::collections::BTreeSet::new();
    let mut held = std::collections::BTreeSet::new();
    for env in loaded.compiled.log.iter() {
        if let Ok(trade) = portfolio::codec::trade::decode(env) {
            let account = match trade {
                portfolio::TradeEvent::Buy { account, .. }
                | portfolio::TradeEvent::Sell { account, .. }
                | portfolio::TradeEvent::OpeningLot { account, .. }
                | portfolio::TradeEvent::OpeningLotBasis { account, .. }
                | portfolio::TradeEvent::OpeningLotAcquisition { account, .. }
                | portfolio::TradeEvent::OpeningLotSource { account, .. }
                | portfolio::TradeEvent::InheritedLot { account, .. }
                | portfolio::TradeEvent::OwnedLossMatched { account, .. }
                | portfolio::TradeEvent::LossMatched { account, .. } => account,
            };
            ensure!(
                book.custody(account).is_err(),
                "CAD bank cash cannot contain security history"
            );
        }
        let changed = match portfolio::codec::account::decode(env) {
            Ok(mut event @ AccountEvent::Opened { .. }) => {
                let AccountEvent::Opened { id, currency, .. } = &mut event else {
                    unreachable!()
                };
                if book.custody(*id).is_ok() {
                    ensure!(
                        opened.insert(*id) && env.occurred_at.date() == as_of,
                        "CAD opening is duplicated or misdated"
                    );
                    *currency = CurrencyFacet::Cad;
                    Some(event)
                } else {
                    None
                }
            }
            Ok(AccountEvent::OpeningCash { id, .. }) if book.custody(id).is_ok() => {
                ensure!(
                    held.insert(id) && env.occurred_at.date() == as_of,
                    "CAD cash requires one dated opening balance"
                );
                Some(AccountEvent::OpeningCash {
                    id,
                    amount: Currency::new(book.custody(id).unwrap().units.amount()),
                })
            }
            Ok(AccountEvent::Contributed { id, .. }) if book.custody(id).is_ok() => {
                anyhow::bail!("CAD cash source contains a contribution")
            }
            Ok(AccountEvent::Withdrew { id, .. } | AccountEvent::Closed { id, .. })
                if book.custody(id).is_ok() =>
            {
                anyhow::bail!("CAD cash source contains subsequent account activity")
            }
            Ok(AccountEvent::Transferred { from, to, .. })
                if book.custody(from).is_ok() || book.custody(to).is_ok() =>
            {
                anyhow::bail!("CAD cash source contains a transfer")
            }
            Ok(AccountEvent::Retitled { account, .. }) if book.custody(account).is_ok() => {
                anyhow::bail!("CAD cash source contains changed ownership")
            }
            _ => None,
        };
        result.append(if let Some(event) = changed {
            portfolio::codec::account::encode(
                &event,
                env.id,
                env.occurred_at,
                env.recorded_at,
                env.actor.clone(),
            )
        } else {
            env.clone()
        })?;
    }
    let expected = book.accounts().map(|(id, _)| id).collect();
    ensure!(
        opened == expected && held == expected,
        "CAD source lacks exact opening events"
    );
    loaded.compiled.log = result;
    Ok(Some(InvestmentCash::section988_investment(book)))
}
