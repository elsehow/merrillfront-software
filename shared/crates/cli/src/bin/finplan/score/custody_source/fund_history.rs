//! Byte-bound normalized issuer history -> shared native opening ledger.
//! Classification/share-basis scope is explicit evidence, not inferred from a
//! generic Yahoo dividend column or from missing capital-gain records.
use anyhow::{Context, Result, ensure};
use chrono::Datelike;
use domain::{AccountType, currency::CurrencyFacet, id::AccountId, symbol::Symbol, time::Date};
use serde::{Deserialize, Serialize};
use sim::opening_sales::fund_history::{Contract, FundHistory, Payout, Series};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    account: String,
    symbol: Symbol,
    source_path: PathBuf,
    source_sha256: String,
    contract: Contract,
    observed_from: Date,
    observed_through: Date,
}

pub(super) fn source_paths(evidence: &[Evidence], base: &Path) -> Vec<PathBuf> {
    evidence.iter().map(|e| base.join(&e.source_path)).collect()
}

pub(super) fn admit(
    evidence: &[Evidence],
    base: &Path,
    as_of: Date,
    ids: &BTreeMap<String, AccountId>,
    accounts: &BTreeMap<AccountId, portfolio::Account>,
) -> Result<(FundHistory, serde_json::Value)> {
    let mut history = FundHistory::default();
    for declared in evidence {
        let id = *ids
            .get(&declared.account)
            .context("unknown fund-history account")?;
        let account = accounts
            .get(&id)
            .context("fund-history account has no opening")?;
        ensure!(
            matches!(
                account.account_type,
                AccountType::Taxable | AccountType::CaNonRegistered
            ) && account.currency == CurrencyFacet::Usd,
            "fund history requires a USD taxable account"
        );
        let bytes = std::fs::read(base.join(&declared.source_path))
            .context("reading fund distribution source")?;
        ensure!(
            super::super::output::sha256_hex(&bytes) == declared.source_sha256,
            "fund distribution source bytes differ from declared hash"
        );
        let rows: Vec<market::historical::fund_history::DailyFundPrice> =
            serde_json::from_slice(&bytes).context("parsing normalized issuer fund history")?;
        market::historical::fund_history::observed_months(&rows)
            .context("validating normalized fund calendar and cash columns")?;
        let date = |d: chrono::NaiveDate| Date::from_ymd(d.year(), d.month(), d.day()).unwrap();
        ensure!(
            declared.observed_from <= as_of
                && declared.observed_through == as_of
                && date(rows.first().unwrap().date) <= declared.observed_from
                && date(rows.last().unwrap().date) >= declared.observed_through,
            "fund source does not cover the declared opening interval"
        );
        let capital = rows
            .iter()
            .filter(|r| {
                r.capital_gain_distribution > 0.
                    && date(r.date) >= declared.observed_from
                    && date(r.date) <= as_of
            })
            .map(|r| Payout {
                ex_date: date(r.date),
                usd_per_share: r.capital_gain_distribution,
            })
            .collect();
        history
            .insert(
                id,
                declared.symbol.clone(),
                Series {
                    source_sha256: declared.source_sha256.clone(),
                    contract: declared.contract,
                    observed_from: declared.observed_from,
                    observed_through: declared.observed_through,
                    capital,
                },
            )
            .map_err(anyhow::Error::msg)?;
    }
    Ok((
        history,
        serde_json::json!({"sources":evidence,
        "scope":"declared_issuer_capital_cash_constant_share_basis",
        "timing":"ex_date_entitlement", "independently_verified":false}),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn source_bytes_coverage_and_names_bind_before_opening_execution() {
        crate::opening_trades::tests::with_native_source_fixture(|original, req, source, path| {
            let base = path.parent().unwrap();
            let mut value = super::super::tests::evidence(&original, &source, base);
            let rows: Vec<_> = (0..=35)
                .map(|day| {
                    (chrono::NaiveDate::from_ymd_opt(2026, 8, 31).unwrap()
                        + chrono::Duration::days(day))
                    .to_string()
                })
                .map(|date| {
                    json!({"date":date,"close":100.,"distribution":0.,
                    "capital_gain_distribution":if date == "2026-10-02" {2.} else {0.}})
                })
                .collect();
            let bytes = serde_json::to_vec(&rows).unwrap();
            std::fs::write(base.join("fund.json"), &bytes).unwrap();
            value["fund_distributions"] = json!([{"account":"broker","symbol":"ABC",
                "source_path":"fund.json","source_sha256":super::super::super::output::sha256_hex(&bytes),
                "contract":"ordinary_unhedged_us_ric_cash_constant_shares",
                "observed_from":"2026-09-01","observed_through":"2026-10-05"}]);
            let load = |v: &serde_json::Value| {
                let loaded =
                    plan_loader::load_for_scoring(&path, Some(base), None, 0, None).unwrap();
                super::super::load_bytes(&serde_json::to_vec(v).unwrap(), base, loaded, &req)
            };
            let mut prior = None;
            for _ in 0..2 {
                let (loaded, source, receipt) = load(&value).unwrap();
                let binding = source
                    .opening
                    .named_binding_sha256(source.names.as_ref().unwrap())
                    .unwrap();
                if let Some(old) = prior {
                    assert_eq!(binding, old);
                }
                prior = Some(binding);
                assert_eq!(
                    receipt["fund_distributions"]["independently_verified"],
                    false
                );
                let account = req.validate(&loaded).unwrap();
                let prepared = crate::opening_trades::batch::PreparedBatch::new(
                    &req,
                    &loaded.compiled.log,
                    account,
                    Some(&source),
                )
                .unwrap();
                let hold = prepared.arm("hold").unwrap();
                let state = sim::opening_sales::initial_state(
                    &hold.log,
                    Some(super::super::super::opening_trades::date(req.as_of)),
                    Some(hold.custody.as_ref().unwrap().executed().clone()),
                )
                .unwrap();
                let history = state.account(&account).unwrap().equity.lots[0]
                    .fund_history
                    .as_ref()
                    .unwrap();
                assert_eq!(history.capital_per_unit, 2.);
                assert_eq!(history.observed_from, Date::from_ymd(2026, 10, 1).unwrap());
            }
            for (key, bad) in [
                ("source_sha256", json!("b".repeat(64))),
                ("account", json!("unknown")),
                ("observed_through", json!("2026-10-06")),
                ("contract", json!("unclassified")),
            ] {
                let mut changed = value.clone();
                changed["fund_distributions"][0][key] = bad;
                assert!(load(&changed).is_err(), "accepted {key}");
            }
            let mut changed = value.clone();
            changed["fund_distributions"]
                .as_array_mut()
                .unwrap()
                .push(value["fund_distributions"][0].clone());
            assert!(load(&changed).is_err());
            let mut without = value.clone();
            without
                .as_object_mut()
                .unwrap()
                .remove("fund_distributions");
            let (_, source, _) = load(&without).unwrap();
            assert_ne!(
                Some(
                    source
                        .opening
                        .named_binding_sha256(source.names.as_ref().unwrap())
                        .unwrap()
                ),
                prior
            );
        });
    }
}
