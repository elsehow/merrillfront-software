//! Household statements are independently labeled evidence, not synthetic Flex
//! records. Preserve their exact source and scope in the opening identity.
use anyhow::{Context, Result, ensure};
use domain::{id::AccountId, time::Date};
use serde::{Deserialize, Serialize};
use sim::opening_sales::history::{AcquisitionHistory, declarations::NoAcquisitionDeclaration};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    claim: Claim,
    account: String,
    properties: BTreeSet<String>,
    from: Date,
    through: Date,
    source: Source,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Claim {
    NoAcquisitions,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Source {
    HouseholdStatement {
        statement: String,
        recorded_on: Date,
    },
}

pub(super) fn admit(
    evidence: &[Evidence],
    history: &mut AcquisitionHistory,
    accounts: &BTreeMap<String, AccountId>,
    properties: &BTreeSet<String>,
    log: &events::EventLog,
    book: &tax::custody::Custody,
    checkpoint: Date,
) -> Result<Vec<serde_json::Value>> {
    evidence
        .iter()
        .map(|raw| {
            let Source::HouseholdStatement {
                statement,
                recorded_on,
            } = &raw.source;
            ensure!(
                !statement.trim().is_empty() && *recorded_on >= raw.through,
                "history statement must be nonempty and recorded after its coverage interval"
            );
            ensure!(
                !raw.properties.is_empty() && raw.properties.is_subset(properties),
                "history statement requires explicit known property identities"
            );
            let account = *accounts
                .get(&raw.account)
                .context("history statement names unknown account")?;
            let hash = crate::score::output::sha256_hex(&serde_json::to_vec(raw)?);
            let declaration = NoAcquisitionDeclaration::new(
                account,
                raw.properties.clone(),
                raw.from,
                raw.through,
                checkpoint,
                hash.clone(),
            )
            .map_err(anyhow::Error::msg)?;
            history
                .admit_no_acquisitions(declaration, log, book, checkpoint)
                .map_err(anyhow::Error::msg)?;
            Ok(
                serde_json::json!({"source_sha256":hash,"account":raw.account,
            "properties":raw.properties,"from":raw.from,"through":raw.through,
            "source":raw.source,"claim":"no_acquisitions","independently_verified":false}),
            )
        })
        .collect()
}

/// A purchase an affiliate of a member made outside the household's
/// accounts, as the household declares it (a corporation the member
/// controls, say; ITA s. 251.1). It may replace the member's loss as their
/// own purchase would; a loss it replaces is denied, its cost the
/// affiliate's, outside the household's books.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct AffiliatePurchase {
    seller: String,
    property: String,
    on: Date,
    shares: rust_decimal::Decimal,
    /// Of `shares`, those the affiliate still held at the end of the 30 days
    /// after the member's loss: only those replace it in Canada (ITA s. 54).
    held_at_period_end: rust_decimal::Decimal,
    source: Source,
}

pub(super) fn admit_affiliates(
    evidence: &[AffiliatePurchase],
    history: &mut AcquisitionHistory,
    members: &std::collections::HashMap<String, domain::id::MemberId>,
    book: &tax::custody::Custody,
    declared: &BTreeMap<domain::symbol::Symbol, String>,
) -> Result<Vec<serde_json::Value>> {
    let mut securities: BTreeMap<String, domain::symbol::Symbol> = book
        .properties()
        .into_iter()
        .map(|(symbol, property)| (property, symbol))
        .collect();
    securities.extend(declared.iter().map(|(s, p)| (p.clone(), s.clone())));
    evidence
        .iter()
        .map(|raw| {
            let Source::HouseholdStatement {
                statement,
                recorded_on,
            } = &raw.source;
            ensure!(
                !statement.trim().is_empty() && *recorded_on >= raw.on,
                "an affiliate's purchase must be stated, and recorded after it was made"
            );
            let seller = *members
                .get(&raw.seller)
                .context("an affiliate's purchase names an unknown member")?;
            let symbol = securities
                .get(&raw.property)
                .context("an affiliate's purchase names a property no security is")?
                .clone();
            let hash = crate::score::output::sha256_hex(&serde_json::to_vec(raw)?);
            history
                .declare_affiliate_purchase(sim::opening_sales::history::AffiliatePurchase {
                    seller,
                    symbol,
                    on: raw.on,
                    shares: raw.shares,
                    held_at_period_end: raw.held_at_period_end,
                    source_sha256: hash.clone(),
                })
                .map_err(anyhow::Error::msg)?;
            Ok(serde_json::json!({"source_sha256":hash,"seller":raw.seller,
                "property":raw.property,"on":raw.on,"shares":raw.shares,
                "held_at_period_end":raw.held_at_period_end,"source":raw.source,
                "claim":"affiliate_purchase","independently_verified":false}))
        })
        .collect()
}
