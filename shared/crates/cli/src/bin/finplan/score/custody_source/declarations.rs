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
    book: &tax::ca::acb_book::Book,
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
