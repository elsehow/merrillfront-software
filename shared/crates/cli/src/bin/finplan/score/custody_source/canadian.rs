//! Source declarations, not inferred legal facts. Bind named evidence once;
//! share the resulting read-only native policy with reference and intervention.
use anyhow::{Context, Result, ensure};
use domain::{
    id::{AccountId, MemberId},
    time::Date,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sim::opening_sales::history::{
    AcquisitionHistory,
    canadian_evidence::DeclaredScope,
    canadian_policy::{
        AFFILIATED_CLOSE_METHOD, ASSUMED_CLOSE_METHOD, CARRIED_CLOSE_METHOD, METHOD,
        NORMALIZED_CLOSE_METHOD, Policy,
    },
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Evidence {
    schema_version: u32,
    method: String,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    assumed_no_usable_basis_accounts: BTreeSet<String>,
    scopes: Vec<Scope>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Treatment {
    OrdinaryIndividualTaxableCapital,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    source_member: String,
    property: String,
    affiliated_taxable_accounts: BTreeSet<String>,
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    affiliated_observed_accounts: BTreeSet<String>,
    from: Date,
    through: Date,
    treatment: Treatment,
    excluded_identical_property_and_rights_absent: bool,
    statutory_exceptions_absent: bool,
}

type Runtime = Arc<dyn sim::portfolio_state::CanadianLossPolicy + Send + Sync>;

#[cfg(test)]
mod runner_tests;
#[cfg(test)]
pub(super) mod tests;

pub(super) fn admit(
    raw: Option<&Evidence>,
    history: &AcquisitionHistory,
    members: &std::collections::HashMap<String, MemberId>,
    taxable: &BTreeMap<String, AccountId>,
    observed: &BTreeMap<String, AccountId>,
    properties: &BTreeSet<String>,
    acquisition_sources_sha256: &str,
) -> Result<(Option<Runtime>, Value)> {
    let Some(raw) = raw else {
        return Ok((
            None,
            json!({
                "mode":"window_evidence_only", "sha256":null,
                "source":"legal_scope_not_supplied", "recommendation_eligible":false,
            }),
        ));
    };
    ensure!(
        raw.schema_version == 1
            && [
                METHOD,
                ASSUMED_CLOSE_METHOD,
                AFFILIATED_CLOSE_METHOD,
                NORMALIZED_CLOSE_METHOD,
                CARRIED_CLOSE_METHOD
            ]
            .contains(&raw.method.as_str()),
        "unsupported Canadian policy declaration"
    );
    let scopes = raw
        .scopes
        .iter()
        .map(|s| {
            ensure!(
                s.excluded_identical_property_and_rights_absent && s.statutory_exceptions_absent,
                "Canadian property scope remains unresolved"
            );
            ensure!(
                properties.contains(&s.property),
                "Canadian scope names an unbound property"
            );
            Ok(DeclaredScope {
                source_member: *members
                    .get(&s.source_member)
                    .context("Canadian scope names an unknown member")?,
                property: s.property.clone(),
                accounts: s
                    .affiliated_taxable_accounts
                    .iter()
                    .map(|name| {
                        taxable
                            .get(name)
                            .copied()
                            .context("Canadian scope names an unknown or excluded taxable account")
                    })
                    .chain(s.affiliated_observed_accounts.iter().map(|name| {
                        observed
                            .get(name)
                            .copied()
                            .context("Canadian scope names an unbound observed account")
                    }))
                    .collect::<Result<_>>()?,
                from: s.from,
                through: s.through,
                source_sha256: super::super::output::sha256_hex(&serde_json::to_vec(s)?),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    // Scope and imported facts define this policy. The enclosing custody binds
    // each life's prices/costs independently; hashing its entire household here
    // would incorrectly change identical opening contracts between lives.
    let identity = super::super::output::sha256_hex(&serde_json::to_vec(&(
        &raw.method,
        raw,
        acquisition_sources_sha256,
    ))?);
    let carried = raw.method == CARRIED_CLOSE_METHOD;
    let normalized = raw.method == NORMALIZED_CLOSE_METHOD || carried;
    ensure!(
        raw.assumed_no_usable_basis_accounts.is_empty() || normalized,
        "Sheltered basis assumption requires the explicit relative-weight closing method"
    );
    let no_usable_basis_accounts = raw
        .assumed_no_usable_basis_accounts
        .iter()
        .map(|name| {
            ensure!(
                raw.scopes
                    .iter()
                    .any(|s| s.affiliated_observed_accounts.contains(name)),
                "Sheltered basis assumption names an account outside declared observed scopes"
            );
            observed
                .get(name)
                .copied()
                .context("Sheltered basis assumption names an unbound observed account")
        })
        .collect::<Result<BTreeSet<_>>>()?;
    let affiliated = raw.method == AFFILIATED_CLOSE_METHOD || normalized;
    let assumed = raw.method == ASSUMED_CLOSE_METHOD || affiliated;
    let policy = Policy::new(identity.clone(), history.clone(), scopes)
        .map_err(anyhow::Error::msg)?
        .assuming_no_usable_basis_for_accounts(no_usable_basis_accounts);
    let policy: Runtime = Arc::new(if carried {
        policy.assuming_recorded_carries_at_window_close()
    } else if normalized {
        policy.assuming_relative_owner_weights_at_window_close()
    } else if affiliated {
        policy.assuming_affiliated_owners_at_window_close()
    } else if assumed {
        policy.assuming_window_close()
    } else {
        policy
    });
    Ok((
        Some(policy),
        json!({
            "method":raw.method, "sha256":identity, "declarations":raw.scopes.len(),
            "source":"supplied_declarations_not_independently_verified",
            "basis_resolution":if carried { "recorded_carries_positive_relative_weights_assumed_window_close" } else if normalized { "affiliated_owners_positive_relative_weights_assumed_window_close" } else if affiliated { "affiliated_owners_capped_acquisitions_assumed_window_close" } else if assumed { "single_owner_assumed_window_close" } else { "single_owner_without_intervening_pool_reduction_or_ownership_change" },
            "unverified_timing_assumption":assumed,
            "unverified_recipient_assumption":affiliated,
            "unverified_ownership_carry_assumption":carried,
            "assumed_no_usable_basis_accounts":raw.assumed_no_usable_basis_accounts,
            "unverified_sheltered_basis_assumption":!raw.assumed_no_usable_basis_accounts.is_empty(),
            "other_basis_cases":"unresolved", "recommendation_eligible":false,
        }),
    ))
}
