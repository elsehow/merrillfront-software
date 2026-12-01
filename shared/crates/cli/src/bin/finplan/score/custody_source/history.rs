//! Bind original broker history to this compilation's opening positions. Keep
//! native row coordinates in receipts, not ephemeral compiler UUIDs. This is
//! admission of evidence, not a deduction or unused-share-capacity certificate.
use anyhow::{Context, Result, ensure};
use domain::{id::AccountId, time::Date};
use events::EventLog;
use serde_json::{Value, json};
use std::collections::BTreeMap;

pub(super) fn admit(
    reports: &BTreeMap<String, Value>,
    accounts: &BTreeMap<String, AccountId>,
    log: &EventLog,
    opening_date: Date,
) -> Result<(sim::opening_sales::history::AcquisitionHistory, Value)> {
    let holdings = events::project(log, &portfolio::HoldingsProjection, None)?;
    let mut bound = BTreeMap::new();
    let mut runtime = sim::opening_sales::history::AcquisitionHistory::default();
    for (name, raw) in reports {
        let account = accounts
            .get(name)
            .context("history names an unknown saved account")?;
        let report: portfolio::acquisition_history::Report = serde_json::from_value(raw.clone())
            .with_context(|| format!("parsing acquisition history for {name}"))?;
        let history = report
            .bind_history(log, opening_date)
            .map_err(anyhow::Error::msg)?;
        let inventory = history.inventory();
        let opening = history.opening();
        ensure!(
            opening.account == *account,
            "acquisition history belongs to a different saved account"
        );
        let lots = &holdings
            .per_account
            .get(account)
            .context("history account holdings missing")?
            .lots;
        let row = |id| -> Result<usize> {
            lots.iter()
                .position(|lot| lot.id == id)
                .context("history binding names an absent native lot")
        };
        let positions = opening
            .positions
            .iter()
            .map(|position| {
                Ok(json!({"position_row":position.position_row,
                "native_lot_row":row(position.lot_id)?,
                "purchase_trade_id":position.purchase_trade_id}))
            })
            .collect::<Result<Vec<_>>>()?;
        let unbound_lot_rows = opening
            .unbound_lots
            .iter()
            .map(|id| row(*id))
            .collect::<Result<Vec<_>>>()?;
        let hash = |value: &Value| -> Result<String> {
            Ok(super::super::output::sha256_hex(&serde_json::to_vec(
                value,
            )?))
        };
        // Provenance accompanies many path results. Retain source identities
        // and counts, not every transaction in every path. The evidence file
        // owns the full report; reconcile-acquisitions exports its inventory.
        let inventory_sha256 = hash(&serde_json::to_value(inventory)?)?;
        let position_binding_sha256 = hash(&json!({"positions":positions,
            "unbound_lot_rows":unbound_lot_rows}))?;
        bound.insert(
            name.clone(),
            json!({
                "report_sha256":hash(raw)?,
                "statement_sha256":opening.statement_sha256,
                "positions_sha256":opening.positions_sha256,
                "coverage":report.coverage,
                "opening_date":opening.opening_date,
                "unobserved_days_after_report":opening.observed_through.days_until(&opening_date),
                "position_binding_sha256":position_binding_sha256,
                "bound_positions":opening.positions.len(),"unbound_lots":opening.unbound_lots.len(),
                "inventory_sha256":inventory_sha256,"reported_purchases":inventory.purchases.len(),
                "unclassified_acquisitions":inventory.unclassified_acquisitions.len(),
                "unresolved_positions":inventory.unresolved_positions.len(),
                "ambiguous_purchase_order_groups":inventory.purchase_chronology.iter()
                    .filter(|g| g.unordered_trade_ids.len()>1).count(),
                "reported_wash_adjustments":inventory.reported_wash_adjustments.observations.len(),
                "unresolved_wash_adjustments":inventory.reported_wash_adjustments.unresolved.len(),
                "reported_closed_lots":inventory.reported_closed_lots.observations.len(),
                "unresolved_closed_lots":inventory.reported_closed_lots.unresolved.len(),
                "corporate_action_records":inventory.corporate_action_records,
                "transfer_records":inventory.transfer_records,"cash_records":inventory.cash_records,
            }),
        );
        runtime.insert(history).map_err(anyhow::Error::msg)?;
    }
    let unreported = accounts
        .keys()
        // An empty current account does not establish absence of historical
        // acquisitions. Report missing named-account evidence without guessing
        // either completeness or which relationships will trigger a tax rule.
        .filter(|name| !reports.contains_key(*name))
        .cloned()
        .collect::<Vec<_>>();
    Ok((
        runtime,
        json!({"schema_version":1,"kind":"native_opening_acquisition_evidence",
        "accounts":bound,"unreported_named_accounts":unreported,
        "source_authentication":"supplied_read_models_not_independently_reverified",
        "household_history_complete":false,"replacement_capacity_established":false,
        "tax_eligibility_evaluated":false,"replacement_capacity_seeded":false,
        "runtime_original_history_carried":!reports.is_empty()}),
    ))
}
