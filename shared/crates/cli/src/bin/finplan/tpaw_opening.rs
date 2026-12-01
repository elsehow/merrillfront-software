//! Opening marks and FX for Plan's native policy export. Cash separation uses
//! the same verified report adapter as accounting admission; no tax cost here.
use super::*;
use rust_decimal::Decimal;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct CashReport {
    reported_at: Date,
    positions_sha256: String,
    #[serde(with = "domain::decimal_serde")]
    cad_to_usd: Decimal,
}

pub(super) struct Valuation {
    pub mark: AccountValuation,
    pub cad_to_usd: f64,
    pub receipt: serde_json::Value,
}

pub(super) fn read(request: &PrepareRequest) -> Result<Option<Valuation>> {
    let Some(path) = &request.opening_request else {
        ensure!(
            request.opening_cash_report.is_none(),
            "a broker cash report requires an opening request"
        );
        return Ok(None);
    };
    ensure!(
        request.account_valuation.is_none(),
        "choose one opening valuation source"
    );
    let bytes = std::fs::read(path)?;
    let opening: crate::opening_trades::Request = serde_json::from_slice(&bytes)?;
    let first = request
        .lives
        .first()
        .context("opening valuation needs a life")?;
    let base = first.plan.parent();
    let mut loaded = plan_loader::load_for_scoring(&first.plan, base, None, 0, None)?;
    let valuation = opening.valuation()?;
    let cad_to_usd = valuation
        .cad_to_usd()
        .to_f64()
        .context("opening FX conversion")?;
    let mut cad_units = domain::currency::Currency::<domain::currency::CAD>::zero();
    let mut report_receipt = None;
    if let Some(report) = &request.opening_cash_report {
        let names = plan_loader::retirement::bind_continuation(
            &loaded.expanded,
            &loaded.compiled.log,
            &loaded.compiled.members,
        )?;
        let account = names
            .iter()
            .find(|a| a.contract.name == opening.account)
            .context("opening broker account is missing")?
            .id;
        let spec = loaded
            .expanded
            .accounts
            .iter()
            .flatten()
            .find(|a| a.name == opening.account)
            .context("opening broker specification is missing")?;
        let positions = base.unwrap_or_else(|| std::path::Path::new(".")).join(
            spec.lots_file
                .as_ref()
                .context("opening broker requires its positions report")?,
        );
        let bound = plan_loader::broker_cash::bind_currencies(
            &loaded.compiled.log,
            account,
            &positions,
            report.reported_at,
            crate::opening_trades::date(opening.as_of),
            report.cad_to_usd,
        )?;
        ensure!(
            bound.source.positions_sha256 == report.positions_sha256,
            "opening cash report differs from the declared positions source"
        );
        cad_units = bound.snapshot.cad;
        report_receipt = Some(
            serde_json::json!({"report":report,"usd_units":bound.snapshot.usd,
            "cad_units":cad_units,"tax_cost_admitted":false}),
        );
        loaded.compiled.log = bound.log;
    }
    opening.validate(&loaded)?;
    let mut mark = AccountValuation {
        account: opening.account.clone(),
        equity_usd: 0.,
        bond_usd: 0.,
        cash_usd: opening.cash_usd
            + (cad_units.amount() * valuation.cad_to_usd())
                .to_f64()
                .context("CAD cash valuation")?,
    };
    for lot in &opening.lots {
        match domain::asset_class::AssetClass::classify_symbol(&domain::symbol::Symbol::new(
            &lot.symbol,
        )) {
            domain::asset_class::AssetClass::Bond => mark.bond_usd += lot.value_usd,
            _ => mark.equity_usd += lot.value_usd,
        }
    }
    let receipt = serde_json::json!({"schema_version":1,"kind":"native_opening_valuation",
        "request_sha256":format!("{:x}",Sha256::digest(&bytes)),"source_revision":opening.source_revision,
        "as_of":opening.as_of,"account":opening.account,"cad_to_usd":valuation.cad_to_usd().to_string(),
        "cash_usd_available_for_trades":opening.cash_usd,"cash_total_value_usd":mark.cash_usd,
        "broker_cash":report_receipt,"worlds_generated":0,"accounting_admitted":false});
    Ok(Some(Valuation {
        mark,
        cad_to_usd,
        receipt,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn native_prepare_uses_opening_fx_and_counts_both_cash_currencies_once() {
        crate::opening_trades::tests::with_native_source_fixture(|_, opening, _, plan| {
            let base = plan.parent().unwrap();
            let csv = base.join("lots.csv");
            let raw = std::fs::read_to_string(&csv).unwrap().replace(
                "BASE_SUMMARY,2000,USD,20261002",
                "CAD,150,USD,20261002\nBASE_SUMMARY,2100,USD,20261002",
            );
            std::fs::write(&csv, &raw).unwrap();
            let path = base.join("opening.json");
            std::fs::write(&path, serde_json::to_vec(&opening).unwrap()).unwrap();
            let value = json!({"lives":[{"id":"fixture","title":"fixture","plan":plan,
                "child_count":0,"salary_end_year":2026,"home":"rent","housing_description":"fixture"}],
                "opening_request":path,"opening_cash_report":{
                    "reported_at":"2026-10-02","positions_sha256":format!("{:x}",Sha256::digest(raw.as_bytes())),
                    "cad_to_usd":opening.valuation().unwrap().cad_to_usd().to_string()}});
            let request: PrepareRequest = serde_json::from_value(value.clone()).unwrap();
            let valuation = read(&request).unwrap().unwrap();
            assert_eq!(valuation.cad_to_usd, 1. / opening.cad_per_usd);
            assert!((valuation.mark.cash_usd - 2100.).abs() < 1e-9);
            assert_eq!(valuation.receipt["cash_usd_available_for_trades"], 2000.);
            assert_eq!(valuation.receipt["broker_cash"]["tax_cost_admitted"], false);
            let bundle = prepare(request).unwrap();
            assert_eq!(bundle.cad_usd, valuation.cad_to_usd);
            assert_eq!(
                bundle
                    .native_accounting
                    .unwrap()
                    .currency
                    .initial_cad_to_usd,
                valuation.cad_to_usd
            );
            assert_eq!(bundle.opening_valuation, Some(valuation.receipt));
            for mutation in ["hash", "date", "missing_report", "missing_opening"] {
                let mut invalid = value.clone();
                match mutation {
                    "hash" => {
                        invalid["opening_cash_report"]["positions_sha256"] = json!("a".repeat(64))
                    }
                    "date" => invalid["opening_cash_report"]["reported_at"] = json!("2026-10-01"),
                    "missing_report" => {
                        invalid
                            .as_object_mut()
                            .unwrap()
                            .remove("opening_cash_report");
                    }
                    _ => {
                        invalid.as_object_mut().unwrap().remove("opening_request");
                    }
                }
                assert!(
                    read(&serde_json::from_value(invalid).unwrap()).is_err(),
                    "accepted {mutation}"
                );
            }
        });
    }
}
