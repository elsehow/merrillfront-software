//! Supported comparison mechanics, distinct from universal tax certification
//! or predictive market calibration. The native admission path has already
//! validated the source deck, account routes and nominal policy. Completed
//! path reconciliation and actual replacement-loss evidence remain mandatory.
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) const CONTRACT: &str = "conditional_nominal_fund_shareholder_v1";

pub(super) fn receipt(manifest: &Value) -> Value {
    let binding = &manifest["binding"];
    let investment = &binding["investment_accounting"];
    let market = &binding["market_inputs"];
    let mut blockers = BTreeSet::new();
    let mut assumptions = BTreeSet::new();
    if manifest["decision"]["strategy"] != "conditional-plan"
        || !binding["household_accounting"].is_object()
    {
        blockers.insert("requires_conditional_nominal_accounting".to_owned());
    }
    for (key, expected) in [
        ("annual_tax_aggregation", "source_date_nominal"),
        ("loss_carryforward_units", "nominal_native_currency"),
        (
            "us_replacement_matching",
            sim::portfolio_state::US_REPLACEMENT_MATCHING_CONTRACT,
        ),
        (
            "us_reversal_tax_date",
            "source_sale_date_with_match_valuation",
        ),
        (
            "us_inheritance_loss_windows",
            sim::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION,
        ),
        (
            "basis_units",
            "nominal_cost_reexpressed_in_real_units_each_growth_step",
        ),
        ("bond_model", "dated_account_funds_require_named_bonds"),
        (
            "direct_bond_tax_scope",
            "not_applicable_fund_shares_or_deferred_funds",
        ),
        ("oid", "not_applicable_to_fund_shareholder"),
    ] {
        if investment[key] != expected {
            blockers.insert(format!("unsupported_{key}"));
        }
    }
    if investment["schema_version"] != 2 {
        blockers.insert("unsupported_investment_accounting_schema".into());
    }
    if market["kind"] != "dated_market_inputs_v1"
        || market["bond_coverage"] != "require_named"
        || !market["accounts"].is_object()
        || market["accounts"] != investment["account_fund_routes"]
    {
        blockers.insert("requires_bound_named_fund_market".into());
    }
    // Broad legacy flags intentionally remain false. This contract describes
    // supported mechanics under declared inputs, not empirical certainty.
    if market["calibration_validated"] != false || investment["tax_reference_validated"] != false {
        blockers.insert("unexpected_blanket_validation_claim".into());
    }
    if let Some(limits) = investment["limitations"].as_array() {
        for limit in limits {
            match limit.as_str() {
                // Replaced by this finite capability contract and the required
                // actual-path evidence, never by a blanket true flag.
                Some(
                    "fund_calibration_pending"
                    | "tax_reference_validation_pending"
                    | "loss_deferral_identity_quantity_and_history_unverified",
                ) => {}
                Some(
                    code @ ("monthly_positive_economic_net_income_distribution_assumption"
                    | "fund_capital_distribution_policy_unresolved"
                    | "fund_tax_elections_flows_and_in_kind_redemptions_unmodeled"
                    | "prefix_monthly_positive_economic_net_income_distribution_assumption"
                    | "prefix_fund_capital_distributions_unmodeled"
                    | "observed_ex_date_reinvestment_not_payment_date_tax_ledger"
                    | "future_fund_payout_entitlement_uses_monthly_event_order_not_daily_ex_dates"),
                ) => {
                    assumptions.insert(code.to_owned());
                }
                Some(code) => {
                    blockers.insert(code.to_owned());
                }
                None => {
                    blockers.insert("malformed_investment_limitation".into());
                }
            }
        }
    } else {
        blockers.insert("missing_investment_limitations".into());
    }
    if let Some(limits) = market["fund_model_limitations"].as_array() {
        for limit in limits {
            if !investment["limitations"]
                .as_array()
                .is_some_and(|v| v.contains(limit))
            {
                blockers.insert("market_assumption_missing_from_accounting".into());
            }
        }
    }
    assumptions.insert(sim::portfolio_state::SPOUSE_IRA_ASSUMPTION.into());
    assumptions.insert(sim::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION.into());
    assumptions.insert("us_spousal_matching_requires_marriage_at_both_transactions".into());
    assumptions.insert("historical_block_bootstrap_is_a_future_market_model".into());
    assumptions.insert("declared_fund_histories_and_prefixes_are_proxies".into());
    if !market["deck"]["equity_proxy"].is_null() {
        assumptions
            .insert("equity_total_return_proxy_retains_base_dividend_and_withholding_legs".into());
    } else {
        assumptions.insert("base_equity_universe_and_weights_are_not_exact_global_mcw".into());
    }
    json!({
        "schema_version":1, "contract":CONTRACT,
        "supported":blockers.is_empty(), "blockers":blockers,
        "assumptions":assumptions,
        "required_evidence":["source_bound_opening_accounting", "completed_nominal_path_reconciliation",
            "all_evaluated_arms_replacement_loss_audit", "independent_confirmation_of_selected_improvement"],
        "certifies_tax_law":false, "certifies_market_prediction":false,
        "recommendation_authority":false, "execution_authority":false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn manifest() -> Value {
        json!({"decision":{"strategy":"conditional-plan"}, "binding":{
            "household_accounting":{},
            "market_inputs":{"kind":"dated_market_inputs_v1", "bond_coverage":"require_named",
                "accounts":{"broker":{"kind":"bond_fund"}}, "calibration_validated":false},
            "investment_accounting":{"schema_version":2,
                "annual_tax_aggregation":"source_date_nominal", "loss_carryforward_units":"nominal_native_currency",
                "us_replacement_matching":sim::portfolio_state::US_REPLACEMENT_MATCHING_CONTRACT,
                "us_inheritance_loss_windows":sim::portfolio_state::SPOUSAL_DEATH_LOSS_CONVENTION,
                "us_reversal_tax_date":"source_sale_date_with_match_valuation",
                "basis_units":"nominal_cost_reexpressed_in_real_units_each_growth_step",
                "bond_model":"dated_account_funds_require_named_bonds",
                "direct_bond_tax_scope":"not_applicable_fund_shares_or_deferred_funds",
                "oid":"not_applicable_to_fund_shareholder", "tax_reference_validated":false,
                "account_fund_routes":{"broker":{"kind":"bond_fund"}},
                "limitations":["fund_calibration_pending", "tax_reference_validation_pending",
                    "loss_deferral_identity_quantity_and_history_unverified",
                    "prefix_fund_capital_distributions_unmodeled"]}}})
    }

    #[test]
    fn scope_preserves_declared_spousal_assumptions_and_requires_actual_execution_evidence() {
        let input = manifest();
        let result = receipt(&input);
        assert_eq!(result["supported"], true);
        assert_eq!(result["blockers"], json!([]));
        assert!(
            result["assumptions"]
                .as_array()
                .unwrap()
                .contains(&json!("prefix_fund_capital_distributions_unmodeled"))
        );
        assert_eq!(result["required_evidence"].as_array().unwrap().len(), 4);
        assert_eq!(result["certifies_tax_law"], false);
        assert_eq!(
            input["binding"]["investment_accounting"]["tax_reference_validated"],
            false
        );
        assert_eq!(
            input["binding"]["market_inputs"]["calibration_validated"],
            false
        );
    }

    #[test]
    fn scope_cannot_admit_unknown_mechanics_or_incomplete_accounting() {
        let original = manifest();
        for (parent, key) in [
            ("investment_accounting", "annual_tax_aggregation"),
            ("investment_accounting", "loss_carryforward_units"),
            ("investment_accounting", "oid"),
            ("investment_accounting", "us_replacement_matching"),
            ("investment_accounting", "us_inheritance_loss_windows"),
            ("investment_accounting", "us_reversal_tax_date"),
            ("market_inputs", "bond_coverage"),
            ("investment_accounting", "account_fund_routes"),
        ] {
            let mut changed = original.clone();
            changed["binding"][parent][key] = Value::Null;
            let result = receipt(&changed);
            assert_eq!(result["supported"], false, "{key}");
            assert!(!result["blockers"].as_array().unwrap().is_empty(), "{key}");
        }
        for code in [
            "unimplemented_tax_rule",
            "no_premium_amortization_election",
            "oid_not_modeled",
        ] {
            let mut changed = original.clone();
            changed["binding"]["investment_accounting"]["limitations"]
                .as_array_mut()
                .unwrap()
                .push(code.into());
            assert!(
                receipt(&changed)["blockers"]
                    .as_array()
                    .unwrap()
                    .contains(&json!(code))
            );
        }
        let mut changed = original;
        changed["binding"]["market_inputs"]["fund_model_limitations"] =
            json!(["undeclared_new_assumption"]);
        assert_eq!(receipt(&changed)["supported"], false);
    }
}
