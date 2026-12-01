//! Allocation is part of a joint decision, not permission to change the
//! household, preferences or accounting. Bind the entire declared set before
//! capturing worlds. The fixed-basket study path is unchanged when absent.
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::Path};
use strategy::conditional_plan::native::{NativeSpec, PreparedNative};

/// Model-claim gate for the shared trade reducer. Reuse typed policy validation;
/// equal opening securities alone cannot excuse a changed future allocation.
pub(crate) fn matched_continuation(
    path: &Path,
    request: &super::opening_trades::Request,
    reference: &str,
    candidate: &str,
    market: Option<&sim::MarketSpec>,
) -> Result<(bool, f64)> {
    let input: Input = serde_json::from_slice(&std::fs::read(path)?)?;
    let spec = input
        .policies
        .iter()
        .find(|p| p.id == reference)
        .context("missing reference continuation")?
        .params
        .clone();
    let gamma = f64::from(spec.assumptions.gamma);
    let bound = BoundPolicies::bind(
        input,
        &canonical(spec, market)?,
        request.candidates.iter().map(|c| c.id.as_str()),
        market,
    )?;
    anyhow::ensure!(
        request.candidates.iter().any(|c| c.id == candidate),
        "missing candidate continuation"
    );
    Ok((bound.params(reference) == bound.params(candidate), gamma))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    schema_version: u32,
    policies: Vec<Arm>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Arm {
    id: String,
    params: NativeSpec,
}

#[derive(Serialize)]
pub(super) struct BoundPolicies {
    schema_version: u32,
    frame: Value,
    policies: BTreeMap<String, Value>,
}

fn canonical(spec: NativeSpec, market: Option<&sim::MarketSpec>) -> Result<Value> {
    match market {
        Some(market) => PreparedNative::for_market(spec.clone(), market),
        None => PreparedNative::new(spec.clone()),
    }
    .context("invalid conditional allocation policy")?;
    Ok(serde_json::to_value(spec)?)
}

/// This is the complete policy with ONLY declared held shares removed. Do not
/// normalize forecasts, source lives, fork dates, housing, anchors or beliefs.
fn frame(params: &Value) -> Value {
    let mut result = params.clone();
    for stretch in result["shared"]
        .as_array_mut()
        .expect("typed native policy")
    {
        stretch["held_stock"] = Value::Null;
    }
    result
}

fn hash(value: &impl Serialize) -> Result<String> {
    Ok(super::output::sha256_hex(&serde_json::to_vec(value)?))
}

impl BoundPolicies {
    pub(super) fn load<'a>(
        path: &Path,
        trial: &Value,
        candidates: impl Iterator<Item = &'a str>,
        market: &sim::MarketSpec,
    ) -> Result<Self> {
        Self::bind(
            serde_json::from_slice(&std::fs::read(path)?)?,
            trial,
            candidates,
            Some(market),
        )
    }

    fn bind<'a>(
        input: Input,
        trial: &Value,
        candidates: impl Iterator<Item = &'a str>,
        market: Option<&sim::MarketSpec>,
    ) -> Result<Self> {
        ensure!(
            input.schema_version == 1,
            "unsupported conditional policy set"
        );
        let base = canonical(serde_json::from_value(trial.clone())?, market)?;
        let expected = frame(&base);
        let mut policies = BTreeMap::new();
        for arm in input.policies {
            let value = canonical(arm.params, market)?;
            ensure!(
                frame(&value) == expected,
                "conditional allocation alternatives may change held shares only"
            );
            ensure!(
                policies.insert(arm.id, value).is_none(),
                "duplicate conditional policy arm"
            );
        }
        let ids: std::collections::BTreeSet<_> =
            candidates.chain(std::iter::once("hold")).collect();
        ensure!(
            policies
                .keys()
                .map(String::as_str)
                .collect::<std::collections::BTreeSet<_>>()
                == ids,
            "conditional policies must cover exactly hold and every opening candidate"
        );
        ensure!(
            policies.get("hold") == Some(&base),
            "hold must retain the trial's conditional policy"
        );
        Ok(Self {
            schema_version: 1,
            frame: expected,
            policies,
        })
    }

    pub(super) fn params(&self, id: &str) -> Value {
        self.policies[id].clone()
    }

    pub(super) fn receipt(&self, id: &str, opening: &Value) -> Result<Value> {
        let policy = &self.policies[id];
        Ok(json!({
            "schema_version":1,
            "kind":"conditional_allocation_and_opening_trade",
            "set_sha256":hash(self)?,
            "policy_frame_sha256":hash(&self.frame)?,
            "policy_sha256":hash(policy)?,
            "intervention_sha256":hash(&json!({"policy":policy,"opening_trade":opening["intervention_sha256"]}))?,
            "execution_authority":false,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dated_allocation_policies_require_the_same_resolved_observations() {
        let (dir, manifest) = crate::market_inputs::tests::fixture();
        let inputs =
            crate::market_inputs::load(&crate::market_inputs::tests::write(dir.path(), &manifest))
                .unwrap();
        let forecast = sim::market_forecast::DatedForecast::bind(&inputs.deck).unwrap();
        let moments = forecast.opening_moments(&inputs.deck).unwrap();
        let currency = sim::currency_accounting::CurrencyPolicy::from_shared_calendar(
            0.73,
            inputs.deck.columns(),
        )
        .unwrap();
        let mut base = policy();
        base["schema_version"] = json!(2);
        base["dated_market_forecast"] = json!(forecast);
        base["accounting"] = json!({"schema_version":1,"currency":currency,
            "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}});
        base["assumptions"]["stock_monthly"] = json!(moments.stock_monthly);
        base["assumptions"]["bond_monthly"] = json!(moments.bond_monthly);
        base["assumptions"]["stock_annual_log_variance"] = json!(moments.stock_annual_log_variance);
        let mut alternative = base.clone();
        alternative["shared"][0]["held_stock"] = json!(0.8);
        assert!(bind(&base, alternative.clone()).is_err()); // A declaration alone cannot resolve a dated deck.
        let check = |other, market: &sim::MarketSpec| {
            BoundPolicies::bind(
                serde_json::from_value(json!({"schema_version":1,"policies":[
                    {"id":"hold","params":base},{"id":"alternative","params":other}
                ]}))
                .unwrap(),
                &base,
                ["alternative"].into_iter(),
                Some(market),
            )
        };
        assert!(check(alternative.clone(), &inputs.market_spec()).is_ok());
        assert!(check(alternative.clone(), &sim::MarketSpec::V7Historical).is_err());
        let policy_path = dir.path().join("policies.json");
        std::fs::write(
            &policy_path,
            serde_json::to_vec(&json!({"schema_version":1,"policies":[
                {"id":"hold","params":base}, {"id":"baseline","params":base},
                {"id":"alternative","params":alternative}
            ]}))
            .unwrap(),
        )
        .unwrap();
        let request = serde_json::from_value(json!({"schema_version":2,"account":"broker",
        "as_of":"2026-10-05","source_revision":"a".repeat(64),"cash_usd":0.,"cad_per_usd":1.5,
        "lots":[],"candidates":[
            {"id":"baseline","sales":[],"buys":[],"fees_usd":0.},
            {"id":"alternative","sales":[],"buys":[],"fees_usd":0.}
        ]}))
        .unwrap();
        assert!(
            matched_continuation(&policy_path, &request, "baseline", "alternative", None).is_err()
        );
        let (matched, gamma) = matched_continuation(
            &policy_path,
            &request,
            "baseline",
            "alternative",
            Some(&inputs.market_spec()),
        )
        .unwrap();
        assert!(!matched); // Same opening securities cannot hide a changed continuation.
        assert!((gamma - 0.79).abs() < 1e-6);
        alternative["dated_market_forecast"]["observations_sha256"] = json!("a".repeat(64));
        assert!(check(alternative, &inputs.market_spec()).is_err());
    }

    fn policy() -> Value {
        let forecast =
            json!({"income":vec![0.;24],"essential":vec![100.;24],"flexible":vec![0.;24]});
        json!({"schema_version":1,"expected_wealth_usd":100000.,
            "assumptions":{"gamma":0.79,"stock_monthly":0.004,"bond_monthly":0.001,"stock_annual_log_variance":0.03},
            "own":forecast,"own_source":{"path":"life.yaml","fingerprint":"a".repeat(64)},
            "shared":[{"until_month":12,"held_stock":0.6,"forecast":forecast,
                "source":{"path":"shared.yaml","fingerprint":"b".repeat(64)}}]})
    }
    fn bind(base: &Value, alternative: Value) -> Result<BoundPolicies> {
        BoundPolicies::bind(
            serde_json::from_value(json!({"schema_version":1,"policies":[
                {"id":"hold","params":base},{"id":"alternative","params":alternative}
            ]}))?,
            base,
            ["alternative"].into_iter(),
            None,
        )
    }
    #[test]
    fn allocation_and_exact_basket_jointly_identify_the_intervention() {
        let base = policy();
        let mut alternative = base.clone();
        alternative["shared"][0]["held_stock"] = json!(0.8);
        let bound = bind(&base, alternative).unwrap();
        let opening = json!({"intervention_sha256":"c".repeat(64)});
        let a = bound.receipt("hold", &opening).unwrap();
        let b = bound.receipt("alternative", &opening).unwrap();
        assert_eq!(a["set_sha256"], b["set_sha256"]);
        assert_eq!(a["policy_frame_sha256"], b["policy_frame_sha256"]);
        assert_ne!(a["policy_sha256"], b["policy_sha256"]);
        assert_ne!(a["intervention_sha256"], b["intervention_sha256"]);
        let other = bound
            .receipt(
                "alternative",
                &json!({"intervention_sha256":"d".repeat(64)}),
            )
            .unwrap();
        assert_eq!(b["policy_sha256"], other["policy_sha256"]);
        assert_ne!(b["intervention_sha256"], other["intervention_sha256"]);
    }
    #[test]
    fn common_frame_cannot_hide_other_policy_changes() {
        let base = policy();
        for (pointer, value) in [
            ("/expected_wealth_usd", json!(200000.)),
            ("/assumptions/gamma", json!(1.2)),
            ("/assumptions/stock_monthly", json!(0.006)),
            ("/own/income/1", json!(900.)),
            ("/own_source/fingerprint", json!("d".repeat(64))),
            ("/shared/0/source/path", json!("different-life.yaml")),
            ("/shared/0/until_month", json!(10)),
            ("/shared/0/forecast/essential/0", json!(1.)),
        ] {
            let mut changed = base.clone();
            *changed.pointer_mut(pointer).unwrap() = value;
            assert!(bind(&base, changed).is_err(), "{pointer}");
        }
        let mut changed = base.clone();
        changed["shared"][0]["held_stock"] = json!(1.1);
        assert!(bind(&base, changed).is_err());
    }
    #[test]
    fn candidates_cannot_change_currency_or_tax_accounting() {
        let mut base = policy();
        base["schema_version"] = json!(2);
        base["accounting"] = json!({"schema_version":1,
            "currency":{"initial_cad_to_usd":0.73,"expected_us_inflation_annual":0.02,"expected_ca_inflation_annual":0.025},
            "tax_tables":{"opening_year":2026,"opening_index":{"us":"1","ca":"1"}}});
        let mut allocation = base.clone();
        allocation["shared"][0]["held_stock"] = json!(0.8);
        assert!(bind(&base, allocation.clone()).is_ok());
        for (pointer, value) in [
            ("/accounting/currency/initial_cad_to_usd", json!(0.9)),
            (
                "/accounting/currency/expected_us_inflation_annual",
                json!(0.04),
            ),
            (
                "/accounting/currency/expected_ca_inflation_annual",
                json!(0.04),
            ),
            ("/accounting/tax_tables/opening_index/ca", json!("2")),
        ] {
            let mut changed = allocation.clone();
            *changed.pointer_mut(pointer).unwrap() = value;
            assert!(bind(&base, changed).is_err(), "{pointer}");
        }
    }
    #[test]
    fn exact_membership_and_fixed_hold_are_required() {
        let base = policy();
        let mut input = json!({"schema_version":1,"policies":[
            {"id":"hold","params":base},{"id":"alternative","params":base}
        ]});
        let check = |v| {
            BoundPolicies::bind(
                serde_json::from_value(v).unwrap(),
                &base,
                ["alternative"].into_iter(),
                None,
            )
            .is_err()
        };
        input["policies"][0]["params"]["shared"][0]["held_stock"] = json!(0.2);
        assert!(check(input.clone()));
        input["policies"][0]["params"] = base.clone();
        input["policies"][1]["id"] = json!("unknown");
        assert!(check(input.clone()));
        input["policies"][1]["id"] = json!("hold");
        assert!(check(input.clone()));
        input["policies"].as_array_mut().unwrap().pop();
        assert!(check(input));
    }
}
