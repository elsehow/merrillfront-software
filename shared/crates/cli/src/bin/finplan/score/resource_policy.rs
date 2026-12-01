//! Outcome accounting preferences from the actual continuation policy.
use anyhow::{Context, Result, ensure};
use serde_json::Value;

#[derive(Clone, Copy)]
pub(crate) struct Settings {
    pub gamma: f64,
    pub rho: f64,
    pub scope: &'static str,
}

pub(crate) fn settings(strategy: &str, params: &Value) -> Result<Settings> {
    let (gamma, rho, scope) = if strategy == "conditional-plan" {
        let spec: strategy::conditional_plan::native::NativeSpec =
            serde_json::from_value(params.clone())?;
        // The shared Plan controller has no pure time discount. Do not borrow
        // the old fixed-rent trial's preference or infer it from risk aversion.
        (
            f64::from(spec.assumptions.gamma),
            0.,
            "conditional_native_discounted_consumption_services_plus_post_tax_estate",
        )
    } else {
        (
            params["gamma"]
                .as_f64()
                .context("trade objective requires explicit risk aversion")?,
            params["time_preference"]
                .as_f64()
                .context("trade objective requires explicit time preference")?,
            "fixed_rent_reference_discounted_spending_plus_post_tax_estate",
        )
    };
    ensure!(
        gamma.is_finite() && gamma >= 0. && rho.is_finite() && rho >= 0.,
        "invalid resource preferences"
    );
    Ok(Settings { gamma, rho, scope })
}

/// The realised occupancy receipt identifies phase/rung/tenure. Resolve those
/// against a common bound native catalogue. Ambiguous branch-dependent homes
/// are unavailable rather than guessed from an arbitrary branch.
pub(super) fn housing_catalogue(
    strategy: &str,
    params: &Value,
) -> Result<Option<Vec<scoring::goal_utility::housing::Choice>>> {
    use scoring::goal_utility::housing::{Choice, Home};
    if strategy != "conditional-plan" {
        return Ok(None);
    }
    let spec: strategy::conditional_plan::native::NativeSpec =
        serde_json::from_value(params.clone())?;
    let mut homes = std::collections::BTreeMap::new();
    for catalogue in std::iter::once(spec.housing.as_ref())
        .chain(spec.shared.iter().map(|s| s.housing.as_ref()))
        .flatten()
    {
        for phase in &catalogue.phases {
            for (rung, choice) in phase.choices.iter().enumerate() {
                let home = Home {
                    bedrooms: choice.home.beds,
                    niceness_percentile: choice.home.price_percentile,
                };
                home.quality()?;
                let key = (
                    phase.id.clone(),
                    u8::try_from(rung)?,
                    choice.purchase.is_some(),
                );
                if homes.get(&key).is_some_and(|existing| existing != &home) {
                    return Ok(None);
                }
                homes.insert(key, home);
            }
        }
    }
    if homes.is_empty() {
        return Ok(None);
    }
    Ok(Some(
        homes
            .into_iter()
            .map(|((phase, rung, owned), home)| Choice {
                phase,
                rung,
                owned,
                home,
            })
            .collect(),
    ))
}

#[cfg(test)]
mod housing_tests {
    use super::*;
    use serde_json::json;
    fn params() -> Value {
        let forecast = json!({"income":[0.,0.],"essential":[100.,100.],"flexible":[10.,10.]});
        json!({"schema_version":1,"expected_wealth_usd":10000.,"assumptions":{"gamma":0.79,"stock_monthly":0.004,"bond_monthly":0.001,"stock_annual_log_variance":0.03},"own":forecast,"shared":[],
        "housing":{"cad_to_usd_at_pricing":0.73,"priority_demands":[],"contracts":{},"phases":[{"id":"family","start":0,"end":2,"choices":[
            {"home":{"beds":3,"price_percentile":80,"neighbourhood":"test","property_type":"condo"},"priority":0,"rent":[100.,100.],"purchase":null},
            {"home":{"beds":4,"price_percentile":50,"neighbourhood":"test","property_type":"house"},"priority":1,"rent":[200.,200.],"purchase":null}]}]}})
    }
    #[test]
    fn housing_catalogue_uses_characteristics_and_rejects_ambiguous_branch_identity() {
        let mut p = params();
        let out = housing_catalogue("conditional-plan", &p).unwrap().unwrap();
        assert_eq!(out[0].home.quality().unwrap(), 240.);
        assert_eq!(out[1].home.quality().unwrap(), 200.);
        assert!(!out[0].owned);
        p["shared"] =
            json!([{"until_month":1,"held_stock":0.5,"forecast":p["own"],"housing":p["housing"]}]);
        assert_eq!(
            housing_catalogue("conditional-plan", &p).unwrap().unwrap(),
            out
        );
        p["shared"][0]["housing"]["phases"][0]["choices"][0]["home"]["beds"] = json!(2);
        assert!(housing_catalogue("conditional-plan", &p).unwrap().is_none());
        assert!(
            housing_catalogue("other-policy", &Value::Null)
                .unwrap()
                .is_none()
        );
    }
}
