//! `TpawgHousingEstarHold` — [`TpawgWithHousing`](crate::tpawg_with_housing::TpawgWithHousing)
//! wrapped in the [`WithEstarHold`](crate::estar_hold::WithEstarHold) robust-hold
//! combinator (ADR 0103). The canonical buy-by-default household, but holding the
//! robust E\* equity until the open decisions resolve (~2030) instead of each
//! corner allocating at its own resolved optimum from t0.
//!
//! Same parameter SPACE as `tpawg-with-housing` (γ/tilt/ρ) — `e_star` and
//! `resume_year` are fixed inputs (from `finplan robust-equity` + the decision
//! calendar), NOT search dims, exactly as the housing selection is a configured
//! product rather than a BO dim (ADR 0074 Decision 4).

use events::EventLog;
use preference::PreferenceSnapshot;
use sim::optimizable::{OptimizableStrategy, ParameterSpace, StrategyConstructionError};

use crate::estar_hold::{EstarHoldPolicy, WithEstarHold};
use crate::tpawg_with_housing::{TpawgWithHousing, TpawgWithHousingParams};

/// `tpawg-with-housing` params + the robust-hold inputs. Serde-flattened so a
/// trial JSON carries γ/tilt/ρ (+ optional `housing`) at the top level alongside
/// `e_star` and `resume_year`.
#[derive(Debug, Clone, serde::Deserialize)]
pub struct TpawgHousingEstarHoldParams {
    #[serde(flatten)]
    pub inner: TpawgWithHousingParams,
    /// The robust equity to hold before the decisions resolve, real fraction in
    /// `0..=1` (from `finplan robust-equity`, e.g. `0.785`). A fixed input.
    pub e_star: f32,
    /// First calendar year the inner strategy resumes; E\* is held for every year
    /// strictly before it. Default 2031 — the year after the retirement /
    /// family-size resolution (base end_year 2047 vs alt 2030; births ~2027–2030).
    #[serde(default = "default_resume_year")]
    pub resume_year: i32,
}

fn default_resume_year() -> i32 {
    2031
}

/// The buy-by-default household holding robust E\* until the decisions resolve.
pub struct TpawgHousingEstarHold(WithEstarHold<TpawgWithHousing>);

impl_strategy_newtype!(TpawgHousingEstarHold, WithEstarHold<TpawgWithHousing>);

impl OptimizableStrategy for TpawgHousingEstarHold {
    type Params = TpawgHousingEstarHoldParams;

    /// Exactly the base's space — `e_star`/`resume_year` are fixed inputs, not
    /// search dims (mirrors the housing selection, ADR 0074 Dec 4).
    fn parameter_space() -> ParameterSpace {
        TpawgWithHousing::parameter_space()
    }

    fn from_params(
        params: TpawgHousingEstarHoldParams,
        plan: &EventLog,
        prefs: &PreferenceSnapshot,
    ) -> Result<Self, StrategyConstructionError> {
        let inner = TpawgWithHousing::from_params(params.inner, plan, prefs)?;
        Ok(TpawgHousingEstarHold(WithEstarHold::new(
            inner,
            [EstarHoldPolicy::new(params.e_star, params.resume_year)],
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameter_space_is_exactly_the_base() {
        assert_eq!(
            TpawgHousingEstarHold::parameter_space().dims.len(),
            TpawgWithHousing::parameter_space().dims.len()
        );
    }

    #[test]
    fn params_parse_with_estar_and_default_resume() {
        let p: TpawgHousingEstarHoldParams = serde_json::from_value(serde_json::json!({
            "gamma": 0.6758, "additional_spending_tilt": 0.0, "time_preference": 0.0,
            "e_star": 0.785
        }))
        .expect("params parse");
        assert!((p.e_star - 0.785).abs() < 1e-6);
        assert_eq!(p.resume_year, 2031);
        assert!(p.inner.housing.is_empty());
    }

    #[test]
    fn resume_year_overridable() {
        let p: TpawgHousingEstarHoldParams = serde_json::from_value(serde_json::json!({
            "gamma": 0.6758, "additional_spending_tilt": 0.0, "time_preference": 0.0,
            "e_star": 0.785, "resume_year": 2037,
            "housing": { "buy": [{ "phase": "family", "tier": "Upgrade" }] }
        }))
        .expect("params parse");
        assert_eq!(p.resume_year, 2037);
        assert_eq!(p.inner.housing.buy.len(), 1);
    }
}
