//! Reference observations from the native accounting loop, not another ledger.
//!
//! Construction holds the spending surprise at zero at each decision while the
//! ordinary runner applies accounts, taxes, housing and returns. A subsequent
//! run can consume the captured reference without resetting it to realized
//! wealth. The caller must bind the engine, policy, accounting, opening inputs
//! and declared reference world before construction; scoring/confirmation
//! futures must never be used to construct this reference.
//! The reference's adopted opening inputs precede proposed opening trades:
//! fees and realized losses change actual wealth, not the reference baseline.
use super::{CurrentBudget, ForecastPolicy, PolicyError};
use crate::tpaw::single_month::TpawExpectedRunData;
use std::sync::Arc;

pub(super) mod archive;

/// Explicit monthly coordinates for continuing an already admitted reference.
/// The price ratio converts original-base real USD into current-base real USD;
/// it comes from observed inflation between the two origins, never sampled
/// future inflation or the ratio of actual to expected portfolio wealth.
/// This is a coordinate transform, not authority to change the adopted policy.
#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Refresh {
    pub original_month: cashflow::YearMonth,
    pub current_month: cashflow::YearMonth,
    pub current_usd_per_original_usd: f64,
}

impl Refresh {
    fn offset(self) -> Result<usize, PolicyError> {
        let months = (i64::from(self.current_month.year()) - i64::from(self.original_month.year()))
            * 12
            + i64::from(self.current_month.month())
            - i64::from(self.original_month.month());
        if months < 0
            || !self.current_usd_per_original_usd.is_finite()
            || self.current_usd_per_original_usd <= 0.
            || (months == 0 && self.current_usd_per_original_usd != 1.)
        {
            return Err(PolicyError("invalid reference refresh coordinates"));
        }
        usize::try_from(months).map_err(|_| PolicyError("reference refresh month overflow"))
    }
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Month {
    source: usize,
    data: TpawExpectedRunData,
}

/// Result of an explicit reference run. Restoring its observations validates
/// shape and numbers; attachment also requires the bound policy's complete
/// horizon and source sequence. The caller must check the retained observation
/// hash and input provenance before restoration. This does not grant adoption
/// across changed household inputs, dates or policies, or estimate MC means.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(try_from = "StoredReference")]
pub struct AccountedReference {
    binding: String,
    months: Vec<Month>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredReference {
    binding: String,
    months: Vec<Month>,
}

impl TryFrom<StoredReference> for AccountedReference {
    type Error = PolicyError;

    fn try_from(stored: StoredReference) -> Result<Self, Self::Error> {
        let reference = Self {
            binding: stored.binding,
            months: stored.months,
        };
        reference.validate()?;
        Ok(reference)
    }
}

fn valid_observation(data: &TpawExpectedRunData) -> bool {
    [
        data.wealth_starting,
        data.financial_wealth_starting,
        f64::from(data.elasticity_of_flexible_goals_wrt_wealth),
        f64::from(data.elasticity_of_legacy_goals_wrt_wealth),
    ]
    .iter()
    .all(|v| v.is_finite())
        && data.financial_wealth_starting >= 0.
}

impl AccountedReference {
    fn validate(&self) -> Result<(), PolicyError> {
        if !valid_binding(&self.binding)
            || self.months.is_empty()
            || self.months.iter().any(|m| !valid_observation(&m.data))
        {
            return Err(PolicyError("invalid retained accounting reference"));
        }
        Ok(())
    }

    pub fn binding(&self) -> &str {
        &self.binding
    }
    pub fn financial_wealth(&self) -> Vec<f64> {
        self.months
            .iter()
            .map(|m| m.data.financial_wealth_starting)
            .collect()
    }
}

#[derive(Clone, Default)]
pub(super) enum Mode {
    #[default]
    Scheduled,
    Capture {
        binding: String,
        horizon: usize,
        months: Vec<Month>,
    },
    Accounted {
        original: Arc<AccountedReference>,
        offset: usize,
        source_offset: usize,
        usd_scale: f64,
    },
}

fn valid_binding(binding: &str) -> bool {
    binding.len() == 64 && binding.bytes().all(|b| b.is_ascii_hexdigit())
}

impl Mode {
    pub(super) fn capture(binding: String, horizon: usize) -> Result<Self, PolicyError> {
        if !valid_binding(&binding) || horizon == 0 {
            return Err(PolicyError(
                "reference requires a bound identity and nonempty horizon",
            ));
        }
        Ok(Self::Capture {
            binding,
            horizon,
            months: Vec::with_capacity(horizon),
        })
    }

    pub(super) fn accounted(
        binding: &str,
        reference: AccountedReference,
        horizon: usize,
        source_at: impl Fn(usize) -> usize,
    ) -> Result<Self, PolicyError> {
        reference.validate()?;
        if reference.binding != binding
            || reference.months.len() != horizon
            || reference
                .months
                .iter()
                .enumerate()
                .any(|(m, row)| row.source != source_at(m))
        {
            return Err(PolicyError(
                "accounted reference differs from the bound continuation",
            ));
        }
        Ok(Self::Accounted {
            original: Arc::new(reference),
            offset: 0,
            source_offset: 0,
            usd_scale: 1.,
        })
    }

    /// Preserve the complete original observations; select their calendar
    /// suffix without rebinding, mutating, or recapturing expected wealth.
    /// Only expired leading source segments may disappear from the schedule.
    pub(super) fn continued(
        original_binding: &str,
        reference: AccountedReference,
        refresh: Refresh,
        horizon: usize,
        source_at: impl Fn(usize) -> usize,
    ) -> Result<Self, PolicyError> {
        reference.validate()?;
        let offset = refresh.offset()?;
        let remaining = reference
            .months
            .get(offset..)
            .filter(|rows| !rows.is_empty() && rows.len() == horizon)
            .ok_or(PolicyError("reference refresh changes the terminal month"))?;
        let source_offset = remaining[0].source;
        let usd_scale = refresh.current_usd_per_original_usd;
        if reference.binding != original_binding
            || remaining.iter().enumerate().any(|(m, row)| {
                row.source.checked_sub(source_offset) != Some(source_at(m))
                    || !valid_observation(&scaled(row.data, usd_scale))
            })
        {
            return Err(PolicyError(
                "reference refresh differs from the remaining continuation",
            ));
        }
        Ok(Self::Accounted {
            original: Arc::new(reference),
            offset,
            source_offset,
            usd_scale,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn at_decision(
        &mut self,
        month: usize,
        source: usize,
        policy: &ForecastPolicy,
        balance: f64,
        budget: CurrentBudget,
        scheduled: &TpawExpectedRunData,
    ) -> Result<TpawExpectedRunData, PolicyError> {
        match self {
            Self::Scheduled => Ok(*scheduled),
            Self::Capture {
                horizon, months, ..
            } => {
                if month != months.len() || month >= *horizon {
                    return Err(PolicyError(
                        "reference observations must cover consecutive months",
                    ));
                }
                let data = policy.reference_data(month, balance, budget);
                if !valid_observation(&data) {
                    return Err(PolicyError("nonfinite accounted reference observation"));
                }
                months.push(Month { source, data });
                Ok(data)
            }
            Self::Accounted {
                original,
                offset,
                source_offset,
                usd_scale,
            } => {
                let row = original
                    .months
                    .get(
                        month
                            .checked_add(*offset)
                            .ok_or(PolicyError("reference month overflow"))?,
                    )
                    .filter(|row| row.source.checked_sub(*source_offset) == Some(source))
                    .ok_or(PolicyError(
                        "accounted reference is missing this source/month",
                    ))?;
                Ok(scaled(row.data, *usd_scale))
            }
        }
    }

    pub(super) fn finish(self) -> Result<AccountedReference, PolicyError> {
        match self {
            Self::Capture {
                binding,
                horizon,
                months,
            } if months.len() == horizon => Ok(AccountedReference { binding, months }),
            _ => Err(PolicyError("no complete captured accounting reference")),
        }
    }
}

fn scaled(mut data: TpawExpectedRunData, usd_scale: f64) -> TpawExpectedRunData {
    data.wealth_starting *= usd_scale;
    data.financial_wealth_starting *= usd_scale;
    data
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conditional_plan::{Assumptions, Forecast};

    #[test]
    fn continued_reference_advances_calendar_and_units_without_resetting_wealth() {
        let binding = "a".repeat(64);
        let reference = AccountedReference {
            binding: binding.clone(),
            months: (0..4)
                .map(|m| Month {
                    source: m / 2,
                    data: TpawExpectedRunData {
                        wealth_starting: 1200. - m as f64 * 100.,
                        financial_wealth_starting: 1000. - m as f64 * 100.,
                        elasticity_of_flexible_goals_wrt_wealth: 0.75,
                        elasticity_of_legacy_goals_wrt_wealth: 0.5,
                    },
                })
                .collect(),
        };
        let original = serde_json::to_vec(&reference).unwrap();
        let refresh = Refresh {
            original_month: cashflow::YearMonth::new(2026, 12).unwrap(),
            current_month: cashflow::YearMonth::new(2027, 2).unwrap(),
            current_usd_per_original_usd: 1.1,
        };
        let restored: Refresh =
            serde_json::from_slice(&serde_json::to_vec(&refresh).unwrap()).unwrap();
        let mut continued =
            Mode::continued(&binding, reference.clone(), restored, 2, |_| 0).unwrap();
        let policy = ForecastPolicy::new(
            Forecast {
                income: vec![0.; 2],
                essential: vec![10.; 2],
                flexible: vec![20.; 2],
            },
            400.,
            Assumptions {
                gamma: 2.,
                stock_monthly: 0.004,
                bond_monthly: 0.001,
                stock_annual_log_variance: 0.03,
            },
        )
        .unwrap();
        let budget = CurrentBudget {
            income: 0.,
            essential: 10.,
            flexible: 20.,
        };
        let fresh = policy.reference_data(0, 400., budget);
        for actual in [400., 1600.] {
            let data = continued
                .at_decision(0, 0, &policy, actual, budget, &fresh)
                .unwrap();
            assert!((data.financial_wealth_starting - 880.).abs() < 1e-10);
            assert!((data.wealth_starting - 1100.).abs() < 1e-10);
            assert_eq!(data.elasticity_of_flexible_goals_wrt_wealth, 0.75);
            assert_eq!(data.elasticity_of_legacy_goals_wrt_wealth, 0.5);
        }
        assert_eq!(serde_json::to_vec(&reference).unwrap(), original);
        assert!(
            continued
                .at_decision(0, 1, &policy, 400., budget, &fresh)
                .is_err()
        );
        assert!(
            continued
                .at_decision(2, 0, &policy, 400., budget, &fresh)
                .is_err()
        );
        assert!(Mode::continued(&binding, reference.clone(), refresh, 1, |_| 0).is_err());
        assert!(Mode::continued(&binding, reference.clone(), refresh, 2, |m| m).is_err());
        assert!(Mode::continued(&"b".repeat(64), reference.clone(), refresh, 2, |_| 0).is_err());
        // Before the fork both source coordinates still remain; at the fork
        // the expired leading source disappears, not the reference history.
        let before = Refresh {
            current_month: cashflow::YearMonth::new(2027, 1).unwrap(),
            ..refresh
        };
        assert!(
            Mode::continued(&binding, reference.clone(), before, 3, |m| usize::from(
                m > 0
            ))
            .is_ok()
        );
        for scale in [0., -1., f64::NAN, f64::INFINITY, f64::MAX] {
            assert!(
                Mode::continued(
                    &binding,
                    reference.clone(),
                    Refresh {
                        current_usd_per_original_usd: scale,
                        ..refresh
                    },
                    2,
                    |_| 0
                )
                .is_err()
            );
        }
        for month in [
            cashflow::YearMonth::new(2026, 11).unwrap(),
            cashflow::YearMonth::new(2027, 4).unwrap(),
        ] {
            assert!(
                Mode::continued(
                    &binding,
                    reference.clone(),
                    Refresh {
                        current_month: month,
                        ..refresh
                    },
                    2,
                    |_| 0
                )
                .is_err()
            );
        }
        let same = Refresh {
            current_month: refresh.original_month,
            current_usd_per_original_usd: 1.,
            ..refresh
        };
        assert!(Mode::continued(&binding, reference.clone(), same, 4, |m| m / 2).is_ok());
        assert!(
            Mode::continued(
                &binding,
                reference,
                Refresh {
                    current_usd_per_original_usd: 1.1,
                    ..same
                },
                4,
                |m| m / 2
            )
            .is_err()
        );
    }

    #[test]
    fn only_complete_ordered_source_bound_references_can_be_consumed() {
        let policy = ForecastPolicy::new(
            Forecast {
                income: vec![0.; 2],
                essential: vec![10.; 2],
                flexible: vec![20.; 2],
            },
            1000.,
            Assumptions {
                gamma: 2.,
                stock_monthly: 0.004,
                bond_monthly: 0.001,
                stock_annual_log_variance: 0.03,
            },
        )
        .unwrap();
        let budget = CurrentBudget {
            income: 0.,
            essential: 10.,
            flexible: 20.,
        };
        let scheduled = policy.reference_data(0, 1000., budget);
        assert!(Mode::capture("unbound".into(), 2).is_err());
        let binding = "a".repeat(64);
        let mut mode = Mode::capture(binding.clone(), 2).unwrap();
        assert!(mode.clone().finish().is_err());
        assert!(
            mode.at_decision(1, 0, &policy, 1000., budget, &scheduled)
                .is_err()
        );
        mode.at_decision(0, 0, &policy, 1000., budget, &scheduled)
            .unwrap();
        assert!(mode.clone().finish().is_err());
        assert!(
            mode.at_decision(1, 1, &policy, f64::NAN, budget, &scheduled)
                .is_err()
        );
        mode.at_decision(1, 1, &policy, 900., budget, &scheduled)
            .unwrap();
        let reference = mode.finish().unwrap();
        assert_eq!(reference.financial_wealth(), vec![1000., 900.]);
        // A process restart must retain the captured baseline, not recalculate
        // it from the refreshed account's actual balance. Serialization keeps
        // the existing observation-hash payload unchanged.
        let bytes = serde_json::to_vec(&reference).unwrap();
        let restored: AccountedReference = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(serde_json::to_vec(&restored).unwrap(), bytes);
        let mut incomplete = serde_json::to_value(&reference).unwrap();
        incomplete["months"].as_array_mut().unwrap().pop();
        let incomplete: AccountedReference = serde_json::from_value(incomplete).unwrap();
        assert!(Mode::accounted(&binding, incomplete, 2, |m| m).is_err());
        for (pointer, invalid) in [
            ("/binding", serde_json::json!("unbound")),
            ("/months", serde_json::json!([])),
            (
                "/months/0/data/financial_wealth_starting",
                serde_json::json!(-1.),
            ),
            ("/months/0/data/wealth_starting", serde_json::Value::Null),
        ] {
            let mut damaged = serde_json::to_value(&reference).unwrap();
            *damaged.pointer_mut(pointer).unwrap() = invalid;
            assert!(serde_json::from_value::<AccountedReference>(damaged).is_err());
        }
        let mut unknown = serde_json::to_value(&reference).unwrap();
        unknown["current_balance"] = serde_json::json!(500.);
        assert!(serde_json::from_value::<AccountedReference>(unknown).is_err());
        let reference = restored;
        assert!(Mode::accounted(&binding, reference.clone(), 1, |_| 0).is_err());
        assert!(Mode::accounted(&binding, reference.clone(), 2, |_| 0).is_err());
        assert!(Mode::accounted(&"b".repeat(64), reference.clone(), 2, |m| m).is_err());
        let mut adopted = Mode::accounted(&binding, reference, 2, |m| m).unwrap();
        let data = adopted
            .at_decision(1, 1, &policy, 500., budget, &scheduled)
            .unwrap();
        assert_eq!(
            data.financial_wealth_starting, 900.,
            "a loss cannot reset the adopted reference"
        );
        assert!(
            adopted
                .at_decision(1, 0, &policy, 500., budget, &scheduled)
                .is_err()
        );
    }
}
