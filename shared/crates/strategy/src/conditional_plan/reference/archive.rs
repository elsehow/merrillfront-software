//! Retain the configured reference rather than re-anchor it at restored wealth.
use super::*;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::conditional_plan) enum Archive {
    Scheduled,
    Capture {
        binding: String,
        horizon: usize,
        months: Vec<Month>,
    },
    Accounted {
        original: AccountedReference,
        offset: usize,
        source_offset: usize,
        usd_scale: f64,
    },
}
impl Mode {
    pub(in crate::conditional_plan) fn archive(&self) -> Archive {
        match self {
            Self::Scheduled => Archive::Scheduled,
            Self::Capture {
                binding,
                horizon,
                months,
            } => Archive::Capture {
                binding: binding.clone(),
                horizon: *horizon,
                months: months.clone(),
            },
            Self::Accounted {
                original,
                offset,
                source_offset,
                usd_scale,
            } => Archive::Accounted {
                original: original.as_ref().clone(),
                offset: *offset,
                source_offset: *source_offset,
                usd_scale: *usd_scale,
            },
        }
    }
}
impl Archive {
    pub(in crate::conditional_plan) fn restore(
        &self,
        configured: &Mode,
        completed: usize,
        source_at: impl Fn(usize) -> usize,
    ) -> Result<Mode, PolicyError> {
        match (self, configured) {
            (Self::Scheduled, Mode::Scheduled) => Ok(Mode::Scheduled),
            (
                Self::Capture {
                    binding,
                    horizon,
                    months,
                },
                Mode::Capture {
                    binding: expected,
                    horizon: expected_horizon,
                    months: initial,
                },
            ) if binding == expected
                && horizon == expected_horizon
                && initial.is_empty()
                && valid_binding(binding)
                && completed <= *horizon
                && months.len() == completed
                && months
                    .iter()
                    .enumerate()
                    .all(|(m, row)| row.source == source_at(m) && valid_observation(&row.data)) =>
            {
                Ok(Mode::Capture {
                    binding: binding.clone(),
                    horizon: *horizon,
                    months: months.clone(),
                })
            }
            (
                Self::Accounted {
                    original,
                    offset,
                    source_offset,
                    usd_scale,
                },
                Mode::Accounted {
                    original: expected,
                    offset: expected_offset,
                    source_offset: expected_source,
                    usd_scale: expected_scale,
                },
            ) if original == expected.as_ref()
                && offset == expected_offset
                && source_offset == expected_source
                && usd_scale == expected_scale =>
            {
                Ok(configured.clone())
            }
            _ => Err(PolicyError(
                "archived reference differs from configured native policy",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn reference() -> AccountedReference {
        AccountedReference {
            binding: "a".repeat(64),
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
        }
    }
    fn roundtrip(mode: &Mode) -> Archive {
        serde_json::from_slice(&serde_json::to_vec(&mode.archive()).unwrap()).unwrap()
    }
    #[test]
    fn archived_reference_preserves_original_observations_and_coordinate_transform() {
        let original = reference();
        let mode = Mode::continued(
            &original.binding.clone(),
            original,
            Refresh {
                original_month: cashflow::YearMonth::new(2026, 1).unwrap(),
                current_month: cashflow::YearMonth::new(2026, 3).unwrap(),
                current_usd_per_original_usd: 1.1,
            },
            2,
            |_| 0,
        )
        .unwrap();
        let saved = roundtrip(&mode);
        let restored = saved.restore(&mode, 1, |_| 0).unwrap();
        assert_eq!(
            serde_json::to_vec(&restored.archive()).unwrap(),
            serde_json::to_vec(&saved).unwrap()
        );
        for path in [
            "/Accounted/offset",
            "/Accounted/source_offset",
            "/Accounted/usd_scale",
            "/Accounted/original/months/0/data/financial_wealth_starting",
        ] {
            let mut changed = serde_json::to_value(&saved).unwrap();
            *changed.pointer_mut(path).unwrap() = serde_json::json!(99);
            let changed: Archive = serde_json::from_value(changed).unwrap();
            assert!(changed.restore(&mode, 1, |_| 0).is_err(), "{path}");
        }
        assert!(Archive::Scheduled.restore(&mode, 1, |_| 0).is_err());
        assert!(saved.restore(&Mode::Scheduled, 1, |_| 0).is_err());
    }
    #[test]
    fn incomplete_capture_retains_its_prefix_and_cannot_claim_unobserved_months() {
        let original = reference();
        let configured = Mode::capture(original.binding.clone(), 4).unwrap();
        let prefix = Mode::Capture {
            binding: original.binding.clone(),
            horizon: 4,
            months: original.months[..2].to_vec(),
        };
        let saved = roundtrip(&prefix);
        let restored = saved.restore(&configured, 2, |m| m / 2).unwrap();
        assert_eq!(
            serde_json::to_vec(&restored.archive()).unwrap(),
            serde_json::to_vec(&saved).unwrap()
        );
        assert!(restored.finish().is_err());
        assert!(saved.restore(&configured, 3, |m| m / 2).is_err());
        assert!(saved.restore(&configured, 2, |_| 1).is_err());
        assert!(
            saved
                .restore(&Mode::capture("b".repeat(64), 4).unwrap(), 2, |m| m / 2)
                .is_err()
        );
    }
}
