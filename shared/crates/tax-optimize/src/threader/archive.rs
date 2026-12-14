//! Restore cross-year state through the canonical nominal settlement engine.
//! No serialized carry balance is trusted after opening: losses and donation
//! vintages are recreated by settling the exact recorded annual inputs.
use super::*;
use domain::currency::Currency;
use serde::{Deserialize, Serialize};

#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Inputs {
    us: AnnualReturn<USD>,
    ca: Vec<(MemberId, AnnualReturn<CAD>)>,
    terminal_members: BTreeSet<MemberId>,
    filing: FilingStatus,
    fx: ExchangeRate<CAD, USD>,
    indices: TableIndices,
    /// The household's facts the year was settled with.
    household: Household,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    native: Option<NativeInput>,
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct NativeInput {
    date: Date,
    observations: Vec<Observation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    evidence: Option<TaxEvidence>,
}
impl Inputs {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn capture(
        us: &NominalAnnualReturn<USD>,
        ca: &BTreeMap<MemberId, NominalAnnualReturn<CAD>>,
        terminal_members: &BTreeSet<MemberId>,
        filing: FilingStatus,
        fx: ExchangeRate<CAD, USD>,
        indices: TableIndices,
        household: &Household,
        native: Option<NativePayment<'_>>,
    ) -> Self {
        Self {
            household: household.clone(),
            us: us.as_nominal().clone(),
            ca: ca
                .iter()
                .map(|(m, r)| (*m, r.as_nominal().clone()))
                .collect(),
            terminal_members: terminal_members.clone(),
            filing,
            fx,
            indices,
            native: native.map(|payment| NativeInput {
                date: payment.date,
                observations: payment.observations.to_vec(),
                evidence: payment.evidence.cloned(),
            }),
        }
    }
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    input: Inputs,
    settlement: YearSettlement,
}

#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    schema_version: u32,
    initial_ca_allowable: Vec<(MemberId, Currency<CAD>)>,
    initial_us_short_term: Currency<USD>,
    initial_us_long_term: Currency<USD>,
    /// The household's facts the threader was last given; not part of its
    /// opening configuration.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) household: Option<Household>,
    records: Vec<Record>,
}
impl NominalYearThreader {
    /// Recording is opt-in. As in the existing constructor, initial donation
    /// carryovers are empty; later vintages come from the annual settlements.
    pub fn new_recording(
        banks: BTreeMap<MemberId, CaLossCarryforward>,
        carry: UsCapitalLossCarryover,
    ) -> Self {
        let saved = Archive {
            schema_version: 2,
            initial_ca_allowable: banks.iter().map(|(m, b)| (*m, b.balance())).collect(),
            initial_us_short_term: carry.short_term(),
            initial_us_long_term: carry.long_term(),
            household: None,
            records: vec![],
        };
        Self {
            archive: Some(std::sync::Arc::new(saved)),
            ..Self::new(banks, carry)
        }
    }
    pub fn archive(&self) -> Result<Archive, &'static str> {
        self.archive
            .as_ref()
            .map(|saved| saved.as_ref().clone())
            .ok_or("nominal settlements were not recorded or are forecast-only")
    }
    pub(crate) fn discard_archive(&mut self) {
        self.archive = None;
    }
}
impl Archive {
    pub(crate) fn opening(&self) -> Self {
        Self {
            records: vec![],
            household: None,
            ..self.clone()
        }
    }
    pub(crate) fn members(&self) -> BTreeSet<MemberId> {
        self.initial_ca_allowable.iter().map(|(m, _)| *m).collect()
    }
    pub(crate) fn years(&self) -> Vec<i32> {
        self.records.iter().map(|r| r.input.us.year.0).collect()
    }
    pub(super) fn record(&mut self, input: Inputs, settlement: YearSettlement) {
        self.records.push(Record { input, settlement });
    }

    /// Full checkpoint admission must additionally bind the engine, exact annual
    /// source inputs and ownership identities. Replay is internal consistency,
    /// not an assertion that the supplied tax returns are correct or complete.
    pub fn restore(&self) -> Result<NominalYearThreader, String> {
        if self.schema_version != 2
            || self.initial_us_short_term.amount() < Decimal::ZERO
            || self.initial_us_long_term.amount() < Decimal::ZERO
        {
            return Err("invalid nominal settlement archive version or opening US losses".into());
        }
        let mut banks = BTreeMap::new();
        for (member, balance) in &self.initial_ca_allowable {
            if balance.amount() < Decimal::ZERO
                || banks
                    .insert(*member, CaLossCarryforward::new(*balance))
                    .is_some()
            {
                return Err("invalid or duplicate opening Canadian loss bank".into());
            }
        }
        let mut restored = NominalYearThreader::new(
            banks,
            UsCapitalLossCarryover::new(self.initial_us_short_term, self.initial_us_long_term),
        );
        if let Some(household) = &self.household {
            restored = restored.with_household(household.clone());
        }
        for record in &self.records {
            let input = &record.input;
            if input.fx.rate() <= Decimal::ZERO {
                return Err("invalid archived settlement FX".into());
            }
            let mut ca = BTreeMap::new();
            for (member, annual) in &input.ca {
                if ca
                    .insert(*member, NominalAnnualReturn::from_nominal(annual.clone()))
                    .is_some()
                {
                    return Err("duplicate archived Canadian annual return".into());
                }
            }
            restored = restored.with_household(input.household.clone());
            let actual = restored
                .settle_with_payment(
                    &NominalAnnualReturn::from_nominal(input.us.clone()),
                    &ca,
                    &input.terminal_members,
                    input.filing,
                    input.fx,
                    input.indices,
                    input.native.as_ref().map(|native| NativePayment {
                        date: native.date,
                        observations: &native.observations,
                        evidence: native.evidence.as_ref(),
                    }),
                )
                .map_err(|e| e.to_string())?;
            if actual.as_nominal() != &record.settlement {
                return Err("archived liability differs from native annual settlement".into());
            }
        }
        restored.archive = Some(std::sync::Arc::new(self.clone()));
        Ok(restored)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tax::{Jurisdiction, TaxYear, lines, numeraire::PriceLevel};

    fn annual<C: domain::currency::CurrencyTag>(
        year: i32,
        jurisdiction: Jurisdiction,
        rows: &[(&str, i64)],
    ) -> NominalAnnualReturn<C> {
        let mut value = AnnualReturn::empty(TaxYear(year), jurisdiction);
        for (line, amount) in rows {
            value
                .line_items
                .insert((*line).into(), Currency::new(Decimal::from(*amount)));
        }
        NominalAnnualReturn::from_nominal(value)
    }
    fn roundtrip(t: &NominalYearThreader) -> NominalYearThreader {
        let bytes = serde_json::to_vec(&t.archive().unwrap()).unwrap();
        let saved: Archive = serde_json::from_slice(&bytes).unwrap();
        let result = saved.restore().unwrap();
        assert_eq!(
            serde_json::to_vec(&result.archive().unwrap()).unwrap(),
            bytes
        );
        assert_eq!(result.loss_state(), t.loss_state());
        assert_eq!(result.nominal.carried, t.nominal.carried);
        assert_eq!(result.last_year, t.last_year);
        result
    }
    #[test]
    fn restoration_preserves_both_loss_banks_donation_vintages_and_terminal_returns() {
        let [a, b] = [MemberId::new(), MemberId::new()];
        let banks = BTreeMap::from([
            (a, CaLossCarryforward::new(Currency::from_f64(2000.))),
            (b, CaLossCarryforward::new(Currency::from_f64(50000.))),
        ]);
        let carry =
            UsCapitalLossCarryover::new(Currency::from_f64(20000.), Currency::from_f64(50000.));
        let household =
            Household::born_on(&[a, b], domain::time::Date::from_ymd(1966, 1, 1).unwrap());
        let mut original =
            NominalYearThreader::new(banks.clone(), carry).with_household(household.clone());
        let mut restored =
            NominalYearThreader::new_recording(banks, carry).with_household(household);
        restored = roundtrip(&restored);
        for year in 2026..=2034 {
            let us = annual(
                year,
                Jurisdiction::Us,
                &[
                    (lines::US_1040_LINE_1A, 100000),
                    (
                        lines::US_1040_SCH_D_SHORT_TERM,
                        if year == 2026 { -12000 } else { 6000 },
                    ),
                    (
                        lines::US_1040_SCH_D_LONG_TERM,
                        if year == 2026 { -21000 } else { 12000 },
                    ),
                    (
                        lines::US_1040_SCH_A_CHARITABLE,
                        if year == 2026 { 600000 } else { 0 },
                    ),
                ],
            );
            let mut ca = BTreeMap::from([
                (
                    a,
                    annual(
                        year,
                        Jurisdiction::Ca,
                        &[
                            (lines::CA_T1_LINE_10100, 80000),
                            (
                                lines::CA_T1_LINE_12700,
                                if year == 2026 { -40000 } else { 1000 },
                            ),
                            (
                                lines::CA_T1_LINE_34900,
                                if year == 2026 { 120000 } else { 0 },
                            ),
                        ],
                    ),
                ),
                (
                    b,
                    annual(
                        year,
                        Jurisdiction::Ca,
                        &[
                            (lines::CA_T1_LINE_10100, 30000),
                            (lines::CA_T1_LINE_12700, 100000),
                        ],
                    ),
                ),
            ]);
            if year > 2030 {
                ca.remove(&a);
            }
            let terminal = if year == 2030 {
                BTreeSet::from([a])
            } else {
                BTreeSet::new()
            };
            let indices = TableIndices {
                bc: None,
                us: PriceLevel::new(Decimal::from(2)).unwrap(),
                ca: PriceLevel::new(Decimal::from(3)).unwrap(),
            };
            let fx = tax::fx::pinned_cad_usd();
            let filing = if year > 2030 {
                FilingStatus::Single
            } else {
                FilingStatus::MarriedJoint
            };
            let expected = original
                .settle(&us, &ca, &terminal, filing, fx, indices)
                .unwrap();
            let actual = restored
                .settle(&us, &ca, &terminal, filing, fx, indices)
                .unwrap();
            assert_eq!(actual.as_nominal(), expected.as_nominal());
            assert_eq!(restored.loss_state(), original.loss_state());
            assert_eq!(restored.nominal.carried, original.nominal.carried);
            restored = roundtrip(&restored);
        }
    }
    #[test]
    fn malformed_opening_balances_duplicate_years_and_altered_liability_reject() {
        use serde_json::json;
        let member = MemberId::new();
        let mut t = NominalYearThreader::new_recording(
            BTreeMap::from([(member, CaLossCarryforward::new(Currency::from_f64(1000.)))]),
            Default::default(),
        )
        .with_household(Household::born_on(
            &[member],
            domain::time::Date::from_ymd(1966, 1, 1).unwrap(),
        ));
        let us = annual(2026, Jurisdiction::Us, &[(lines::US_1040_LINE_1A, 100000)]);
        t.settle(
            &us,
            &BTreeMap::new(),
            &BTreeSet::new(),
            FilingStatus::MarriedJoint,
            tax::fx::pinned_cad_usd(),
            TableIndices::BASE,
        )
        .unwrap();
        let value = serde_json::to_value(t.archive().unwrap()).unwrap();
        for (path, replacement) in [
            ("/schema_version", json!(1)),
            ("/initial_ca_allowable/0/1", json!("-1")),
            ("/initial_us_short_term", json!("-1")),
            ("/records/0/settlement/us_tax", json!("1")),
            ("/records/0/input/indices/us", json!("0")),
        ] {
            let mut changed = value.clone();
            *changed.pointer_mut(path).unwrap() = replacement;
            let archive = serde_json::from_value::<Archive>(changed);
            assert!(
                archive.is_err() || archive.unwrap().restore().is_err(),
                "{path}"
            );
        }
        for key in ["initial_ca_allowable", "records"] {
            let mut changed = value.clone();
            let rows = changed[key].as_array_mut().unwrap();
            rows.push(rows[0].clone());
            assert!(
                serde_json::from_value::<Archive>(changed)
                    .unwrap()
                    .restore()
                    .is_err()
            );
        }
        // Rejected repeated settlement is atomic, including the recorded prefix.
        let before = serde_json::to_vec(&t.archive().unwrap()).unwrap();
        assert!(
            t.settle(
                &us,
                &BTreeMap::new(),
                &BTreeSet::new(),
                FilingStatus::MarriedJoint,
                tax::fx::pinned_cad_usd(),
                TableIndices::BASE
            )
            .is_err()
        );
        assert_eq!(serde_json::to_vec(&t.archive().unwrap()).unwrap(), before);
        roundtrip(&t);
        t.discard_archive();
        assert!(t.archive().is_err());
    }
}
