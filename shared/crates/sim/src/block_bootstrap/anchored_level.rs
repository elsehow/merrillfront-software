//! Opening levels accumulate the same sampled historical monthly changes as
//! other market returns. No random draw can replace an observed opening price.
use super::*;
use rust_decimal::Decimal;

pub(super) struct AnchoredLevel {
    pub column: usize,
    pub initial: Decimal,
    gross: Vec<Decimal>,
}

/// Historical months with an observed predecessor. Shared by sampling and
/// policy forecast preparation so both operate on the same support.
pub(crate) fn level_change_rows(
    levels: &[ReturnRate],
) -> Result<std::ops::Range<usize>, &'static str> {
    if levels.len() < 2 || levels.iter().any(|r| r.value() <= Decimal::ZERO) {
        return Err("opening level requires two positive historical levels");
    }
    Ok(1..levels.len())
}

impl BlockBootstrapSampler {
    /// Start a level at its observed opening value. The historical level at
    /// each month-end supplies that month's gross change from its predecessor.
    /// Drop the first historical row from EVERY sampled leg, since it has no
    /// predecessor; no last-to-first return or zero return is fabricated.
    ///
    /// Turn zero emits the known opening level. The next opening incorporates
    /// the preceding simulated month's sampled change, paired with that month's
    /// equity, bond and inflation returns. Block seams never splice levels.
    /// This is a multiplicative change bootstrap, with no mean-reversion claim.
    pub fn with_anchored_level(
        mut self,
        symbol: &Symbol,
        initial: Decimal,
    ) -> Result<Self, &'static str> {
        if initial <= Decimal::ZERO || self.anchored_level.is_some() || self.series_len < 2 {
            return Err(
                "anchored level requires a positive opening, two historical levels and one binding",
            );
        }
        let column = self
            .columns
            .iter()
            .position(|c| c.symbol() == symbol)
            .ok_or("anchored level source is missing")?;
        if self
            .columns
            .iter()
            .any(|c| matches!(c, ResolvedColumn::Derived {source_idx, ..} if *source_idx == column))
        {
            return Err("anchored level cannot change a derived column's source semantics");
        }
        let ResolvedColumn::Sampled { series, .. } = &self.columns[column] else {
            return Err("anchored level requires historical sampled levels");
        };
        let retained = level_change_rows(series)?;
        let gross = series
            .windows(2)
            .map(|pair| {
                pair[1]
                    .value()
                    .checked_div(pair[0].value())
                    .filter(|x| *x > Decimal::ZERO)
                    .ok_or("unrepresentable historical level change")
            })
            .collect::<Result<Vec<_>, _>>()?;
        for col in &mut self.columns {
            if let ResolvedColumn::Sampled { series, .. } = col {
                series.drain(..retained.start);
            }
        }
        self.series_len -= 1;
        self.anchored_level = Some(AnchoredLevel {
            column,
            initial,
            gross,
        });
        Ok(self)
    }

    /// The columns emitted when a month opens, in column order: the anchored
    /// level and the levels known at a month's opening.
    pub(super) fn opening_columns(&self) -> Vec<usize> {
        let mut columns = self.opening_levels.clone();
        if let Some(anchor) = &self.anchored_level
            && !columns.contains(&anchor.column)
        {
            columns.push(anchor.column);
            columns.sort_unstable();
        }
        columns
    }

    /// Whether `column` is emitted when a month opens.
    pub(super) fn opens(&self, column: usize) -> bool {
        self.opening_levels.contains(&column)
            || self
                .anchored_level
                .as_ref()
                .is_some_and(|a| a.column == column)
    }

    /// An unanchored level when month `turn` opens: the level of the row the
    /// month before drew, or before the first month the latest historical
    /// level, the one the history ends at. Never the month's own row.
    pub(super) fn unanchored_opening(&self, column: usize, rows: &[u32], turn: u32) -> ReturnRate {
        let ResolvedColumn::Sampled { series, .. } = &self.columns[column] else {
            unreachable!("an opening level is sampled");
        };
        match turn.checked_sub(1) {
            Some(before) => series[rows[before as usize] as usize],
            None => *series.last().expect("non-empty series"),
        }
    }

    pub(super) fn sample_anchored_level(&self, state: &mut BlockBootstrapPathState, turn: u32) {
        let Some(anchor) = &self.anchored_level else {
            return;
        };
        assert_eq!(
            state.next_anchored_turn,
            Some(turn),
            "anchored market turns must be consecutive"
        );
        let level = if turn == 0 {
            assert!(state.prior.is_none(), "opening market already sampled");
            anchor.initial
        } else {
            let prior = state
                .prior
                .as_ref()
                .expect("missing preceding opening level")[anchor.column]
                .value();
            let row = state.indices[turn as usize - 1] as usize;
            prior
                .checked_mul(anchor.gross[row])
                .filter(|x| *x > Decimal::ZERO)
                .expect("unrepresentable simulated opening level")
        };
        state.scratch[anchor.column] = ReturnRate::new(level);
        state.next_anchored_turn = Some(turn.checked_add(1).expect("market turn overflow"));
    }

    pub(super) fn validate_anchored_checkpoint(
        &self,
        state: &BlockBootstrapPathState,
        last: Option<Timestamp>,
    ) -> Result<(), &'static str> {
        let Some(anchor) = &self.anchored_level else {
            return if state.next_anchored_turn.is_none() {
                Ok(())
            } else {
                Err("unexpected anchored market checkpoint")
            };
        };
        let Some(last) = last else {
            return if state.next_anchored_turn == Some(0) {
                Ok(())
            } else {
                Err("anchored market opening checkpoint differs")
            };
        };
        if last < self.anchor {
            return Err("anchored market checkpoint precedes opening");
        }
        let turn = last.months_since(self.anchor);
        if state.next_anchored_turn != turn.checked_add(1) || state.indices.len() <= turn as usize {
            return Err("anchored market checkpoint has a different boundary");
        }
        let level =
            state.indices[..turn as usize]
                .iter()
                .try_fold(anchor.initial, |level, row| {
                    anchor
                        .gross
                        .get(*row as usize)
                        .and_then(|gross| level.checked_mul(*gross))
                        .filter(|x| *x > Decimal::ZERO)
                        .ok_or("invalid anchored market checkpoint history")
                })?;
        if state
            .prior
            .as_ref()
            .and_then(|p| p.get(anchor.column))
            .map(|r| r.value())
            != Some(level)
        {
            return Err("anchored market checkpoint differs from historical changes");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::time::{Date, TimeRange};

    fn at(month: u32) -> Timestamp {
        Timestamp::from_date(Date::from_ymd(2026, month, 1).unwrap())
    }

    fn fixture_sampler(block: u32) -> BlockBootstrapSampler {
        let rate = |n: i64| ReturnRate::new(Decimal::from(n));
        BlockBootstrapSampler::from_columns(
            vec![
                Column::Sampled {
                    symbol: Symbol::new("equity"),
                    series: vec![rate(99), rate(1), rate(2), rate(3)],
                },
                Column::Sampled {
                    symbol: Symbol::new("fx"),
                    series: vec![rate(10), rate(20), rate(10), rate(40)],
                },
            ],
            block,
            0,
            at(1),
            SamplerId("anchored-test".into()),
        )
    }

    fn view(f: impl FnOnce(&SimView)) {
        let log = events::EventLog::in_memory();
        let portfolio = crate::PortfolioState::default();
        let market = market::MarketState::empty();
        let cashflow = cashflow::CashflowState::empty();
        let preference = preference::PreferenceSnapshot::default();
        let household = crate::household_state::HouseholdSnapshot::empty();
        let tax = crate::tax_state::TaxState::default();
        let horizon = TimeRange::new(at(1), 12);
        f(&SimView::new(
            &log,
            &portfolio,
            &market,
            &cashflow,
            &preference,
            &household,
            &tax,
            &horizon,
        ));
    }

    #[test]
    fn observed_opening_and_paired_monthly_changes_survive_every_block_seam() {
        for block in [1, 3, 12] {
            let initial = Decimal::new(1425, 3);
            let sampler = fixture_sampler(block)
                .with_anchored_level(&Symbol::new("fx"), initial)
                .unwrap();
            view(|view| {
                for seed in 1..9 {
                    let mut state = sampler.init_path(view, seed);
                    let mut expected = initial;
                    let mut counter = 0;
                    for month in 1..=12 {
                        // The level opens the month, before its row is drawn.
                        let opened =
                            sampler.opening(view, &mut state, at(month), seed, &mut counter);
                        let events =
                            sampler.sample(view, &mut state, at(month), seed, &mut counter);
                        let market::MarketEvent::ReturnsObserved { return_: fx, .. } =
                            market::codec::decode(&opened[0]).unwrap();
                        assert_eq!(fx.value(), expected);
                        // Each equity row identifies its original historical
                        // month. Its FX CHANGE affects the following opening,
                        // even across a fresh block or circular calendar seam.
                        let market::MarketEvent::ReturnsObserved {
                            return_: equity, ..
                        } = market::codec::decode(&events[0]).unwrap();
                        let gross = match equity.value().to_string().as_str() {
                            "1" => Decimal::from(2),
                            "2" => Decimal::new(5, 1),
                            "3" => Decimal::from(4),
                            _ => panic!("unpaired row or missing-predecessor row sampled"),
                        };
                        expected *= gross;
                        sampler
                            .validate_checkpoint(&state, seed, Some(at(month)))
                            .unwrap();
                    }
                }
            });
        }
    }

    #[test]
    fn checkpoint_replays_exactly_and_rejects_changed_opening_or_accumulation() {
        let initial = Decimal::new(1425, 3);
        let sampler = fixture_sampler(2)
            .with_anchored_level(&Symbol::new("fx"), initial)
            .unwrap();
        view(|view| {
            let mut state = sampler.init_path(view, 7);
            let mut counter = 0;
            for month in 1..=4 {
                sampler.opening(view, &mut state, at(month), 7, &mut counter);
                sampler.sample(view, &mut state, at(month), 7, &mut counter);
            }
            let bytes = serde_json::to_vec(&state).unwrap();
            let mut restored: BlockBootstrapPathState = serde_json::from_slice(&bytes).unwrap();
            sampler
                .validate_checkpoint(&restored, 7, Some(at(4)))
                .unwrap();
            let mut restored_counter = counter;
            for month in 5..=12 {
                let mut a = sampler.opening(view, &mut state, at(month), 7, &mut counter);
                a.extend(sampler.sample(view, &mut state, at(month), 7, &mut counter));
                let mut b =
                    sampler.opening(view, &mut restored, at(month), 7, &mut restored_counter);
                b.extend(sampler.sample(view, &mut restored, at(month), 7, &mut restored_counter));
                assert_eq!(
                    serde_json::to_value(a).unwrap(),
                    serde_json::to_value(b).unwrap()
                );
            }
            restored.prior.as_mut().unwrap()[1] = ReturnRate::zero();
            restored.scratch[1] = ReturnRate::zero();
            assert!(
                sampler
                    .validate_checkpoint(&restored, 7, Some(at(12)))
                    .is_err()
            );
            let changed = fixture_sampler(2)
                .with_anchored_level(&Symbol::new("fx"), Decimal::ONE)
                .unwrap();
            assert!(
                changed
                    .validate_checkpoint(&state, 7, Some(at(12)))
                    .is_err()
            );
        });
    }

    #[test]
    fn invalid_or_repeated_level_binding_is_rejected() {
        assert!(
            fixture_sampler(1)
                .with_anchored_level(&Symbol::new("fx"), Decimal::ZERO)
                .is_err()
        );
        assert!(
            fixture_sampler(1)
                .with_anchored_level(&Symbol::new("missing"), Decimal::ONE)
                .is_err()
        );
        assert!(
            fixture_sampler(1)
                .with_anchored_level(&Symbol::new("fx"), Decimal::ONE)
                .unwrap()
                .with_anchored_level(&Symbol::new("fx"), Decimal::ONE)
                .is_err()
        );
        let mut bad = fixture_sampler(1);
        let ResolvedColumn::Sampled { series, .. } = &mut bad.columns[1] else {
            unreachable!()
        };
        series[0] = ReturnRate::zero();
        assert!(
            bad.with_anchored_level(&Symbol::new("fx"), Decimal::ONE)
                .is_err()
        );
    }
}
