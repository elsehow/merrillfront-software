//! Observe through a CLONE of the actual settlement state. Never advance the
//! authoritative cache at a forecast FX rate or consume its loss carryovers.
use super::*;
use domain::time::Date;
use sim::tax_state::TaxForecast;

impl TaxSettlementRewriter {
    pub(super) fn forecast(&mut self, view: &SimView<'_>, now: Timestamp) -> TaxForecast {
        let actual_log = view.log();
        let mut ledger = self.ledger.clone();
        let fx = self.fx_rate(view);
        ledger.extend_forecast(view, now, fx);
        ledger.advance(view.log(), fx);
        if let Some(sources) = &self.forecast_sources {
            let (index, source) = sources.active(now);
            match &mut self.forecast_projection {
                Some((active, projected)) if *active == index => projected.advance(view.log()),
                _ => self.forecast_projection = Some((index, source.project(view.log()))),
            }
        }
        let projected = self.forecast_projection.as_ref();
        if let Some((_, source)) = &projected {
            ledger.replace_forecast_streams(view.log(), &source.log, now.date());
        }
        let shadow = projected
            .as_ref()
            .map(|(_, source)| view.with_cashflow_log(&source.log, &source.cashflow));
        let view = shadow.as_ref().unwrap_or(view);

        // The same observed log applies to every forecast year. Decode deaths
        // once, rather than rescan the growing lifetime log for every year.
        let deaths = crate::all_deaths(view.log());
        let filing_history = crate::terminal::FilingHistory::from_log(actual_log);
        let n_alive = view.household().n_alive_members();
        let horizon = view.horizon();
        let start = horizon.start_at.date();
        let last_month = start.month() - 1 + horizon.len_months.saturating_sub(1);
        let last_year = start.year() + (last_month / 12) as i32;
        let end = Date::from_ymd(last_year, last_month % 12 + 1, 1).unwrap();
        // At January the previous year's debit has NOT happened at decision
        // time. Keep it reserved and thread its losses before projecting now.
        let first_year = settled_year(now).unwrap_or(now.year());
        let final_year = if n_alive == 0 { now.year() } else { last_year };
        // Only the newly due difference is still unpaid for revised years.
        // Use today's known price for this immediate correction; no future
        // return/CPI is consulted to value an already established liability.
        let price = tax::numeraire::PriceLevel::new(
            view.portfolio()
                .state()
                .accounting_valuation()
                .usd_price_level(),
        )
        .unwrap();
        let mut years: Vec<_> = ledger
            .take_revisions()
            .into_iter()
            .map(|(year, revision)| {
                let before = self.payment_projection(year, &revision.before, price);
                let after = self.payment_projection(year, &revision.after, price);
                sim::tax_state::TaxYearProjection {
                    year,
                    assessed: after.assessed - before.assessed,
                    prepaid: after.prepaid - before.prepaid,
                    withheld: after.withheld - before.withheld,
                }
            })
            .collect();
        for year in first_year..=final_year {
            if self.settled_years.contains(&year) {
                continue;
            }
            // Known streams only; future mortality, returns and trades have
            // not been appended. Today's observed stops/changes ARE included.
            // A terminal path must match settlement's terminal cutoff.
            let cutoff = if n_alive == 0 { now.date() } else { end };

            let filing = filing_history.for_year(year, false);
            let assessment = ledger
                .assess(
                    actual_log,
                    ledger::TaxYearContext {
                        year,
                        cutoff,
                        terminal_members: crate::terminal::members_in_year(&deaths, year),
                        filing,
                        fx,
                    },
                )
                .expect("native tax forecast failed; cannot treat an unknown liability as zero");
            years.push(self.payment_projection(
                year,
                &assessment,
                ledger.payment_price(year, cutoff, n_alive == 0),
            ));
        }
        let cashflows = projected.as_ref().map(|(index, _)| {
            let n = horizon.len_months as usize;
            let (mut income, mut essential, mut flexible) = (vec![0.; n], vec![0.; n], vec![0.; n]);
            view.cashflow().income_essential_flex_by_mfn(
                cashflow::MfnWindow {
                    start_mfn: 0,
                    len: n,
                    origin: cashflow::YearMonth::from_date(start),
                },
                &mut income,
                &mut essential,
                &mut flexible,
            );
            sim::tax_state::SourceCashflows {
                source_index: *index,
                income,
                essential,
                flexible,
                housing_expenses: sim::housing_accounting::scheduled_expenses(
                    view.log(),
                    &view.cashflow(),
                    cashflow::MfnWindow {
                        start_mfn: 0,
                        len: n,
                        origin: cashflow::YearMonth::from_date(start),
                    },
                ),
            }
        });
        TaxForecast {
            as_of: now,
            cashflows,
            years,
        }
    }
}
