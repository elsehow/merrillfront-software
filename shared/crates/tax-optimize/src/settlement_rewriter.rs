//! `TaxSettlementRewriter` — the tax-settlement feedback loop as a sim
//! [`ActionRewriter`] (ADR 0042).
//!
//! Closes the loop opened by `merrillfront-fke`: fke folds the
//! year-to-date `AnnualReturn` so a sequencer can *read* the household's
//! tax position; this rewriter *settles* it. At a tax-year boundary (a
//! December turn — see [`is_year_boundary`]), it:
//!
//! 1. Builds the path-so-far into one joint (MFJ) US year-end `AnnualReturn`
//!    plus one CA return PER MEMBER via [`crate::per_member_returns`] (the
//!    log fold PLUS the recurring/planned income materialization, so the
//!    wealth debit taxes wage/SE income exactly as score.rs's report does —
//!    merrillfront-9zk.65) up to the runner-supplied turn cursor `now`. This
//!    is the SAME per-member assembly the report path uses (9zk.71): the
//!    debit no longer folds CA into a single household-aggregate return under
//!    a sentinel member.
//! 2. Rolls those into tax-owed dollars via [`crate::YearThreader`], which
//!    threads the per-member CA loss banks + US §1212 carryover and calls
//!    [`crate::settle::settle_year`] / [`crate::settle::settle_year_terminal`]
//!    (US ordinary + LTCG + NIIT; CA federal + BC; treaty FTC).
//! 3. **Debits wealth** by injecting an [`Action::ExogenousDebit`] against
//!    the household's cash account (first [`AccountType::Cash`]; if
//!    insufficient, a depleting hierarchy mirroring the withdrawal
//!    sequencer). The `per_account_attribution` targets the chosen
//!    account(s). Native USD custody has no security lots; its currency ledger
//!    records actual foreign-exchange dispositions. Terminal payments suppress
//!    re-realization of property already included in the final assessment. The runner's
//!    `apply_exogenous_debits` stage applies the debit and emits one
//!    `CashflowEvent::TaxPaid` per [`TaxObligation`] in the `kind`.
//!
//! Sim stays tax-blind (ADR 0034): the tax computation + debit live here in
//! `tax-optimize`; `sim` gains no `tax`/`tax-optimize` dependency.

use crate::threader::YearThreader;
use cashflow::event::{TaxJurisdiction, TaxYear as CfTaxYear};
use domain::AccountType;
use domain::currency::{Currency, USD};
use domain::id::{AccountId, MemberId};
use domain::time::Timestamp;
use rust_decimal::Decimal;
use sim::action::{ExogenousDebitKind, TaxObligation};
use sim::{Action, ActionRewriter, SimView};
use std::collections::{BTreeMap, BTreeSet};
use tax::ca::CaLossCarryforward;
use tax::us::loss_carryover::UsCapitalLossCarryover;

/// The tax year a regular (non-terminal) settlement fired on `turn` settles,
/// or `None` if `turn` is not a settlement boundary.
///
/// A **January turn settles the PREVIOUS year** (72xo). Settling on the
/// December turn — the old `is_year_boundary` semantics — opened a
/// permanent escape: the settlement ran at runner step 2b from the
/// log-so-far, and the SAME December turn then appended step-4a
/// `realize_net_flow` sales and step-4b tax-liquidation realizations, all
/// dated December of year Y. The next settlement extracted year Y+1, so a
/// December-dated realization was never settled by the debit on ANY year —
/// only the report saw it. Settling year Y on the following January turn
/// closes the window completely: every year-Y event (including
/// December-turn realizations AND the liquidation gains a January
/// settlement itself realizes, which are year-Y+1 events settled the next
/// January) is in the log before its settlement fires. The terminal
/// (last-death) settlement is unaffected — the runner suppresses step-3b
/// (pre-fold trade — annuity premium / hedge replenishment, zk8k),
/// step-4a, and step-4b lot realizations on the last-death turn (9zk.70),
/// so there is no post-settlement realization to escape there.
///
/// A horizon that ends WITHOUT a last death leaves its final partial year
/// unsettled (exactly as a mid-year horizon end always did); production
/// paths end at the last death (ADR 0048), where the terminal settlement
/// covers the death year. Fixtures asserting full-year debits must extend
/// their turns through the following January.
///
/// Year-end settle, not quarterly estimates (merrillfront-klt decision):
/// real US tax is paid in four estimated installments plus a filing
/// true-up; the sim simplifies to a single settlement per tax year.
pub fn settled_year(turn: Timestamp) -> Option<i32> {
    (turn.month() == 1).then(|| turn.year() - 1)
}

/// Dated tax settlement begins with the opening year of the modeled horizon.
pub(crate) fn settled_year_in_scope(
    turn: Timestamp,
    native_opening_year: Option<i32>,
) -> Option<i32> {
    settled_year(turn).filter(|year| native_opening_year.is_none_or(|first| *year >= first))
}

/// Tax-settlement rewriter. Construct with the per-`AccountId` →
/// [`AccountType`] lookup (same shape `SequencerRewriter` carries) so it can
/// pick the cash account(s) to debit.
pub struct TaxSettlementRewriter {
    account_types: BTreeMap<AccountId, AccountType>,
    /// Exactly one active unit-aware annual assembler and carryforward ledger.
    ledger: ledger::Ledger,
    /// Diagnostic (`--fx_risk spending_only`): when `true`, the tax seam
    /// ignores the path-realized `SYNTH_CADUSD` level and settles at the pinned
    /// constant rate, EVEN IF the FX leg is live. Lets a run keep FX risk in the
    /// spending numéraire while removing it from the tax seam, so the two seams'
    /// contributions to the scores can be split additively. `false` ⇒
    /// production (the tax seam reads the path rate, ADR 0054).
    fx_pinned: bool,
    /// Per-year earned-income withholding-rate table (ADR 0079; tk `nqm89s`).
    /// Earned-income tax is withheld at source — the cashflow view already
    /// credited income NET of `earned × rate`, so this settlement must debit
    /// only `full_tax − withheld` from the portfolio (else the withheld portion
    /// is paid twice). Empty (the default) ⇒ no withholding: the debit is the
    /// full tax, byte-identical to pre-0079. The SAME table the runner threads
    /// into its views — built once by the tax-aware caller and shared. The log
    /// keeps GROSS income, so the independent report path still reports the full
    /// tax; only this portfolio debit is reduced.
    withholding_rates: BTreeMap<i32, f64>,
    native_tax_evidence: Option<BTreeMap<i32, tax::engine::native::TaxEvidence>>,
    modeled_native_tax: bool,
    table_amendments: Vec<TableAmendment>,
    settled_years: std::collections::BTreeSet<i32>,
    /// Years whose January boundary has passed and which the default
    /// settlement has not read yet: a loss of the year, realized back in its
    /// sale's year, may still be matched until its period ends, so the year
    /// is read once each of its losses is decided
    /// (`PortfolioState::losses_decided`). The nominal settlement reassesses
    /// a year instead, and never defers one.
    deferred_years: std::collections::BTreeSet<i32>,
    project_taxes: bool,
    forecast_sources: Option<std::sync::Arc<sim::forecast_source::ForecastSources>>,
    forecast_projection: Option<(usize, sim::forecast_source::SourceProjection)>,
    preview_consumption: bool,
}

impl TaxSettlementRewriter {
    pub fn new(
        account_types: BTreeMap<AccountId, AccountType>,
        initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
        initial_us_loss_carryover: UsCapitalLossCarryover,
    ) -> Self {
        Self::from_ledger(
            account_types,
            ledger::Ledger::new(initial_ca_loss_banks, initial_us_loss_carryover, None),
        )
    }

    /// Opt-in nominal accounting. The table index is an explicit model policy;
    /// source observations must carry valuations, and missing data fails closed.
    /// Production callers remain gated until report/home-basis parity is proven.
    pub fn new_nominal(
        account_types: BTreeMap<AccountId, AccountType>,
        initial_ca_loss_banks: BTreeMap<MemberId, CaLossCarryforward>,
        initial_us_loss_carryover: UsCapitalLossCarryover,
        table_index: AnnualOpeningTableIndex,
    ) -> Self {
        Self::from_ledger(
            account_types,
            ledger::Ledger::new(
                initial_ca_loss_banks,
                initial_us_loss_carryover,
                Some(table_index),
            ),
        )
    }

    fn from_ledger(
        account_types: BTreeMap<AccountId, AccountType>,
        ledger: ledger::Ledger,
    ) -> Self {
        Self {
            account_types,
            ledger,
            fx_pinned: false,
            withholding_rates: BTreeMap::new(),
            native_tax_evidence: None,
            modeled_native_tax: false,
            table_amendments: vec![],
            settled_years: std::collections::BTreeSet::new(),
            deferred_years: std::collections::BTreeSet::new(),
            project_taxes: false,
            forecast_sources: None,
            forecast_projection: None,
            preview_consumption: false,
        }
    }

    /// Opt-in live forecast for strategies that explicitly budget unpaid tax.
    /// Existing strategies retain their current semantics and runtime cost.
    pub fn with_forecast_sources(
        mut self,
        sources: Option<std::sync::Arc<sim::forecast_source::ForecastSources>>,
    ) -> Self {
        self.forecast_sources = sources;
        self.forecast_projection = None;
        self
    }

    pub fn with_tax_forecast(mut self, enabled: bool) -> Self {
        self.project_taxes = enabled;
        self
    }

    /// Use paired USD/CAD returns with explicitly supplied tax payment dates
    /// and credit quotes for every settled year.
    pub fn with_native_tax_evidence(
        mut self,
        evidence: BTreeMap<i32, tax::engine::native::TaxEvidence>,
    ) -> Result<Self, &'static str> {
        if self.modeled_native_tax {
            return Err("scored payment FX and explicit tax evidence are separate policies");
        }
        let ledger::Ledger::Nominal { cache, .. } = &mut self.ledger else {
            return Err("native evidence requires a fresh nominal tax rewriter");
        };
        cache.record_native_observations()?;
        self.native_tax_evidence = Some(evidence);
        Ok(self)
    }

    /// Assess scored nominal years in each return's currency using the
    /// modeled payment spot. The score's withholding remains its modeled
    /// cash set-aside and does not assert foreign tax paid on an earlier date.
    pub fn with_modeled_native_tax(mut self) -> Result<Self, &'static str> {
        if self.native_tax_evidence.is_some() {
            return Err("scored payment FX and explicit tax evidence are separate policies");
        }
        let ledger::Ledger::Nominal { cache, .. } = &mut self.ledger else {
            return Err("modeled native tax requires a fresh nominal tax rewriter");
        };
        cache.record_native_observations()?;
        self.modeled_native_tax = true;
        Ok(self)
    }

    /// Reassess under declared prior-year table corrections from the turn
    /// after their announcement. Live cash changes use the existing nominal
    /// reassessment payment path.
    pub fn with_table_amendments(
        mut self,
        amendments: Vec<TableAmendment>,
    ) -> Result<Self, &'static str> {
        if (!amendments.is_empty() || !self.table_amendments.is_empty())
            && (!self.ledger.nominal() || !self.settled_years.is_empty())
        {
            return Err("dated table amendments require an unassessed nominal settlement ledger");
        }
        self.table_amendments = table_amendment::checked_amendments(amendments)?;
        Ok(self)
    }

    fn amended_indices(&self, now: Timestamp) -> BTreeMap<i32, tax::numeraire::TableIndices> {
        table_amendment::known_indices(
            &self.table_amendments,
            cashflow::YearMonth::from_date(now.date()),
        )
    }

    /// Match strategies whose actual cashflow accounting uses
    /// sim::portfolio_state::consumption::fold. This is independent of whether
    /// the strategy requests a tax forecast: observing taxes must not by itself
    /// change the settlement's funding contract.
    pub fn with_consumption_funding(mut self, enabled: bool) -> Self {
        self.preview_consumption = enabled;
        self
    }

    fn fx_rate(
        &self,
        view: &SimView<'_>,
    ) -> domain::currency::ExchangeRate<domain::currency::CAD, USD> {
        if self.fx_pinned {
            tax::fx::pinned_cad_usd()
        } else {
            crate::fx_rate_from_level(view.market().latest_return(&domain::symbol::Symbol::new(
                crate::fx_settlement::SYNTH_CADUSD,
            )))
        }
    }

    fn payment_projection(
        &self,
        year: i32,
        assessed: &ledger::Assessment,
        payment_price: tax::numeraire::PriceLevel,
    ) -> sim::tax_state::TaxYearProjection {
        assessed.projection(
            year,
            self.withholding_rates.get(&year).copied(),
            payment_price,
        )
    }

    /// Force the tax seam to settle at the pinned CAD/USD rate regardless of the
    /// FX leg (the `--fx_risk spending_only` diagnostic seam). Default `false`.
    pub fn with_fx_pinned(mut self, fx_pinned: bool) -> Self {
        self.fx_pinned = fx_pinned;
        self
    }

    /// Attach the per-year earned-income withholding-rate table (ADR 0079).
    /// The settlement then debits only `full_tax − withheld` from the portfolio
    /// (the cashflow view already netted the income). Default (unset) is empty
    /// ⇒ the full tax debits, byte-identical to pre-0079. Pass the SAME table
    /// the runner's views use.
    pub fn with_withholding_rates(mut self, rates: BTreeMap<i32, f64>) -> Self {
        self.withholding_rates = rates;
        self
    }

    /// Tier for the cash-debit depleting hierarchy — the SAME
    /// [`crate::sequencing::drain_tier`] the withdrawal sequencer uses (one
    /// match, so the two hierarchies can never diverge): Cash → 0,
    /// taxable → 1, TFSA → 2, deferred → 3 (incl. InsuranceCashValue),
    /// Roth → 4; 529/unknown skip.
    fn debit_tier(&self, id: &AccountId) -> u8 {
        crate::sequencing::drain_tier(self.account_types.get(id))
    }

    /// Build the per-account attribution for a `tax_owed` debit, draining
    /// the hierarchy cash-first. Returns the attribution map (sum ==
    /// `tax_owed`, capped at available balances), or `None` if no eligible
    /// account holds positive balance (nothing to debit against).
    /// `balances` is a WORKING per-account balance map — the caller threads
    /// it across multiple settlement passes on one turn (72xo: a January
    /// last-death turn settles the previous year AND the death year), and
    /// each pass's takes are SUBTRACTED so the next pass attributes against
    /// what is actually left. Attributing every pass against the same
    /// pre-debit snapshot would double-claim the top tiers: the runner's
    /// `apply_exogenous_debit` floors each account at zero, so the overlap
    /// would silently go unpaid (TaxPaid recorded in full, wealth not
    /// debited — bequest overstated) even with ample lower-tier funds.
    fn cash_first_attribution(
        &self,
        tax_owed: Decimal,
        balances: &mut BTreeMap<AccountId, Decimal>,
        cash_buffer: Option<AccountId>,
    ) -> Option<BTreeMap<AccountId, Currency<USD>>> {
        if tax_owed <= Decimal::ZERO {
            return None;
        }
        // (tier, id, balance), tier-5 skipped, sorted (tier, id) for
        // deterministic in-tier drainage.
        let mut ranked: Vec<(u8, AccountId)> = balances
            .iter()
            .map(|(id, bal)| {
                let tier = if Some(*id) == cash_buffer && !self.account_types.contains_key(id) {
                    crate::sequencing::drain_tier(Some(&AccountType::Cash))
                } else {
                    self.debit_tier(id)
                };
                (tier, *id, *bal)
            })
            .filter(|(tier, _, bal)| *tier < 5 && *bal > Decimal::ZERO)
            .map(|(tier, id, _)| (tier, id))
            .collect();
        ranked.sort();

        let mut attribution: BTreeMap<AccountId, Currency<USD>> = BTreeMap::new();
        let mut remaining = tax_owed;
        for (_, id) in &ranked {
            if remaining <= Decimal::ZERO {
                break;
            }
            let balance = balances.get_mut(id).expect("ranked from balances");
            let take = (*balance).min(remaining);
            if take > Decimal::ZERO {
                attribution.insert(*id, Currency::<USD>::new(take));
                remaining -= take;
                *balance -= take;
            }
        }
        if attribution.is_empty() {
            None
        } else {
            // Note: if `remaining > 0` the household can't fully cover the
            // bill from any account; we debit what's available (a real
            // household in arrears). No penalty is modeled (out of scope).
            Some(attribution)
        }
    }
}

impl ActionRewriter for TaxSettlementRewriter {
    fn needs_cashflow_prices(&self) -> bool {
        self.ledger.nominal()
    }

    fn project_tax(
        &mut self,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Result<Option<sim::tax_state::TaxForecast>, sim::Refused> {
        if self.native_tax_evidence.is_some() && self.project_taxes {
            return Err(sim::Refused(
                "dated native settlement requires observed tax-payment quotes".into(),
            ));
        }
        self.ledger.capture(view, now, self.fx_rate(view));
        if !self.project_taxes {
            return Ok(None);
        }
        self.forecast(view, now)
            .map(Some)
            .map_err(|e| sim::Refused(format!("the tax forecast was refused: {e}")))
    }

    /// The household decides nothing here: what tax is due is settled after
    /// the month's draws (`settle`).
    fn rewrite(
        &mut self,
        actions: Vec<Action>,
        _view: &SimView<'_>,
        _now: Timestamp,
    ) -> Vec<Action> {
        actions
    }

    fn settle(
        &mut self,
        mut actions: Vec<Action>,
        view: &SimView<'_>,
        now: Timestamp,
    ) -> Result<Vec<Action>, sim::Refused> {
        if self.native_tax_evidence.is_some() && self.withholding_rates.values().any(|r| *r != 0.) {
            return Err(sim::Refused(
                "dated native settlement requires a single tax payment".into(),
            ));
        }
        // Settle at a December year boundary OR at the LAST death turn (a36
        // Task 6a). Terminal (deemed-disposition) settlement fires ONLY at
        // the last death (ADR 0045 §6) — when the household has ended
        // (`n_alive_members() == 0` POST-fold: the runner folds the death
        // into household_state before calling the rewriter). The death-turn
        // trigger is essential there: after the last death the household is
        // gone, so December never fires for the death year and the terminal
        // tax (incl. the deemed-disposition LTCG, Task 5) would be missed.
        //
        // Intermediate (non-last) deaths are tax-free spousal ROLLOVERS — the
        // runner emits no deemed-disposition gain (ITA §70(6)) — so they take
        // no standalone death-turn settlement here; the decedent's death year
        // settles at the following-January boundary like any other year. That
        // boundary settlement DOES apply terminal rule B to the decedent's own
        // CA return (merrillfront-4zc8): with no deemed gain to shelter, the
        // loss bank offsets the decedent's death-year ordinary income and the
        // remainder EXPIRES (ITA §111(2) — a net-capital-loss carryforward does
        // not transfer to the surviving spouse), exactly as ADR 0046 §4
        // requires. The pre-fix code settled the decedent normally and left the
        // bank intact, stranding it (keyed to a member who never files again)
        // and overstating death-year CA tax. The deemed-disposition REALIZATION
        // stays gated to the last death (in the runner, not here); only the
        // loss-bank treatment is per-decedent.
        // `last_death` (axis C, 9zk.71) scans the whole path-so-far log; on a
        // ~700-turn monthly path that is the dominant per-turn cost (ly6
        // merrillfront-60h2). It is only needed on a settlement turn — a
        // December boundary, or the last-death turn. The last-death predicate
        // additionally requires the household to be empty POST-fold
        // (`n_alive_members() == 0`, an O(members) check), and a death can only
        // be AT `now` on a turn where the household just emptied. So on a
        // non-December turn with survivors, neither trigger can fire — skip the
        // scan entirely. This gate is byte-identical to computing `last`
        // unconditionally: when survivors remain on a non-boundary turn the old
        // code's `is_last_death` was already `false` (the `== 0` conjunct), so
        // it returned here too.
        self.ledger.capture_opening(view, now, self.fx_rate(view));
        // Nominal facts may be recorded now but attributed to an already paid
        // year. Replay them before the non-boundary early return.
        let amended = self.amended_indices(now);
        if self.ledger.nominal() {
            self.ledger
                .advance(view.log(), self.fx_rate(view), &amended)
                .map_err(|e| sim::Refused(format!("a reassessment was refused: {e}")))?;
        }
        let native_opening_year = (self.modeled_native_tax || self.native_tax_evidence.is_some())
            .then(|| view.horizon().start_at.year());
        let boundary_year = settled_year_in_scope(now, native_opening_year);
        let household_empty = view.household().n_alive_members() == 0;
        if boundary_year.is_none()
            && !household_empty
            && !self.ledger.has_revisions()
            && self.deferred_years.is_empty()
        {
            return Ok(actions);
        }

        // bead 1th + 2i73 / ADR 0054: derive the PATH-realized CAD→USD rate
        // from the market path's `SYNTH_CADUSD` leg (level is USD/CAD; the
        // CAD→USD rate is its reciprocal). No FX leg → the pinned constant, so a
        // market sampler without FX (and all existing goldens) settles
        // byte-identically. ONE rate now drives BOTH the income-entry USD→CAD
        // conversion (`set_fx_rate` below — bead 2i73, closing the two-rate
        // mistranslation where income entry was pinned at 0.73 while the settle
        // leg used the path rate) AND the treaty/FTC CA→USD seam
        // (`settle_at_fx`). Derived BEFORE the cache advance so the income-entry
        // rate is in place before any event is observed this turn.
        //
        // merrillfront-xdrz: the level→rate convention lives in
        // `crate::fx_rate_from_level` — the SAME helper the REPORT path reads
        // per settlement year — so the debit and report can never derive the
        // rate differently again.
        let fx_rate = self.fx_rate(view);

        // The last death in the in-path log is at `now` iff a death occurred
        // at `now`: deaths are chronological and the partial log only extends
        // to `now`. Reused for both the `is_last_death` predicate and the
        // `terminal_member` below.
        //
        // Advance the cache to `now` (consumes envelopes appended since the
        // last settlement, incl. any MemberDeceased), then read the terminal
        // death from the cache instead of rescanning the whole log (q49a.3 —
        // kills the 4th O(Y^2) pass). settle_year below re-advances idempotently.
        self.ledger
            .advance(view.log(), fx_rate, &amended)
            .map_err(|e| sim::Refused(format!("a reassessment was refused: {e}")))?;
        let last = self.ledger.latest_death();
        let is_last_death = last.is_some_and(|(t, _)| t == now) && household_empty;
        // The default settlement reads a year once each of its losses is
        // decided: a January boundary waits while a loss of the year still
        // has its period open. The last death settles every year left.
        let due: Vec<i32> = if self.ledger.nominal() {
            boundary_year.into_iter().collect()
        } else {
            self.deferred_years.extend(boundary_year);
            let portfolio = view.portfolio();
            let state = portfolio.state();
            let due: Vec<i32> = self
                .deferred_years
                .iter()
                .copied()
                .filter(|year| is_last_death || state.losses_decided(*year, now.date()))
                .collect();
            for year in &due {
                self.deferred_years.remove(year);
            }
            due
        };
        if due.is_empty() && !is_last_death && !self.ledger.has_revisions() {
            return Ok(actions);
        }

        // Settlement passes, ascending year order (the threader's loss banks
        // thread chronologically):
        //   1. a January boundary settles the COMPLETE previous year (72xo —
        //      every previous-year event, incl. December-turn realizations
        //      and prior tax-liquidation gains, is in the log by now), or,
        //      in the default settlement, the first turn after each of that
        //      year's losses is decided;
        //   2. the last-death turn ADDITIONALLY settles the death year
        //      terminally (rule B). A January last-death turn runs both.
        let mut passes: Vec<i32> = due;
        if is_last_death {
            passes.push(now.year());
        }

        // ADR 0087: the runner-owned cash buffer is created at sim start inside
        // the portfolio state and is NOT in the caller's static `account_types`
        // map (projected from the plan log before the buffer existed). Treat
        // ONLY that buffer account as `Cash` so the settlement drains it
        // cash-first like any Cash tier. Scoped to the buffer (not a blanket
        // sweep of all live accounts) so the FX-hedge overlay's own cash bucket —
        // an unmapped, freshly-id'd `Cash` account detached around the fold — is
        // left untouched, preserving its existing settlement behavior.
        // Read it from the authoritative portfolio instead of mutating the
        // configured map: a checkpoint must not turn this derived runtime
        // account into an apparent policy change on a fresh tax instance.
        let cash_buffer = view.portfolio().state().cash_buffer().map(|b| b.account_id);

        // Working balance snapshot threaded across the passes (see
        // `cash_first_attribution`): pass 2 attributes against what pass 1
        // left, never against the stale pre-debit snapshot.
        // The conditional policy protects an aggregate reserve. Cash-first
        // consumption and settlement must not both claim the same cash account.
        // Preview the SAME cash fold (incl. saved paycheck routing), then source
        // tax from those remaining balances. The live fold still runs once.
        let after_consumption = if self.preview_consumption {
            let withdrawal = actions.iter().find_map(|a| match a {
                Action::Withdrawal(w) => Some(w),
                _ => None,
            });
            let allocation = actions.iter().find_map(|a| match a {
                Action::Allocation(a) => Some(a),
                _ => None,
            });
            withdrawal.zip(allocation).map(|(w, a)| {
                sim::portfolio_state::consumption::fold(
                    view.portfolio().state().clone(),
                    w,
                    a,
                    now,
                    w.income_offset.to_f64_lossy(),
                )
            })
        } else {
            None
        };
        let portfolio_view = view.portfolio();
        let funding_book = after_consumption.as_ref().unwrap_or(portfolio_view.state());
        let mut working_balances: BTreeMap<AccountId, Decimal> = {
            use rust_decimal::prelude::FromPrimitive;
            funding_book
                .accounts()
                .filter(|(id, _)| funding_book.can_pay_tax(id))
                .map(|(id, acct)| {
                    (
                        *id,
                        Decimal::from_f64(if funding_book.cad_cash_book().is_some() {
                            acct.balance_in_numeraire(funding_book.cad_to_usd())
                        } else {
                            acct.balance()
                        })
                        .unwrap_or(Decimal::ZERO),
                    )
                })
                .collect()
        };

        let filing_history = crate::terminal::FilingHistory::from_log(view.log());
        let mut assessments: Vec<_> = self
            .ledger
            .take_revisions()
            .into_iter()
            .map(|(year, revision)| {
                let previous_due = revision
                    .before
                    .net_due(self.withholding_rates.get(&year).copied());
                (year, revision.after, previous_due)
            })
            .collect();
        for year in passes {
            if self.settled_years.contains(&year) {
                continue;
            }
            // Build the per-member returns the threader settles — the SAME
            // assembly score.rs's report path uses (9zk.71 axis A): one joint
            // (MFJ) US return + one CA return per filer, materializing
            // recurring/planned income up to `now` (merrillfront-9zk.65).
            // Year-scoped fold (merrillfront-pjan) via the incremental
            // `SettlementProjectionCache` (q49a.2): O(Δlog) per settlement.

            // Every member who DIES during this settled year settles under
            // terminal rule B (ITA §111(2)): the dying member's bank shelters
            // its death-year included capital gain, then offsets that member's
            // ordinary income; the remainder EXPIRES (no spousal transfer of a
            // net-capital-loss carryforward). This is NOT gated to the last
            // death — a first decedent's death year is terminal too, exactly as
            // ADR 0046 §4 specifies (merrillfront-4zc8). The first decedent's
            // year is settled at the following-January boundary pass, and a
            // calendar year is never settled twice (boundaries settle the prior
            // year; the last death ends the path), so this per-year derivation
            // is unambiguous. Both the debit (here) and the report path derive
            // it from the SAME log via `terminal_members_in_year` (the 9zk.71
            // debit==report parity invariant).
            let terminal_members = crate::terminal_members_in_year(view.log(), year);

            // The treaty/FTC CA→USD seam settles at the SAME `fx_rate`
            // derived above (bead 1th / ADR 0054). The threader threads the
            // per-member CA banks + US §1212 carryover internally (9zk.71
            // axis B).
            // Same recorded-marriage/year derivation as both report paths.
            // The modeled household has no QSS-qualifying dependent.
            let filing = filing_history.for_year(year, false);
            let native_evidence = self
                .native_tax_evidence
                .as_ref()
                .map(|by_year| {
                    by_year.get(&year).cloned().ok_or_else(|| {
                        sim::Refused(format!("missing dated tax-payment evidence for {year}"))
                    })
                })
                .transpose()?;

            // A year the engine refuses is the path's refusal, never a year
            // without tax.
            let assessment = self
                .ledger
                .assess(
                    view.log(),
                    ledger::TaxYearContext {
                        year,
                        cutoff: now.date(),
                        terminal_members,
                        filing,
                        fx: fx_rate,
                        native_evidence,
                    },
                    amended.get(&year).copied(),
                )
                .map_err(|e| sim::Refused(format!("the {year} settlement was refused: {e}")))?;
            self.settled_years.insert(year);
            assessments.push((year, assessment, Currency::zero()));
        }
        for (year, assessment, previous_due) in assessments {
            let settlement = &assessment.settlement;
            let total = settlement.total();
            // These quantities share the ledger's units. Nominal liabilities
            // remain nominal through growth; only funding hints are real here.
            let net_due = assessment
                .net_due(self.withholding_rates.get(&year).copied())
                .amount()
                - previous_due.amount();
            let payment_scale = if self.ledger.nominal() {
                view.portfolio()
                    .state()
                    .accounting_valuation()
                    .usd_price_level()
            } else {
                Decimal::ONE
            };
            // Opening prepayments were already removed from starting wealth.
            // Return any excess once, at the same year settlement; never erase
            // it with the nonnegative debit clamp.
            if net_due < Decimal::ZERO {
                assert!(
                    !self.ledger.nominal() || !working_balances.is_empty(),
                    "nominal tax refund requires an eligible receiving account"
                );
                if let Some(account) = working_balances
                    .keys()
                    .copied()
                    .min_by_key(|id| (self.debit_tier(id), *id))
                {
                    let refund = -net_due;
                    let cash_refund = if self.ledger.nominal() {
                        (refund
                            - funding_book
                                .unpaid_nominal_tax_for_year(CfTaxYear(year))
                                .amount())
                        .max(Decimal::ZERO)
                    } else {
                        refund
                    };
                    *working_balances.get_mut(&account).unwrap() += cash_refund / payment_scale;
                    actions.push(Action::ExogenousCredit {
                        per_account_attribution: BTreeMap::from([(
                            account,
                            Currency::<USD>::new(refund),
                        )]),
                        kind: if self.ledger.nominal() {
                            sim::action::ExogenousCreditKind::NominalTaxRefund {
                                year: CfTaxYear(year),
                            }
                        } else {
                            sim::action::ExogenousCreditKind::TaxRefund {
                                year: CfTaxYear(year),
                            }
                        },
                    });
                }
            }
            let debit_total = net_due.max(Decimal::ZERO);
            let kept = if total.amount() > Decimal::ZERO {
                debit_total / total.amount()
            } else {
                Decimal::ZERO
            };
            if debit_total > Decimal::ZERO {
                let attribution = self
                    .cash_first_attribution(
                        debit_total / payment_scale,
                        &mut working_balances,
                        cash_buffer,
                    )
                    .unwrap_or_default();
                if self.native_tax_evidence.is_some() {
                    let funded = attribution
                        .values()
                        .map(|cash| cash.amount())
                        .sum::<Decimal>();
                    if debit_total - funded * payment_scale > Decimal::new(5, 3) {
                        return Err(sim::Refused(format!(
                            "the {year} native tax bill requires full funding on its payment date"
                        )));
                    }
                }
                let mut payments = Vec::new();
                for (jur, amount) in [
                    (TaxJurisdiction::Us, settlement.us_paid),
                    (TaxJurisdiction::Ca, settlement.ca_paid),
                ] {
                    let paid = Currency::<USD>::new(amount.amount() * kept);
                    if paid.amount() > Decimal::ZERO {
                        payments.push(TaxObligation {
                            jurisdiction: jur,
                            // The SETTLED year (72xo) — a January debit pays
                            // the PREVIOUS year's bill.
                            year: CfTaxYear(year),
                            amount: paid,
                        });
                    }
                }
                actions.push(Action::ExogenousDebit {
                    per_account_attribution: attribution,
                    kind: if self.ledger.nominal() {
                        ExogenousDebitKind::NominalTax {
                            payments: payments
                                .into_iter()
                                .map(|p| sim::action::NominalTaxObligation {
                                    jurisdiction: p.jurisdiction,
                                    year: p.year,
                                    amount_nominal_usd: p.amount,
                                })
                                .collect(),
                        }
                    } else {
                        ExogenousDebitKind::Tax { payments }
                    },
                });
            }
        }
        Ok(actions)
    }
}

#[cfg(test)]
mod loss_bank_tests {
    use super::*;

    #[test]
    fn new_records_the_initial_bank_members() {
        // The rewriter seeds its settlement cache with the member keys of the
        // per-member CA loss banks — the bank-member seed the cache filters the
        // per-member CA return set against each settlement turn.
        let m0 = MemberId::from_path_local(0, 0);
        let m1 = MemberId::from_path_local(0, 1);
        let mut banks = BTreeMap::new();
        banks.insert(
            m0,
            CaLossCarryforward::new(domain::currency::Currency::<domain::currency::CAD>::new(
                rust_decimal::Decimal::new(1_000_000, 0),
            )),
        );
        banks.insert(
            m1,
            CaLossCarryforward::new(domain::currency::Currency::<domain::currency::CAD>::new(
                rust_decimal::Decimal::ZERO,
            )),
        );
        let r = TaxSettlementRewriter::new(
            std::collections::BTreeMap::new(),
            banks,
            UsCapitalLossCarryover::zero(),
        );
        let ledger::Ledger::Legacy { cache, .. } = r.ledger else {
            panic!("legacy constructor")
        };
        assert!(cache.bank_members().contains(&m0));
        assert!(cache.bank_members().contains(&m1));
    }
}

#[cfg(test)]
mod debit_tier_tests {
    use super::*;

    #[test]
    fn live_cash_reserve_is_spent_first_without_changing_account_configuration() {
        let taxable = AccountId::from_path_local(0, 0);
        let reserve = AccountId::from_path_local(0, 1);
        let unknown = AccountId::from_path_local(0, 2);
        let r = rewriter_with(taxable, AccountType::Taxable);
        let configuration = r.account_types.clone();
        let mut balances = BTreeMap::from([
            (taxable, Decimal::from(100)),
            (reserve, Decimal::from(30)),
            (unknown, Decimal::from(1000)),
        ]);
        let paid = r
            .cash_first_attribution(Decimal::from(50), &mut balances, Some(reserve))
            .unwrap();
        assert_eq!(paid[&reserve], Currency::new(Decimal::from(30)));
        assert_eq!(paid[&taxable], Currency::new(Decimal::from(20)));
        assert!(!paid.contains_key(&unknown));
        assert_eq!(balances[&reserve], Decimal::ZERO);
        assert_eq!(balances[&taxable], Decimal::from(80));
        assert_eq!(balances[&unknown], Decimal::from(1000));
        assert_eq!(r.account_types, configuration);

        // An explicit account type still takes precedence over the fallback.
        let mut typed = rewriter_with(taxable, AccountType::Taxable);
        typed.account_types.insert(reserve, AccountType::RothIra);
        balances.insert(reserve, Decimal::from(30));
        let paid = typed
            .cash_first_attribution(Decimal::from(50), &mut balances, Some(reserve))
            .unwrap();
        assert_eq!(paid[&taxable], Currency::new(Decimal::from(50)));
        assert!(!paid.contains_key(&reserve));
        assert_eq!(balances[&reserve], Decimal::from(30));
    }

    fn rewriter_with(id: AccountId, ty: AccountType) -> TaxSettlementRewriter {
        let mut types = BTreeMap::new();
        types.insert(id, ty);
        TaxSettlementRewriter::new(types, BTreeMap::new(), UsCapitalLossCarryover::zero())
    }

    #[test]
    fn insurance_cash_value_is_deferred_tier_3() {
        // Mirrors `TaxAwareSequencer::tier()`: CV is deferred-like (tier 3,
        // spec §4), debited after Cash/Taxable/TFSA but before Roth.
        let cv_id = AccountId::new();
        let r = rewriter_with(cv_id, AccountType::InsuranceCashValue);
        assert_eq!(
            r.debit_tier(&cv_id),
            3,
            "cash value debits at deferred tier 3"
        );
    }

    #[test]
    fn debit_tier_mirrors_sequencer_hierarchy() {
        // Spot-check the full hierarchy stays in lockstep with sequencing.rs.
        let cash = AccountId::new();
        let taxable = AccountId::new();
        let tfsa = AccountId::new();
        let rrsp = AccountId::new();
        let roth = AccountId::new();
        let beneficiary = MemberId::new();
        let plan_529 = AccountId::new();

        let mut types = BTreeMap::new();
        types.insert(cash, AccountType::Cash);
        types.insert(taxable, AccountType::Taxable);
        types.insert(tfsa, AccountType::Tfsa);
        types.insert(rrsp, AccountType::Rrsp);
        types.insert(roth, AccountType::RothIra);
        types.insert(plan_529, AccountType::Plan529 { beneficiary });
        let r = TaxSettlementRewriter::new(types, BTreeMap::new(), UsCapitalLossCarryover::zero());

        assert_eq!(r.debit_tier(&cash), 0);
        assert_eq!(r.debit_tier(&taxable), 1);
        assert_eq!(r.debit_tier(&tfsa), 2);
        assert_eq!(r.debit_tier(&rrsp), 3);
        assert_eq!(r.debit_tier(&roth), 4);
        assert_eq!(r.debit_tier(&plan_529), 5, "529 skipped");
    }
}

mod forecast;

pub mod archive;
mod ledger;
mod reassessment;
pub(crate) mod table_amendment;
pub use ledger::AnnualOpeningTableIndex;
pub use table_amendment::TableAmendment;
