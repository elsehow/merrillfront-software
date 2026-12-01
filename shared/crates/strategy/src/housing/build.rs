//! Build the [`HousingPolicy`] overlay vector from the plan log's buyable-home
//! catalogue + a tenure×tier **selection** (ADR 0074 v4 inc4 Step C) — the
//! buy-side analogue of
//! [`di_policies_from_log`](crate::disability_insurance::build::di_policies_from_log).
//!
//! The plan-loader compiled each `housing_needs` phase into
//! [`CashflowEvent::HousingPurchaseConfigured`] catalogue entries (one per
//! `{Floor, Upgrade}` tier per ladder **rung** — ADR 0117), carrying the fully
//! home-cost-derived `HomePurchase` parameters. A buy ARM names which
//! `(phase, tier, rung)` it actually buys via the [`HousingSelection`]; this
//! builder reads those entries off the log and constructs the policies.
//!
//! **Rent is the base case (ADR 0117 § 3).** An empty selection — no explicit
//! `buy` entries and no `buy_rung` — returns an empty `Vec`, byte-identical to
//! wearing no housing overlay (the `fraction == 0` discipline). A buy SCENARIO
//! selects one ladder rung with `buy_rung` (CLI `--housing_buy_rung <n>`),
//! which activates that rung's flexible-start auto-engage. Which rung is
//! *affordable* is read off per-rung scenario results by dominance — never an
//! in-sim choice policy.
//!
//! Tenure is therefore a strategy SELECTION on one config, never a config fork —
//! ADR 0074 Context §1's mandate. The selection carries NO BO search dims: like
//! DI, the home is a configured product and the arm engages it on/off.

use cashflow::event::{CashflowEvent, HousingTier};
use domain::id::MemberId;
use events::EventLog;
use sim::HouseholdSnapshot;
use sim::horizon::horizon_from_log;
use sim::optimizable::StrategyConstructionError;

use super::mortgage::RateConvention;
use super::policy::HousingPolicy;
use super::product::{HomePurchase, HousingPhase};

/// The sole rung of a single-buy phase — the default for selection entries
/// that predate the ladder (ADR 0117).
fn default_rung() -> u8 {
    1
}

/// One entry of a tenure×tier selection: BUY `phase` at quality `tier`,
/// ladder rung `rung`. Fixed-timing (the flexible-start path is `buy_rung`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize)]
pub struct HousingSelectionEntry {
    /// The `housing_needs` phase to buy (must match a catalogue entry).
    pub phase: HousingPhase,
    /// The quality tier to buy it at (`Floor` = schedule percentile, `Upgrade` =
    /// the bumped percentile).
    pub tier: HousingTier,
    /// The ladder rung to buy (1-based YAML order; ADR 0117). Defaults to 1 —
    /// the sole rung of a single-buy phase.
    #[serde(default = "default_rung")]
    pub rung: u8,
}

/// A buy arm's tenure choice. EMPTY (default) is the all-rent BASE CASE
/// (ADR 0117 § 3): no homes ⇒ byte-identical to no overlay.
#[derive(Debug, Clone, Default, PartialEq, Eq, serde::Deserialize)]
pub struct HousingSelection {
    /// Explicit fixed-timing `(phase, tier, rung)` arms.
    #[serde(default)]
    pub buy: Vec<HousingSelectionEntry>,
    /// The buy SCENARIO selector (ADR 0117): engage the flexible-start
    /// auto-engage of exactly this ladder rung (1-based) in every phase that
    /// carries one. `None` (default) ⇒ rent base case. `finplan score
    /// --housing_buy_rung <n>` sets it for every trial.
    #[serde(default)]
    pub buy_rung: Option<u8>,
}

impl HousingSelection {
    pub fn is_empty(&self) -> bool {
        self.buy.is_empty() && self.buy_rung.is_none()
    }
}

/// Build the [`HousingPolicy`] vector a buy arm wears, from the plan log's
/// catalogue + `selection`. Empty selection (the rent base case) ⇒ empty Vec
/// (byte-identical). Errors if the selection names a `(phase, tier, rung)`
/// with no catalogue entry, or a `buy_rung` no phase carries — a misconfigured
/// arm fails loudly, never silently buys nothing.
pub fn housing_policies_from_log(
    plan: &EventLog,
    selection: &HousingSelection,
) -> Result<Vec<HousingPolicy>, StrategyConstructionError> {
    let mut purchases: Vec<HomePurchase> = Vec::new();
    if let Some(rung) = selection.buy_rung {
        purchases.extend(auto_engage_purchases(plan, rung)?);
        if purchases.is_empty() {
            return Err(StrategyConstructionError::BuildFailed(format!(
                "buy_rung {rung} selected but no phase carries an auto-engaging \
                 buy rung {rung} — misconfigured buy scenario"
            )));
        }
    }
    purchases.extend(
        selection
            .buy
            .iter()
            .map(|sel| catalogue_entry(plan, sel))
            .collect::<Result<Vec<_>, _>>()?,
    );

    if purchases.is_empty() {
        // Rent base case (ADR 0117 § 3): no rung selected, no explicit arm ⇒
        // all-rent, byte-identical to the bare base (no horizon / household
        // projection performed).
        return Ok(Vec::new());
    }

    let horizon = horizon_from_log(plan);
    let start_at = horizon.start_at;
    let horizon_months = horizon.len_months;

    let household = HouseholdSnapshot::from_log(plan).map_err(|e| {
        StrategyConstructionError::BuildFailed(format!("household projection: {e:?}"))
    })?;
    // The adults whose aliveness gates the housing streams (matches the
    // universal-rent debit's `AnyMemberAlive(adults)`). Deterministic order —
    // mortality-invariant (`all_member_ids`, not the alive subset).
    let mut members: Vec<MemberId> = household.all_member_ids().collect();
    members.sort();

    Ok(purchases
        .into_iter()
        .map(|purchase| HousingPolicy::new(purchase, start_at, horizon_months, members.clone()))
        .collect())
}

/// `true` if the plan log declares a home-PURCHASE goal — an auto-engaging
/// `flex_buy` rung, emitted as a `CashflowEvent::HousingPurchaseConfigured`. Such
/// a plan is only modeled correctly by a HOUSING-aware strategy (one wearing the
/// [`HousingPolicy`](super::HousingPolicy) overlay); a bare strategy silently
/// IGNORES the goal — the home is never bought and `own_and_hold` scores 0, a
/// misleading all-rent result rather than an error. `finplan score` uses this to
/// REFUSE a non-housing strategy on a buy-housing plan (the inc5b lesson: a whole
/// sweep ran on bare `tpawg` and silently never bought). Independent of the
/// `buy_rung` scenario selector (which engages a buy WITHIN a housing strategy —
/// the buy scenario is `tpawg-with-housing --housing_buy_rung <n>`, the rent
/// base case is the unflagged run, and neither is a bare strategy).
pub fn plan_has_housing_buy(plan: &EventLog) -> bool {
    plan.iter()
        .any(|env| env.variant == "CashflowEvent::HousingPurchaseConfigured")
}

/// Auto-engage the flexible-start FLOOR purchase(s) of ladder rung `rung`
/// (ADR 0074 Stage B, per-rung per ADR 0117, per-PHASE per ADR 0120): tenure
/// is a WORLD property, so a buy world purchases in EVERY phase that carries a
/// windowed rung — the family home in its window, then the empty-nest
/// downsize in its own. Each phase engages rung `min(rung, its top windowed
/// rung)` (a single-grade phase clamps every selector to its one rung); each
/// purchase fires at the earliest affordable month in its own window. Other
/// rungs' entries stay inert. Phases with no flex_buy rung emit no windowed
/// entry.
fn auto_engage_purchases(
    plan: &EventLog,
    rung: u8,
) -> Result<Vec<HomePurchase>, StrategyConstructionError> {
    use std::collections::HashMap;
    // Pass 1: each phase's top windowed rung — the clamp ceiling.
    let mut top_by_phase: HashMap<String, u8> = HashMap::new();
    for env in plan.iter() {
        if env.variant != "CashflowEvent::HousingPurchaseConfigured" {
            continue;
        }
        let Ok(CashflowEvent::HousingPurchaseConfigured {
            phase,
            rung: entry_rung,
            flex_buy_window: Some(_),
            ..
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        let top = top_by_phase.entry(phase.as_str().to_string()).or_insert(0);
        *top = (*top).max(entry_rung);
    }
    // Pass 2: engage each phase's clamped rung.
    let mut out = Vec::new();
    for env in plan.iter() {
        if env.variant != "CashflowEvent::HousingPurchaseConfigured" {
            continue;
        }
        let Ok(CashflowEvent::HousingPurchaseConfigured {
            phase,
            rung: entry_rung,
            tier: _,
            world_b: _,
            niceness_percentile: _,
            purchase_month_offset,
            sale_month_offset,
            selling_cost_fraction,
            price,
            imputed_rent_monthly,
            carrying_cost_monthly,
            down_payment_fraction,
            amortization_months,
            term_months,
            rate_spread_annual,
            transaction_cost_fraction,
            flex_buy_window,
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        let Some(&top) = top_by_phase.get(phase.as_str()) else {
            continue;
        };
        if entry_rung != rung.min(top) {
            continue;
        }
        let Some((start_offset, end_offset)) = flex_buy_window else {
            continue;
        };
        out.push(HomePurchase {
            phase: HousingPhase::new(phase.as_str()),
            rung: entry_rung,
            purchase_month_offset,
            sale_month_offset,
            selling_cost_fraction,
            price,
            down_payment_fraction,
            amortization_months,
            term_months,
            rate_convention: RateConvention::CanadianFixed,
            rate_spread_annual,
            imputed_rent_monthly,
            carrying_cost_monthly,
            transaction_cost_fraction,
            purchase_window: Some(super::product::PurchaseWindow {
                start_offset,
                end_offset,
            }),
        });
    }
    Ok(out)
}

/// Find the catalogue entry for `sel` and project it to a [`HomePurchase`]. The
/// rate convention is always Canadian fixed (semi-annual compounding, ADR 0074
/// Decision 3) — the catalogue does not carry it; a Canadian mortgage is the
/// domain.
pub fn catalogue_entry(
    plan: &EventLog,
    sel: &HousingSelectionEntry,
) -> Result<HomePurchase, StrategyConstructionError> {
    for env in plan.iter() {
        if env.variant != "CashflowEvent::HousingPurchaseConfigured" {
            continue;
        }
        let Ok(CashflowEvent::HousingPurchaseConfigured {
            phase,
            rung,
            tier,
            world_b: _,
            niceness_percentile: _,
            purchase_month_offset,
            sale_month_offset,
            selling_cost_fraction,
            price,
            imputed_rent_monthly,
            carrying_cost_monthly,
            down_payment_fraction,
            amortization_months,
            term_months,
            rate_spread_annual,
            transaction_cost_fraction,
            // Explicit tenure×tier arm ⇒ FIXED timing; the window (set only on the
            // Floor of a flex_buy rung) is consumed by `auto_engage_purchases`.
            flex_buy_window: _,
        }) = cashflow::codec::decode(env)
        else {
            continue;
        };
        if phase.as_str() != sel.phase.as_str() || tier != sel.tier || rung != sel.rung {
            continue;
        }
        return Ok(HomePurchase {
            phase: HousingPhase::new(phase.as_str()),
            rung,
            purchase_month_offset,
            sale_month_offset,
            selling_cost_fraction,
            price,
            down_payment_fraction,
            amortization_months,
            term_months,
            rate_convention: RateConvention::CanadianFixed,
            rate_spread_annual,
            imputed_rent_monthly,
            carrying_cost_monthly,
            transaction_cost_fraction,
            // Fixed-timing buy arm (the explicit tenure×tier selection). The
            // flexible-start window is wired by the flex_buy desugar (Stage B).
            purchase_window: None,
        });
    }
    Err(StrategyConstructionError::BuildFailed(format!(
        "no housing catalogue entry for phase {:?} tier {:?} rung {} — misconfigured buy arm",
        sel.phase, sel.tier, sel.rung
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use domain::currency::{CAD, Currency};
    use domain::id::EventId;
    use domain::time::{Date, Timestamp};
    use events::{Actor, SamplerId, SystemActor};
    use rust_decimal::Decimal;

    fn actor() -> Actor {
        Actor::System(SystemActor::Sampler(SamplerId("test".into())))
    }

    /// A log carrying one `family`/`Floor` catalogue entry (no household) at
    /// `rung` with the given `flex_buy_window` — `None` = a fixed-timing arm,
    /// `Some` = an auto-engaging flexible-start rung.
    fn log_with_rung_window(rung: u8, flex_buy_window: Option<(u32, u32)>) -> EventLog {
        let mut log = EventLog::in_memory();
        append_entry(&mut log, rung, flex_buy_window, Decimal::from(2_000_000));
        log
    }

    fn append_entry(
        log: &mut EventLog,
        rung: u8,
        flex_buy_window: Option<(u32, u32)>,
        price: Decimal,
    ) {
        append_entry_for_phase(log, "family", rung, flex_buy_window, price)
    }

    fn append_entry_for_phase(
        log: &mut EventLog,
        phase: &str,
        rung: u8,
        flex_buy_window: Option<(u32, u32)>,
        price: Decimal,
    ) {
        let ts = Timestamp::from_date(Date::from_ymd(2029, 1, 1).unwrap());
        let ev = CashflowEvent::HousingPurchaseConfigured {
            phase: phase.into(),
            rung,
            tier: HousingTier::Floor,
            niceness_percentile: 75,
            world_b: false,
            purchase_month_offset: 36,
            sale_month_offset: None,
            selling_cost_fraction: 0.05,
            price: Currency::<CAD>::new(price),
            imputed_rent_monthly: Currency::<CAD>::new(Decimal::from(6_000)),
            carrying_cost_monthly: Currency::<CAD>::new(Decimal::from(2_000)),
            down_payment_fraction: 0.2,
            amortization_months: 300,
            term_months: 60,
            rate_spread_annual: 0.015,
            transaction_cost_fraction: 0.03,
            flex_buy_window,
        };
        log.append(cashflow::codec::encode(
            &ev,
            EventId::new(),
            ts,
            ts,
            actor(),
        ))
        .unwrap();
    }

    /// A log carrying one fixed-timing `family`/`Floor` rung-1 entry (no
    /// household, no window).
    fn log_with_family_floor() -> EventLog {
        log_with_rung_window(1, None)
    }

    fn sel(phase: &str, tier: HousingTier) -> HousingSelectionEntry {
        HousingSelectionEntry {
            phase: HousingPhase::new(phase),
            tier,
            rung: 1,
        }
    }

    #[test]
    fn catalogue_entry_maps_every_field() {
        let log = log_with_family_floor();
        let p = catalogue_entry(&log, &sel("family", HousingTier::Floor)).unwrap();
        assert_eq!(p.purchase_month_offset, 36);
        assert_eq!(p.price.amount(), Decimal::from(2_000_000));
        assert_eq!(p.imputed_rent_monthly.amount(), Decimal::from(6_000));
        assert_eq!(p.carrying_cost_monthly.amount(), Decimal::from(2_000));
        assert_eq!(p.down_payment_fraction, 0.2);
        assert_eq!(p.amortization_months, 300);
        assert_eq!(p.term_months, 60);
        assert_eq!(p.rate_spread_annual, 0.015);
        assert_eq!(p.transaction_cost_fraction, 0.03);
        // The catalogue does not carry the convention; the builder pins Canadian.
        assert!(matches!(p.rate_convention, RateConvention::CanadianFixed));
    }

    #[test]
    fn catalogue_entry_missing_is_loud() {
        let log = log_with_family_floor();
        // Right phase, wrong tier ⇒ no entry.
        assert!(catalogue_entry(&log, &sel("family", HousingTier::Upgrade)).is_err());
        // Wrong phase ⇒ no entry.
        assert!(catalogue_entry(&log, &sel("current", HousingTier::Floor)).is_err());
        // Right phase + tier, wrong RUNG ⇒ no entry (ADR 0117).
        let mut wrong_rung = sel("family", HousingTier::Floor);
        wrong_rung.rung = 2;
        assert!(catalogue_entry(&log, &wrong_rung).is_err());
    }

    #[test]
    fn empty_selection_is_the_rent_base_case() {
        // ADR 0117 § 3: even an auto-engaging (windowed) rung stays INERT with
        // no `buy_rung` selected — rent is the default.
        let log = log_with_rung_window(1, Some((36, 120)));
        let policies = housing_policies_from_log(&log, &HousingSelection::default()).unwrap();
        assert!(
            policies.is_empty(),
            "rent base case wears no housing overlay"
        );
    }

    #[test]
    fn selection_naming_a_missing_entry_fails_the_build() {
        let log = log_with_family_floor();
        let selection = HousingSelection {
            buy: vec![sel("nonexistent", HousingTier::Floor)],
            buy_rung: None,
        };
        assert!(
            housing_policies_from_log(&log, &selection).is_err(),
            "a buy arm naming a phase with no catalogue entry must fail loudly"
        );
    }

    #[test]
    fn valid_selection_builds_one_policy_per_entry() {
        let log = log_with_family_floor();
        let selection = HousingSelection {
            buy: vec![sel("family", HousingTier::Floor)],
            buy_rung: None,
        };
        let policies = housing_policies_from_log(&log, &selection).unwrap();
        assert_eq!(policies.len(), 1);
    }

    #[test]
    fn buy_rung_engages_only_the_selected_rung() {
        // Two windowed rungs on the ladder; the scenario engages exactly one.
        let mut log = EventLog::in_memory();
        append_entry(&mut log, 1, Some((36, 120)), Decimal::from(1_500_000));
        append_entry(&mut log, 2, Some((36, 120)), Decimal::from(2_500_000));

        let p1 = auto_engage_purchases(&log, 1).unwrap();
        assert_eq!(p1.len(), 1);
        assert_eq!(p1[0].price.amount(), Decimal::from(1_500_000));
        let p2 = auto_engage_purchases(&log, 2).unwrap();
        assert_eq!(p2.len(), 1);
        assert_eq!(p2[0].price.amount(), Decimal::from(2_500_000));

        let w = p2[0]
            .purchase_window
            .expect("auto-engaged purchase carries the flexible-start window");
        assert_eq!((w.start_offset, w.end_offset), (36, 120));
    }

    #[test]
    fn buy_rung_above_a_phase_top_clamps_to_its_top() {
        // ADR 0120: a phase with fewer rungs than the selector engages its TOP
        // windowed rung — a single-grade downsize phase joins every buy world.
        let log = log_with_rung_window(1, Some((36, 120)));
        let p = auto_engage_purchases(&log, 3).unwrap();
        assert_eq!(p.len(), 1, "rung 3 clamps to the phase's top rung (1)");
        assert_eq!(p[0].rung, 1);
    }

    #[test]
    fn buy_rung_engages_every_windowed_phase_at_its_clamped_rung() {
        // Family carries rungs 1..2; the empty-nest downsize carries one grade.
        // A buy world (`--housing_buy_rung 2`) buys BOTH: family at rung 2,
        // empty_nest clamped to its rung 1 (tenure is a world property).
        let mut log = EventLog::in_memory();
        append_entry(&mut log, 1, Some((36, 120)), Decimal::from(1_500_000));
        append_entry(&mut log, 2, Some((36, 120)), Decimal::from(2_500_000));
        append_entry_for_phase(
            &mut log,
            "empty_nest",
            1,
            Some((300, 420)),
            Decimal::from(1_100_000),
        );
        let p = auto_engage_purchases(&log, 2).unwrap();
        assert_eq!(p.len(), 2, "one purchase per windowed phase");
        let family = p.iter().find(|h| h.phase.as_str() == "family").unwrap();
        assert_eq!(family.rung, 2);
        assert_eq!(family.price.amount(), Decimal::from(2_500_000));
        let en = p.iter().find(|h| h.phase.as_str() == "empty_nest").unwrap();
        assert_eq!(en.rung, 1, "single-grade phase clamps the selector");
        let w = en.purchase_window.unwrap();
        assert_eq!((w.start_offset, w.end_offset), (300, 420));
    }

    #[test]
    fn buy_rung_with_no_windowed_rung_anywhere_is_loud() {
        // Only a fixed-timing (windowless) entry on the log ⇒ a buy_rung
        // selection engages nothing — misconfigured scenario, fail loudly.
        let log = log_with_family_floor();
        let selection = HousingSelection {
            buy: vec![],
            buy_rung: Some(1),
        };
        assert!(
            housing_policies_from_log(&log, &selection).is_err(),
            "a buy_rung scenario on a windowless catalogue must fail loudly"
        );
    }

    #[test]
    fn fixed_timing_entry_never_auto_engages() {
        // A no-window catalogue entry does NOT auto-engage even when its rung is
        // selected — flexible-start is opt-in via the window.
        let log = log_with_family_floor();
        assert!(auto_engage_purchases(&log, 1).unwrap().is_empty());
    }
}
