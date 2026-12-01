//! `finplan score` output shapes: the stdout JSON envelope (see the module
//! docs in [`super`] for the two-shape contract), the tax-summary emitter, the
//! per-path CSV writers, and the trace-CSV diagnostic.

use anyhow::Context;
use scoring::PathScore;

use super::args::{ScoreArgs, SequencerKind};

/// Per-path scores as JSON for `--emit-per-path`. Shared by the pre-tax and
/// tax-aware run paths (`run` and `run_with_strategy_tax_aware`).
///
/// DELIBERATE SUBSET of [`PathScore`]: only the per-path fields the offline
/// consumers read. A new `PathScore` field is NOT emitted here unless added
/// explicitly — silent omission is the failure mode, so when you add a field
/// downstream consumers need per-path, extend this list.
pub(super) fn per_path_to_json(per_path: &[(u64, PathScore)]) -> Vec<serde_json::Value> {
    per_path
        .iter()
        .map(|(seed, ps)| {
            serde_json::json!({
                "seed": seed,
                "lifespan_months": ps.lifespan_months,
                "essential_shortfall": ps.essential_shortfall,
                "terminal_wealth": ps.terminal_wealth,
            })
        })
        .collect()
}

/// Assemble the combined-output envelope `{policy_score, tax_summary?,
/// per_path?}` from the flags. Shared by all four scoring paths (pre-tax /
/// tax-aware × oracle / kernel) so the optional blocks never drift between them.
/// Callers on the bare-`PolicyScore` shape (no flags, no sequencer) must NOT
/// call this — that shape is golden-pinned.
pub(super) fn score_envelope(
    policy_score: &scoring::PolicyScore,
    per_path: &[(u64, PathScore)],
    tax_summary: Option<serde_json::Value>,
    args: &ScoreArgs,
) -> serde_json::Value {
    let mut combined = serde_json::Map::new();
    if let Some(reference) = args
        .score_provenance
        .as_ref()
        .and_then(|p| p.get("accounted_reference"))
    {
        combined.insert("accounted_reference".into(), reference.clone());
    }
    if let Some(refresh) = args
        .score_provenance
        .as_ref()
        .and_then(|p| p["decision"].get("reference_refresh"))
    {
        combined.insert("reference_refresh".into(), refresh.clone());
    }

    if let Some(receipt) = &args.opening_trade_receipt {
        combined.insert("opening_trade".into(), receipt.clone());
    }
    combined.insert(
        "policy_score".into(),
        serde_json::to_value(policy_score).expect("PolicyScore serializes"),
    );
    if let Some(tax) = tax_summary {
        combined.insert("tax_summary".into(), tax);
    }
    if args.emit_per_path {
        combined.insert(
            "per_path".into(),
            serde_json::Value::Array(per_path_to_json(per_path)),
        );
    }
    serde_json::Value::Object(combined)
}

/// Pretty JSON in single-trial mode (the byte-identical golden contract);
/// one compact line per trial in batch/NDJSON mode.
pub(super) fn write_json<W: std::io::Write, T: serde::Serialize>(
    handle: &mut W,
    value: &T,
    compact: bool,
) -> anyhow::Result<()> {
    if compact {
        serde_json::to_writer(&mut *handle, value)?;
    } else {
        serde_json::to_writer_pretty(&mut *handle, value)?;
    }
    Ok(())
}

/// Lowercase-hex SHA-256 of `bytes`. Used by the run-manifest to fingerprint
/// the plan file (detects YAML drift between two runs whose scores disagree).
pub(super) fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// `sha256:<hex>` digest of a seed vector (each seed hashed little-endian, in
/// order). Pins the ordered seed roster without a 2000-element array. Equal
/// digests establish equal seeds; matching world/engine inputs are ALSO needed
/// before they can establish equal simulated worlds (ADR 0127).
pub(super) fn seed_digest(seeds: &[u64]) -> String {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    for s in seeds {
        h.update(s.to_le_bytes());
    }
    let hex: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
    format!("sha256:{hex}")
}

/// Emit the tax-aware scoring JSON (`policy_score` + `tax_summary` [+
/// `per_path`]) — shared by the oracle and kernel (v2c) arms of
/// [`run_with_strategy_tax_aware`].
pub(super) fn emit_tax_output(
    policy_score: scoring::PolicyScore,
    per_path: &[(u64, scoring::PathScore)],
    extras: &[(f64, f64, f64)],
    kind: SequencerKind,
    args: &ScoreArgs,
) -> anyhow::Result<()> {
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut handle = stdout.lock();

    let n = extras.len().max(1) as f64;
    let mean_us: f64 = extras.iter().map(|(us, _, _)| us).sum::<f64>() / n;
    let mean_ca: f64 = extras.iter().map(|(_, ca, _)| ca).sum::<f64>() / n;
    let mean_ftc: f64 = extras.iter().map(|(_, _, ftc)| ftc).sum::<f64>() / n;

    // Native assessed liabilities, net of treaty FTC (means across paths).
    // These are not cash-payment receipts: withholding, opening prepayments
    // and unpaid arrears can make settlement cashflows differ. Actual payments
    // are recorded by TaxPaid; unpaid principal reduces terminal net worth.
    let tax_summary = serde_json::json!({
        "sequencer": kind.as_str(),
        "tax_owed_us": mean_us,
        "tax_owed_ca": mean_ca,
        "ftc_claimed": mean_ftc,
    });

    let combined = score_envelope(&policy_score, per_path, Some(tax_summary), args);
    write_json(&mut handle, &combined, args.compact_output)?;
    writeln!(handle)?;
    Ok(())
}

/// Write the retained per-path goal native scores as CSV: one row per path
/// (`seed`), one column per goal in priority order. This is the full
/// distribution (br5enh) — every path's `[0,1]` native score per goal, from
/// which any worst-tail lens is an offline reslice.
/// The COMPLETE per-path record: `seed`, every goal's native score (priority
/// order), then every scalar `PathScore` field. This is the "retain everything
/// per path" contract (br5enh / ADR 0076 full-distribution default) — once
/// emitted, ANY offline reslice (any worst-tail definition, the essentials gate,
/// a different downside selector) is a zero-re-sim read of this file. Adding a
/// PathScore field automatically adds a column (single source: `path_score_columns`).
pub(super) fn write_goal_scores_csv(
    path: &std::path::Path,
    goals: &[scoring::GoalPlan],
    per_path: &[(u64, scoring::PathScore)],
    rows: &[Vec<f64>],
) -> anyhow::Result<()> {
    use std::fmt::Write as _;
    use std::io::Write as _;
    let mut f = std::fs::File::create(path)
        .with_context(|| format!("creating per-path record CSV {}", path.display()))?;

    let mut header = String::from("seed");
    for g in goals {
        let _ = write!(header, ",{}", g.goal.id.as_str());
    }
    // PathScore columns — names from the first row's schema (every row shares it).
    if let Some((_, ps0)) = per_path.first() {
        for (name, _) in path_score_columns(ps0) {
            let _ = write!(header, ",{name}");
        }
    }
    writeln!(f, "{header}")?;

    for (i, (seed, ps)) in per_path.iter().enumerate() {
        let mut line = seed.to_string();
        for v in rows.get(i).map(|r| r.as_slice()).unwrap_or(&[]) {
            let _ = write!(line, ",{v}");
        }
        for (_, v) in path_score_columns(ps) {
            let _ = write!(line, ",{v}");
        }
        writeln!(f, "{line}")?;
    }
    Ok(())
}

/// Per-path goal DOLLARS CSV: `seed`, then `<goal>_funded,<goal>_planned` (real-USD
/// totals from the waterfall, summed over the path's life) for each goal in
/// priority order, then `terminal_wealth` and `lifespan_months`. The funded
/// dollars share `terminal_wealth`'s real-USD frame, so per-goal funded spend and
/// the estate are directly summable (e.g. lifetime + bequest charitable giving).
pub(super) fn write_goal_dollars_csv(
    path: &std::path::Path,
    goals: &[scoring::GoalPlan],
    per_path: &[(u64, scoring::PathScore)],
    rows: &[Vec<(f64, f64)>],
) -> anyhow::Result<()> {
    use std::fmt::Write as _;
    use std::io::Write as _;
    let mut f = std::fs::File::create(path)
        .with_context(|| format!("creating per-path goal-dollars CSV {}", path.display()))?;

    let mut header = String::from("seed");
    for g in goals {
        let id = g.goal.id.as_str();
        let _ = write!(header, ",{id}_funded,{id}_planned");
    }
    let _ = write!(header, ",terminal_wealth,lifespan_months");
    writeln!(f, "{header}")?;

    for (i, (seed, ps)) in per_path.iter().enumerate() {
        let mut line = seed.to_string();
        for (funded, planned) in rows.get(i).map(|r| r.as_slice()).unwrap_or(&[]) {
            let _ = write!(line, ",{funded},{planned}");
        }
        let _ = write!(line, ",{},{}", ps.terminal_wealth, ps.lifespan_months);
        writeln!(f, "{line}")?;
    }
    Ok(())
}

/// Every scalar `PathScore` field as `(column name, value)` — the single source
/// of truth for both the header and the rows of the per-path record CSV, so the
/// two can never drift and a new field shows up as a new column for free.
fn path_score_columns(ps: &scoring::PathScore) -> [(&'static str, f64); 4] {
    [
        ("essential_shortfall", ps.essential_shortfall),
        ("lifespan_months", ps.lifespan_months as f64),
        ("terminal_wealth", ps.terminal_wealth),
        ("prescribed_equity_pct", ps.prescribed_equity_pct),
    ]
}

/// THROWAWAY trace diagnostic: one per-lived-month row of cashflow mechanics
/// for a single simulated path (mf-retire2030 income-channel trace).
pub(super) struct TraceRow {
    month_index: u32,
    year: i32,
    month: u32,
    portfolio_balance: Option<f64>,
    income_credited: f64,
    essential_target: f64,
    essential_withdrawn: f64,
    flex_target: f64,
    flex_withdrawn: f64,
    disc_withdrawn: f64,
    flex_capped: u8,
    tax_debit: f64,
    equity_fraction: Option<f32>,
}

/// Walk a completed path's `SimView` and produce one [`TraceRow`] per lived
/// month (`0..lived_months`). Pure read over the same accessors scoring uses:
/// per-month flex target via `cashflow_scored().flex_per_month`, per-month net
/// income via `net_income_at_mfn`, realized essential/flex via
/// `collect_withdrawals_by_month`, per-month portfolio balance via
/// `net_worth_at_snapshot` (requires all-month snapshots — set up by the
/// `--trace_csv` runner config), allocation via `allocation_at_month`, and the
/// per-month actual tax payments from `CashflowEvent::TaxPaid` receipts.
pub(super) fn trace_rows_from_view(view: &sim::view::SimView<'_>) -> Vec<TraceRow> {
    use cashflow::schedule::YearMonth;
    use cashflow::view::MfnWindow;

    let cap = scoring::lived_months(view);
    let horizon = view.horizon();
    let start_date = horizon.start_at.date();
    let start_year = start_date.year();
    let start_month0 = start_date.month() as usize - 1; // 0-based

    let window_origin = YearMonth::new(start_year, start_date.month())
        .expect("horizon start year/month form a valid YearMonth");
    // Completed native paths carry observed currency prices only for lived
    // months. Read that same scoring window, rather than valuing post-death
    // scheduled flows and discarding them after extraction.
    let window = MfnWindow::from_origin(window_origin, cap as usize);
    let scored = view.cashflow_scored();
    let flex_targets = scored.flex_per_month(window);
    let essential_targets = scored.essential_per_month(window);
    let income_by_month = scored.net_income_at_mfn(window);
    let withdrawals = view.collect_withdrawals_by_month();

    // Actual cash receipts include later arrears payments and exclude unfunded
    // assessments. Action attribution is only a pre-return funding estimate.
    let mut tax_debit_by_month = vec![0.0_f64; cap as usize];
    let target = horizon.start_at;
    for env in view.log().iter() {
        if env.variant != "CashflowEvent::TaxPaid" || env.occurred_at < target {
            continue;
        }
        let m = env.occurred_at.months_since(target);
        if m >= cap {
            continue;
        }
        if let Ok(cashflow::CashflowEvent::TaxPaid { amount, .. }) = cashflow::codec::decode(env) {
            tax_debit_by_month[m as usize] += amount.to_f64_lossy();
        }
    }

    (0..cap as usize)
        .map(|m| {
            let year = start_year + ((start_month0 + m) / 12) as i32;
            let month = ((start_month0 + m) % 12) as u32 + 1;
            let flex_target = flex_targets.get(m).copied().unwrap_or(0.0);
            let essential_target = essential_targets.get(m).copied().unwrap_or(0.0);
            let (essential_withdrawn, flex_withdrawn, disc_withdrawn) = withdrawals
                .get(m)
                .and_then(|w| w.as_ref())
                .map(|w| {
                    (
                        w.essential.to_f64_lossy(),
                        w.flexible.to_f64_lossy(),
                        w.discretionary.to_f64_lossy(),
                    )
                })
                .unwrap_or((0.0, 0.0, 0.0));
            // Capped iff the realized flex draw fell short of the target (the
            // wealth-elasticity / ceiling bound bit). Small epsilon to avoid
            // f64-noise false positives at the fully-funded equality.
            let flex_capped = u8::from(flex_withdrawn + 1e-6 < flex_target);
            TraceRow {
                month_index: m as u32,
                year,
                month,
                portfolio_balance: view.net_worth_at_snapshot(m as u32),
                income_credited: income_by_month.get(m).copied().unwrap_or(0.0),
                essential_target,
                essential_withdrawn,
                flex_target,
                flex_withdrawn,
                disc_withdrawn,
                flex_capped,
                tax_debit: tax_debit_by_month[m],
                equity_fraction: view.allocation_at_month(m as u32),
            }
        })
        .collect()
}

/// Write the per-path trace rows as CSV. One header, then a `seed` column so
/// multiple paths (multi-seed trial) stay distinguishable in one file. Missing
/// scalars (`portfolio_balance` / `equity_fraction`) emit empty cells.
pub(super) fn write_trace_csv(
    path: &std::path::Path,
    per_path: &[(u64, scoring::PathScore)],
    all_rows: &[Vec<TraceRow>],
) -> anyhow::Result<()> {
    use std::io::Write as _;
    let mut f = std::fs::File::create(path)
        .with_context(|| format!("creating trace CSV {}", path.display()))?;
    writeln!(
        f,
        "seed,month_index,year,month,portfolio_balance,income_credited,\
         essential_target,essential_withdrawn,flex_target,flex_withdrawn,disc_withdrawn,\
         flex_capped,tax_debit,equity_fraction"
    )?;
    for (i, rows) in all_rows.iter().enumerate() {
        let seed = per_path.get(i).map(|(s, _)| *s).unwrap_or(0);
        for r in rows {
            let bal = r
                .portfolio_balance
                .map(|b| b.to_string())
                .unwrap_or_default();
            let eq = r.equity_fraction.map(|e| e.to_string()).unwrap_or_default();
            writeln!(
                f,
                "{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
                seed,
                r.month_index,
                r.year,
                r.month,
                bal,
                r.income_credited,
                r.essential_target,
                r.essential_withdrawn,
                r.flex_target,
                r.flex_withdrawn,
                r.disc_withdrawn,
                r.flex_capped,
                r.tax_debit,
                eq,
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_trace_values_only_lived_months_after_early_household_death() {
        use cashflow::accounting::{AccountingValuation, CashflowValuation};
        use domain::currency::{Currency, USD};
        use domain::id::EventId;
        use domain::time::{Date, TimeRange, Timestamp};
        use events::{Actor, SystemActor};
        use rust_decimal::Decimal;
        use std::collections::BTreeMap;

        crate::opening_trades::tests::with_native_source_fixture(|mut loaded, _, _, _| {
            let log = &mut loaded.compiled.log;
            let (household, member) = log
                .iter()
                .find_map(|event| match plan::codec::household::decode(event).ok()? {
                    plan::HouseholdEvent::Founded {
                        id,
                        founding_member,
                    } => Some((id, founding_member)),
                    _ => None,
                })
                .unwrap();
            log.append(plan::build_event(
                &plan::HouseholdEvent::MemberDeceased {
                    household,
                    member,
                    wealth_at_death: Currency::<USD>::zero(),
                },
                EventId::new(),
                Timestamp::from_date(Date::from_ymd(2026, 12, 1).unwrap()),
                Actor::System(SystemActor::InitialPlanIngest),
            ))
            .unwrap();
            // Scheduled expenses continue in the plan beyond the path's death.
            // There are intentionally no invented December or later prices.
            let price = CashflowValuation::local_cad(
                AccountingValuation::new(Decimal::ONE, Decimal::ONE).unwrap(),
                Decimal::ONE,
            )
            .unwrap();
            let prices = BTreeMap::from([
                (cashflow::YearMonth::new(2026, 10).unwrap(), price),
                (cashflow::YearMonth::new(2026, 11).unwrap(), price),
            ]);
            let portfolio = sim::PortfolioState::new(22000., 1.);
            let market = market::MarketState::empty();
            let mut cashflow = cashflow::CashflowState::empty();
            for (category, dollars) in [
                (cashflow::facet::CategoryFacet::Essential, 100),
                (cashflow::facet::CategoryFacet::Discretionary, 50),
            ] {
                let start = Date::from_ymd(2026, 10, 1).unwrap();
                let event = cashflow::CashflowEvent::RecurringExpenseStarted {
                    id: domain::id::RecurringId::new(),
                    category: "scheduled".into(),
                    payer: member,
                    amount_per_period: Currency::new(Decimal::from(dollars)),
                    period: cashflow::Period::Monthly,
                    start,
                    end: None,
                    facets: cashflow::facet::FacetBag {
                        category,
                        path_dependence: cashflow::facet::PathDependenceFacet::Independent,
                        tax: cashflow::facet::TaxFacet::TaxFree,
                        social_insurance: cashflow::facet::SocialInsuranceFacet::None,
                        currency: cashflow::facet::CurrencyFacet::Usd,
                    },
                    condition: cashflow::Condition::Always,
                };
                cashflow.fold(&cashflow::codec::encode(
                    &event,
                    EventId::new(),
                    Timestamp::from_date(start),
                    Timestamp::from_date(start),
                    Actor::System(SystemActor::InitialPlanIngest),
                ));
            }
            let household = sim::HouseholdSnapshot::from_log(log).unwrap();
            let preferences = preference::PreferenceSnapshot::default();
            let tax = sim::TaxState::default();
            let horizon = TimeRange::new(
                Timestamp::from_date(Date::from_ymd(2026, 10, 1).unwrap()),
                12,
            );
            let view = sim::view::SimView::new(
                log,
                &portfolio,
                &market,
                &cashflow,
                &preferences,
                &household,
                &tax,
                &horizon,
            )
            .with_occurrence_prices(Some(&prices));
            assert_eq!(scoring::lived_months(&view), 2);
            let rows = trace_rows_from_view(&view);
            assert_eq!(rows.len(), 2);
            assert_eq!(
                rows.iter().map(|r| r.month).collect::<Vec<_>>(),
                vec![10, 11]
            );
            assert!(
                rows.iter()
                    .all(|r| r.flex_target == 50. && r.essential_target == 100.)
            );
        });
    }
}
