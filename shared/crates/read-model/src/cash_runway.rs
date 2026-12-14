//! Cash-runway sizing (ADR 0087 / ADR 0115) — the ONE canonical months→USD
//! resolution of the plan's `cash_buffer:` block, shared by `finplan score`
//! (which installs the buffer in the sim) and the read-model advice layer
//! (which reconciles the OPTIMIZE tab's cash lane against the same target).
//! Living here rather than in the score CLI means the tab shows exactly the
//! target the sim enforces — no parallel approximation to drift.

use chrono::Datelike;
use plan_loader::schema::{CashBuffer, CurrencyYaml, Plan, RecurringCashflow};
use rust_decimal::prelude::ToPrimitive;

/// Monthly lifestyle spend in USD numéraire, used to resolve the ADR 0087 cash
/// buffer's `months` sizing to a dollar target. Sums the plan's expense lines
/// active at the evaluation year (absent `start_year` ⇒ always-active),
/// converting any `cad`-tagged line at the path-independent FX anchor
/// (`fx::FX_BASE_LEVEL`, CAD-per-USD — the most-recent calibrated level the
/// historical sampler is anchored on). Buffer sizing is deliberately BLUNT (ADR
/// 0087), so a single anchor rate — not a per-path FX sample — is the correct,
/// deterministic (config-time, path-independent) choice. No evaluation date ⇒ all
/// lines count.
///
/// ADR 0087 amendment: the buffer is sized on months of LIFESTYLE, not the
/// essential floor — so it sums BOTH `expenses.essential` and `expenses.flexible`
/// (the recurring discretionary: luxe, travel) active at the eval year. One-time
/// lumpy goals (gifts, college) live in `goals`/child streams, NOT here, so they
/// are correctly excluded from a monthly-runway figure. Housing lives in the
/// `housing_needs` ladder (ADR 0074), not `expenses`, so its FLOOR (the active
/// phase's base spec) is added separately; a World-B / anchor-load-failure phase
/// contributes 0.
pub fn monthly_lifestyle_usd(plan: &Plan) -> f64 {
    let cad_per_usd = market::historical::fx::FX_BASE_LEVEL
        .to_f64()
        .unwrap_or(1.0);
    let eval_year = plan.evaluation_date.map(|d| d.year());
    // Sum a set of recurring cashflow lines active at the eval year, CAD→USD at the
    // blunt FX anchor. No eval date ⇒ every line counts.
    let sum_active = |lines: &[RecurringCashflow]| -> f64 {
        lines
            .iter()
            .filter(|line| match eval_year {
                Some(y) => line.start_year.unwrap_or(i32::MIN) <= y && y <= line.end_year,
                None => true,
            })
            .map(|line| {
                let monthly = line.amount_per_yr / 12.0;
                match line.currency.unwrap_or_default() {
                    CurrencyYaml::Cad => monthly / cad_per_usd,
                    CurrencyYaml::Usd => monthly,
                }
            })
            .sum()
    };
    sum_active(&plan.expenses.essential)
        + sum_active(&plan.expenses.flexible)
        + housing_floor_monthly_usd(plan, eval_year, cad_per_usd)
}

/// Monthly USD cost of the housing-essential FLOOR active at `eval_year` — the base
/// `spec` (p50 floor, the conditionally-essential tier) of the `housing_needs` phase
/// covering that year, imputed against the embedded home-cost anchor table and
/// converted from CAD. `0.0` when there is no active phase, no rent anchor (World-B),
/// or the anchor table cannot load — buffer sizing degrades gracefully rather than
/// failing a run.
fn housing_floor_monthly_usd(plan: &Plan, eval_year: Option<i32>, cad_per_usd: f64) -> f64 {
    use rust_decimal::prelude::ToPrimitive;
    if plan.housing_needs.is_empty() {
        return 0.0;
    }
    let Some(phase) = plan.housing_needs.iter().find(|p| match eval_year {
        Some(y) => p.start_year.unwrap_or(i32::MIN) <= y && y <= p.end_year,
        None => true,
    }) else {
        return 0.0;
    };
    let Ok(anchors) = home_cost::AnchorTable::embedded() else {
        return 0.0;
    };
    let Ok(pct) = home_cost::Percentile::new(phase.spec.niceness_percentile) else {
        return 0.0;
    };
    // A phase floor always names a type (compile validates it); a type-free
    // spec here means the plan hasn't compiled — degrade to 0 like every
    // other miss in this best-effort sizing path.
    let Some(property_type) = phase.spec.property_type else {
        return 0.0;
    };
    match anchors.rent(
        &phase.spec.neighbourhood,
        property_type,
        phase.spec.beds,
        pct,
    ) {
        Ok(est) => est.mid.amount().to_f64().unwrap_or(0.0) / cad_per_usd,
        Err(_) => 0.0,
    }
}

/// Estimated annual household tax (USD) on the PLANNED income for `tax_year`,
/// computed GROUND-UP via the real dual-filer settlement engine — not a rate
/// heuristic (tax is ground-up-or-nothing). [`per_member_returns_for_year`]
/// materializes the declared salary / self-employment / annuity ordinary income
/// straight from the compiled plan log (it EXCLUDES realized capital gains — those
/// are path-dependent, and are exactly what the buffer exists to avoid
/// force-realizing), assembles the US-joint + per-member-CA returns, and
/// [`settle_year`] runs the actual US + BC/federal CA brackets and the treaty FTC.
/// Empty loss banks / zero carryover ⇒ a clean forward-year liability on the
/// planned income — the lump a self-employed filer must reserve. A plan whose
/// members' dates of birth the engine is not given is refused, and the refusal
/// returned: never a zero tax.
///
/// [`per_member_returns_for_year`]: tax_optimize::per_member_returns_for_year
/// [`settle_year`]: tax_optimize::settle_year
pub fn estimated_annual_tax_usd(
    plan_log: &events::EventLog,
    tax_year: i32,
    horizon_end: domain::time::Date,
) -> Result<f64, tax_optimize::settle::SettleError> {
    use rust_decimal::prelude::ToPrimitive;
    use std::collections::BTreeMap;
    let (us_proj, ca_projs) = tax_optimize::per_member_returns_for_year(
        plan_log,
        tax_year,
        horizon_end,
        std::iter::empty(),
    );
    let ty = tax::TaxYear(tax_year);
    let us_ret = us_proj.return_for_year(ty);
    let ca_rets: BTreeMap<_, _> = ca_projs
        .iter()
        .map(|(m, p)| (*m, p.return_for_year(ty)))
        .collect();
    let mut threader = tax_optimize::YearThreader::new(
        BTreeMap::new(),
        tax::us::loss_carryover::UsCapitalLossCarryover::zero(),
    )
    .with_household(tax_optimize::household_from_log(plan_log)?);
    let settled = threader.settle(
        &us_ret,
        &ca_rets,
        std::collections::BTreeSet::new(),
        tax::us::federal::FilingStatus::MarriedJoint,
    )?;
    Ok(settled.total().amount().to_f64().unwrap_or(0.0))
}

/// The full ADR 0087 monthly burn: lifestyle (essential + flexible + housing
/// floor) PLUS the forward-year planned tax ÷ 12 — the self-employed reserve,
/// computed ground-up on the eval year's declared income (0 when the plan has
/// no evaluation date). This is the figure `months` multiplies into the buffer
/// target, in both the score resolver and the OPTIMIZE cash lane. A planned
/// tax the engine refuses is refused here too.
pub fn monthly_burn_usd(
    plan: &Plan,
    plan_log: &events::EventLog,
) -> Result<f64, tax_optimize::settle::SettleError> {
    let annual_tax_usd = plan
        .evaluation_date
        .and_then(|d| {
            domain::time::Date::from_ymd(d.year(), 12, 31)
                .ok()
                .map(|end| estimated_annual_tax_usd(plan_log, d.year(), end))
        })
        .transpose()?
        .unwrap_or(0.0);
    Ok(monthly_lifestyle_usd(plan) + annual_tax_usd / 12.0)
}

/// Resolve the ADR 0087 cash buffer to a `(USD target, currency)` pair. The plan
/// YAML sizes the buffer in MONTHS of essential spend; `cli_override` (the
/// `--cash_buffer_target` flag, in USD) overrides that magnitude when present, but
/// the currency always comes from the YAML. Errors on a `Cad` buffer: the buffer
/// holds the USD numéraire by design. A CAD buffer would only matter via a
/// currency-matched draw (pay CAD essentials CAD→CAD with no draw-month FX) —
/// i.e. re-creating the FX-hedge mechanism that ADR 0087 / tk fy0eem deprecated,
/// to re-confirm a settled null (the fx-hedge-confound research found USD
/// dominated CAD 8/0; the value was the safe buffer, not the currency). FX on
/// income and expenses is already modeled as frictionless monthly spot at each
/// flow's native rate, so a numéraire buffer is correct. Failing loud beats
/// silently holding a buffer whose currency knob does nothing.
/// `months: 0` (the default) ⇒ target `0` ⇒ no buffer ⇒ byte-identical.
pub fn resolve_cash_buffer(
    cash_buffer: &CashBuffer,
    cli_override: Option<f64>,
    monthly_burn_usd: f64,
) -> anyhow::Result<(f64, domain::currency::CurrencyFacet)> {
    if cash_buffer.currency == CurrencyYaml::Cad {
        anyhow::bail!(
            "CAD cash buffer is intentionally unsupported — the buffer holds the \
             USD numéraire. Liability-currency matching was tested and deprecated \
             (USD dominated CAD 8/0; ADR 0087 / tk fy0eem); FX on income/expenses \
             is modeled as frictionless monthly spot. Use `currency: usd`."
        );
    }
    let target = cli_override.unwrap_or(cash_buffer.months * monthly_burn_usd);
    Ok((target, cash_buffer.currency.to_facet()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The ADR 0087 cash buffer's `months` sizing resolves to a USD target =
    /// `months × monthly essential spend`, summing the plan's essential lines.
    #[test]
    fn cash_buffer_months_resolve_to_usd_target() {
        let yaml = r#"
evaluation_date: 2026-01-01
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential:
    - { name: rent, amount_per_yr: 48000, end_year: 2080 }
    - { name: food, amount_per_yr: 24000, end_year: 2080 }
  flexible: []
cash_buffer:
  months: 6
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        // ($48k + $24k)/yr ÷ 12 = $6k/mo essential.
        let monthly = monthly_lifestyle_usd(&plan);
        assert!(
            (monthly - 6_000.0).abs() < 1e-6,
            "monthly essential = $6k; got {monthly}"
        );
        let (target, currency) =
            resolve_cash_buffer(&plan.cash_buffer, None, monthly).expect("usd buffer resolves");
        // 6 months × $6k = $36k.
        assert!(
            (target - 36_000.0).abs() < 1e-6,
            "6 months × $6k = $36k; got {target}"
        );
        assert_eq!(currency, domain::currency::CurrencyFacet::Usd);
    }

    /// A `cad`-tagged essential line is converted to USD at the FX anchor
    /// (CAD-per-USD ≈ 1.36), so its USD contribution is strictly less than its
    /// CAD face — the buffer target is held in the USD numéraire.
    #[test]
    fn cash_buffer_converts_cad_essential_lines_to_usd() {
        let yaml = r#"
evaluation_date: 2026-01-01
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential:
    - { name: ca_rent, amount_per_yr: 120000, currency: cad, end_year: 2080 }
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        let monthly = monthly_lifestyle_usd(&plan);
        // $120k CAD/yr ÷ 12 = $10k CAD/mo, then ÷ (CAD per USD > 1) → < $10k USD.
        assert!(
            monthly > 0.0 && monthly < 10_000.0,
            "CAD essential converts to fewer USD than its CAD face; got {monthly}"
        );
    }

    /// The CLI `--cash_buffer_target` flag overrides the YAML-derived magnitude
    /// (currency still from the YAML).
    #[test]
    fn cli_cash_buffer_target_overrides_yaml_months() {
        let cb = CashBuffer {
            months: 6.0,
            currency: CurrencyYaml::Usd,
        };
        let (target, _) =
            resolve_cash_buffer(&cb, Some(250_000.0), 6_000.0).expect("override resolves");
        assert_eq!(target, 250_000.0, "CLI flag overrides months×essential");
    }

    /// A `cad` cash buffer errors loudly: the buffer holds the USD numéraire by
    /// design (liability-currency matching tested + deprecated, ADR 0087 /
    /// fy0eem) rather than silently holding a buffer whose currency knob is inert.
    #[test]
    fn cad_cash_buffer_errors_intentionally_unsupported() {
        let cb = CashBuffer {
            months: 6.0,
            currency: CurrencyYaml::Cad,
        };
        let err = resolve_cash_buffer(&cb, None, 6_000.0).expect_err("CAD buffer must error");
        assert!(
            err.to_string().contains("intentionally unsupported"),
            "error explains CAD buffer is deliberately unsupported; got {err}"
        );
    }
}
