//! Materialized plan data for `finplan plan-view` (ADR 0077).
//!
//! Expands children and housing goal tiers, itemizes essential expenses, and
//! reports the flex-goal priority ladder and uncertainty facets as JSON. This
//! crate reads compiled plan artifacts.

use anyhow::Context;
use cashflow::{CashflowState, CashflowView, CategoryFacet, CurrencyFacet, MfnWindow, YearMonth};
use domain::id::EventId;
use plan_loader::schema::{
    AccountTypeYaml, CadenceYaml, CashBuffer, CurrencyYaml, HousingNeedPhase, Plan,
    RecurringCashflow, SexYaml, TaxMode, UncertaintyFacet,
};
use plan_loader::{account_allocation, buy_rung_display_catalogue, load_for_scoring};
use serde::Serialize;
use sim::horizon::horizon_from_log;
use std::collections::HashMap;
use std::path::Path;

pub mod cash_runway;

/// The full materialized plan read-model. The shared reporting loader returns
/// the compiled goal ladder and matching materialized schema, including housing
/// expense lines, uncertainty, cash buffer and tax assumptions.
#[derive(Serialize)]
pub struct PlanView {
    /// The strategy label passed by the caller (run context, not plan data).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) strategy: Option<String>,
    pub(crate) cash_buffer: CashBufferView,
    /// Tax mode the plan declares: `off` | `proportional` | `tax-aware`.
    pub(crate) tax: String,
    pub(crate) horizon_months: u32,
    /// The household's recurring income streams (what funds the floor + goals) —
    /// each earner's salary, annuities, etc., with the same real-growth
    /// assumption the expenses carry. The retirement `end_year` is the scalar
    /// uncertainty fork.
    pub(crate) income: Vec<IncomeView>,
    /// The household's children cohort (ADR 0100), driving the by-kid view.
    pub(crate) children: ChildrenView,
    pub(crate) essentials: EssentialsView,
    /// The flex goals in priority order (lower priority = funded first),
    /// as a tree: stepped rungs of one pursuit that share a `group` and sit
    /// contiguously in priority collapse into one interior `group` node (college
    /// away+US, the housing rent+buy rungs, child-gift base+stretch); every
    /// other goal is a `goal` leaf. The ordering is still strict priority —
    /// a group node simply occupies its contiguous priority band.
    pub(crate) ladder: Vec<LadderNode>,
    /// The `uncertainty:` facets — the unresolved household decisions (ADR
    /// 0099). Empty if the plan declares none.
    pub(crate) uncertainty: Vec<FacetView>,
    /// The household's investment/cash accounts — the starting portfolio the sim
    /// ingests (`accounts:` block). Balances are real USD at the evaluation date;
    /// each carries its equity / bond / cash split. Empty when the plan uses a
    /// synthetic `initial_wealth:` instead of a per-account roster.
    pub(crate) accounts: Vec<AccountView>,
}

/// One investment/cash account from the `accounts:` block (ADR 0107). Balances are real USD at the plan's evaluation date
/// (the USD numéraire). The `{equity,bond,cash}_usd` split is the same one the
/// sim seeds — holdings classified by [`AssetClass::classify_symbol`] (bond ETFs
/// like BSV → bond), the account's `equity_fraction`/per-type default, or, for a
/// cash-type account, the whole balance as cash; broker `EndingCash` on a
/// lots-backed account is counted as cash. `balance_usd` is their sum.
#[derive(Serialize)]
pub(crate) struct AccountView {
    /// Display name (e.g. "IBKR Taxable").
    pub(crate) name: String,
    /// Owner member name as authored (`member_a` | `member_b`).
    pub(crate) owner: String,
    /// Human account-type label ("Taxable", "457(b)", "Roth IRA", …).
    pub(crate) account_type: String,
    /// Shared Plan funding boundary; false does not assert permanent inaccessibility.
    pub(crate) unrestricted_funding: bool,
    /// Total market-value balance in real USD (`equity + bond + cash`).
    pub(crate) balance_usd: f64,
    /// Equity market value (risky sleeve) in real USD.
    pub(crate) equity_usd: f64,
    /// Bond / fixed-income market value (safe sleeve) in real USD.
    pub(crate) bond_usd: f64,
    /// Cash market value in real USD — cash-type accounts and broker `EndingCash`.
    pub(crate) cash_usd: f64,
    /// `true` when the composition comes from a lots file (IBKR Taxable) rather
    /// than an explicit or default scalar.
    pub(crate) lot_backed: bool,
    /// Canonical native classification, available only for reported lots.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) security_classes: Option<std::collections::BTreeMap<String, String>>,
    /// The account's native currency ("usd" | "cad"). `balance_usd` above is the
    /// numéraire figure the plan math uses; `currency` + `native_balance` are
    /// display-only so the viewer can show the figure on the user's statement.
    pub(crate) currency: String,
    /// This account's balance in its native `currency`, when that isn't USD —
    /// the figure on the user's statement (e.g. 12_345.67 CAD). `None` for USD
    /// accounts (use `balance_usd`). Display-only; never read by the sim.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) native_balance: Option<f64>,
}

/// One node of the priority ladder: either a standalone goal leaf or a group of
/// stepped rungs. Tagged by `kind` (`goal` | `group`); a `goal` node flattens
/// the [`GoalView`] fields alongside `kind`.
#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(crate) enum LadderNode {
    // Boxed: a `GoalView` is now much larger than a `GroupNode`, and an unboxed
    // variant blows up the enum size (clippy::large_enum_variant). `Box` is
    // transparent to serde + ts-rs, so the wire format is unchanged.
    Goal(Box<GoalView>),
    Group(GroupNode),
}

/// An interior tree node: the contiguous stepped rungs of one pursuit. The
/// children stay individual goals (funded in priority order); the node
/// only names the relationship and the priority band it spans.
#[derive(Serialize)]
pub(crate) struct GroupNode {
    /// The shared `group` label (e.g. `college`, `housing_family`, `child_gift`).
    pub(crate) group: String,
    /// Lowest / highest priority among the rungs — the band this node occupies.
    /// Because the children are adjacent in the priority-sorted ladder, no other
    /// goal falls between them.
    pub(crate) priority_low: u32,
    pub(crate) priority_high: u32,
    /// The rungs, in priority order, each with its own native unit.
    pub(crate) children: Vec<GoalView>,
}

/// The household's children cohort (ADR 0100). The plan models a fixed, ordered
/// cohort; each child is one instance of the same dependent-phase template
/// (baby → toddler → school → college → gift), shifted by birth year. The
/// number of children is itself a candidate uncertainty fork (`children.cohort`),
/// surfaced via `count_is_fork`.
#[derive(Serialize)]
pub(crate) struct ChildrenView {
    /// The modeled children, in birth order (1-based `child{i}` naming).
    pub(crate) modeled: Vec<CohortChildView>,
    /// `true` if an `uncertainty:` facet varies `children.cohort` — i.e. the
    /// count is a declared fork.
    /// `false` ⇒ the cohort is fixed at the modeled count.
    pub(crate) count_is_fork: bool,
    /// `[min, max]` family size the plan's uncertainty spans — the range over the
    /// base cohort + the `family_size` facet's alternative cohorts. `None` when
    /// the count is fixed (`count_is_fork` false).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) count_range: Option<[u32; 2]>,
}

/// One modeled child: the per-child facts the template can't supply.
#[derive(Serialize)]
pub(crate) struct CohortChildView {
    /// The materializer's 1-based name (`child1`, `child2`, …) — the claimant
    /// key the by-kid view joins essentials and flex lines on.
    pub(crate) name: String,
    pub(crate) birth_year: i32,
    /// `male` | `female`.
    pub(crate) sex: String,
}

/// One recurring income stream (an earner's salary, an annuity, …).
#[derive(Serialize)]
pub(crate) struct IncomeView {
    /// The stream's config name (`member_a_salary`, `annuity_fidelity`).
    pub(crate) name: String,
    /// Display label (prettified name).
    pub(crate) label: String,
    /// The earning member, if attributed (`member_a` / `member_b`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) earner: Option<String>,
    /// Year-1 gross annual amount, native currency (pre-growth).
    pub(crate) amount_per_yr: f64,
    /// `usd` | `cad`.
    pub(crate) currency: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) start_year: Option<i32>,
    /// Last year the stream pays — for a salary, the retirement year (the scalar
    /// `*_retirement` uncertainty fork's target).
    pub(crate) end_year: i32,
    /// Assumed real (above-inflation) annual growth rate.
    pub(crate) real_growth_rate: f64,
}

/// The modeling assumptions behind one line item — the inputs that live in the
/// plan but don't show on the rung itself (real growth, base amount, currency).
/// Surfaced in a tooltip so the rung stays clean. For a rung that aggregates
/// several streams (a flex goal binding multiple lines), `amount_per_yr` is the
/// sum and `growth_varies` flags a non-uniform real-growth assumption.
#[derive(Serialize, Clone)]
pub(crate) struct Assumptions {
    /// Real (above-inflation) annual growth rate.
    pub(crate) real_growth_rate: f64,
    /// Base (year-1) annual amount, native currency.
    pub(crate) amount_per_yr: f64,
    /// `usd` | `cad`.
    pub(crate) currency: String,
    /// True when the rung aggregates streams with different growth rates (the
    /// shown rate is representative; the amount is the sum).
    pub(crate) growth_varies: bool,
}

/// Cash-buffer sleeve sizing (ADR 0087), as declared on the plan.
#[derive(Serialize)]
pub(crate) struct CashBufferView {
    pub(crate) months: f64,
    /// `usd` | `cad`.
    pub(crate) currency: String,
}

/// A plan-time expense aggregate split by NATIVE currency (no FX conversion —
/// the read-model is a static read with no sampled path, like describe-plan).
#[derive(Serialize)]
pub(crate) struct CurrencyTotals {
    pub(crate) usd: f64,
    pub(crate) cad: f64,
}

#[derive(Serialize)]
pub(crate) struct EssentialsView {
    /// Total essential spend over the horizon (the admissibility floor), real,
    /// native currency. The housing-floor rent stream is one of these lines.
    pub(crate) total_real: CurrencyTotals,
    /// The CURRENT monthly essential run-rate — the sum of essential flows
    /// active in the first horizon month, excluding one-offs and before
    /// opening-day proration. The intuitive "what the floor costs
    /// per month today" headline (people think monthly, not horizon-total).
    pub(crate) monthly_now: CurrencyTotals,
    /// The floor broken down by expense category (housing-floor rent, living,
    /// healthcare, the materialized child-essential streams, …), largest first
    /// by horizon total. The category totals reconcile to `total_real` (any
    /// essential flow whose source stream can't be categorized lands in an
    /// `other` bucket).
    pub(crate) by_category: Vec<EssentialCategory>,
}

/// One essential expense category's floor cost.
#[derive(Serialize)]
pub(crate) struct EssentialCategory {
    /// The stream category label (e.g. `housing_family`, `living_expenses`,
    /// `child1_healthcare`), read off the source `RecurringExpenseStarted` event.
    pub(crate) category: String,
    /// Human display name authored on the stream (ADR 0101 self-describing
    /// primitives) — e.g. `"groceries"`. `None` ⇒ the viewer humanizes `category`.
    /// Market housing uses `housing` (the spec); a known lease has its own label.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) label: Option<String>,
    /// The claimant this category is attributed to, if it is a per-child stream
    /// (`child1`, `child2`, …, from the `child{N}_` prefix the parametric-cohort
    /// materializer stamps). `None` for shared/household categories. Drives the
    /// by-kid view.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) claimant: Option<String>,
    /// Horizon total, real, native currency.
    pub(crate) total_real: CurrencyTotals,
    /// Average monthly cost WHILE the category is active (total ÷ active months),
    /// so a phase-limited stream (baby care, college) reports the monthly bite it
    /// actually carries during its window, not diluted across the whole horizon.
    pub(crate) monthly_real: CurrencyTotals,
    /// First / last calendar year this category is active (from the source
    /// streams' dates, open ends capped at the horizon). Drives the life-phase
    /// bundling — items grouped by WHEN they happen, so a flex upgrade sits with
    /// the floor it is concurrent with. `None` if no dated stream resolved.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) start_year: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) end_year: Option<i32>,
    /// Modeling assumptions (real growth, base amount) for the underlying stream,
    /// for the tooltip. For a per-stream essential it's the stream's growth +
    /// base; for a housing-floor rent it's synthesized (flat real — the rent is
    /// emitted as a constant-real stream, no growth events). `None` only for the
    /// `other` reconciliation bucket.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) assumptions: Option<Assumptions>,
    /// The category's display cadence, authored on the source stream (ADR 0101).
    /// Drives `/mo` vs `/yr`: a lumpy annual reserve (vehicle replacement, the
    /// cross-border accounting bill) reads `/yr`, not as a misleading monthly
    /// run-rate. `None` ⇒ the viewer's monthly default. Scoring never reads it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) cadence: Option<CadenceView>,
    /// For a housing-floor category (`housing_<phase>`), the spec of the floor
    /// home — its neighbourhood + type + quality percentile — so the rung can be
    /// named concretely ("Burnaby condo") instead of generically ("family home").
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) housing: Option<HousingSpecView>,
}

/// The spec of a housing-floor home (the genuinely-acceptable minimum for a
/// phase), for naming the floor rung concretely.
#[derive(Serialize)]
pub(crate) struct HousingSpecView {
    /// Neighbourhood key (`burnaby`, `mount_pleasant`, `riley_park`).
    pub(crate) neighbourhood: String,
    /// `detached` | `townhouse` | `condo`.
    pub(crate) property_type: String,
    /// Quality percentile within the neighbourhood×type distribution (1–99).
    pub(crate) niceness_percentile: u16,
}

/// One materialized flex goal row (a leaf, or a child of a group node).
#[derive(Serialize, Clone)]
pub(crate) struct GoalView {
    pub(crate) id: String,
    pub(crate) priority: u32,
    /// The materialized flexible cashflow lines this goal funds (per-child
    /// expanded). Empty for the ownership goal, which binds no line.
    /// Rental grades list cumulative prerequisites shared with other grades;
    /// these goal costs are not additive household spending.
    pub(crate) lines: Vec<String>,
    /// The goal's affinity group label (`GoalSpec.group`), if any. Redundant
    /// with the enclosing group node but kept so a flattened consumer can still
    /// recover the grouping.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) group: Option<String>,
    /// First / last calendar year this goal is active: the span of its bound
    /// flexible lines. Drives life-phase bundling (a goal sits in the phase
    /// it's concurrent with). `None` if unresolved or the goal binds no line.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) start_year: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) end_year: Option<i32>,
    /// Modeling assumptions for this goal's bound stream(s) (real growth, summed
    /// base amount), for the tooltip. `None` for a goal that binds no flexible
    /// line (the ownership goal).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) assumptions: Option<Assumptions>,
    /// The goal's bound lines, itemized: each distinct stream-type (per-child
    /// duplicates collapsed) with its per-instance base amount, currency, and the
    /// number of claimants. Lets the viewer show what a bundled goal actually
    /// funds ("baby premium $25k/yr ×2 + toddler premium $25k/yr ×2") instead of
    /// just an opaque total. Empty for a goal that binds no line.
    pub(crate) components: Vec<GoalComponent>,
    /// Human display name authored on the goal (ADR 0101). `None` ⇒ viewer
    /// humanizes `id`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) label: Option<String>,
    /// Plain-language gloss of what the goal funds — the prose that used to live in
    /// a YAML comment, now self-describing data. `None` ⇒ no tooltip note.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) description: Option<String>,
    /// The goal's display cadence, DERIVED from its bound streams (the common
    /// cadence of its components). Drives `/mo` vs `/yr` vs `once`. `None` for a
    /// goal with no stream or a cadence-less mix.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) cadence: Option<CadenceView>,
    /// The purchase price (CAD, snapshot mid) behind a per-rung ownership goal
    /// (ADR 0118) — each buy rung is its own goal row, and this is what that
    /// rung's home costs. `None` for every non-ownership goal.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) buy_price_cad: Option<f64>,
    /// The grade's rent side (CAD/month): the full lease cost of the home this
    /// grade names — NOT the premium over the phase floor (the goal's cost
    /// figure carries that). `None` for every non-grade goal.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) rent_month_cad: Option<f64>,
}

/// One itemized component of a goal — a single flexible stream-type, with the
/// per-child copies folded into a `count`. `amount_per_yr` is one instance's base
/// (a kid's $25k nanny premium); the funded total is `amount_per_yr * count`.
#[derive(Serialize, Clone)]
pub(crate) struct GoalComponent {
    /// The stream name with any `child{N}_` prefix stripped (e.g. `baby_premium`,
    /// `family_trip_intl_a`).
    pub(crate) stream: String,
    /// Human display name authored on the stream (ADR 0101). `None` ⇒ the viewer
    /// humanizes `stream`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) label: Option<String>,
    /// One instance's annual base amount (NOT multiplied by `count`).
    pub(crate) amount_per_yr: f64,
    pub(crate) currency: String,
    /// This component's cost cadence (`/mo`, `/yr`, `once`), authored on the stream.
    pub(crate) cadence: CadenceView,
    /// `true` when these lines carried a `child{N}_` prefix — a per-child cost, so
    /// the viewer reads "· per child" (count-agnostic, honoring the 1–3 fork)
    /// rather than a hard "×2".
    pub(crate) per_child: bool,
    /// How many bound lines share this stream-type (e.g. 2 for a two-kid cohort).
    pub(crate) count: u32,
}

/// Serialize-able mirror of [`CadenceYaml`] (Deserialize-only). How a cost recurs;
/// drives the displayed unit. `Monthly` is the absent-cadence default.
#[derive(Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(crate) enum CadenceView {
    Monthly,
    Annual,
    OneShot,
}

impl From<CadenceYaml> for CadenceView {
    fn from(c: CadenceYaml) -> Self {
        match c {
            CadenceYaml::Monthly => CadenceView::Monthly,
            CadenceYaml::Annual => CadenceView::Annual,
            CadenceYaml::OneShot => CadenceView::OneShot,
        }
    }
}

/// One unresolved decision (an `uncertainty:` facet, ADR 0099) rendered as a
/// fork: the value the plan currently plans for (`base`) vs the alternatives.
#[derive(Serialize)]
pub(crate) struct FacetView {
    pub(crate) facet: String,
    /// What the facet varies, as `income.field` (scalar) or `children.<field>`
    /// (structural), for display.
    pub(crate) target: String,
    /// The current planned value. For a scalar facet, the target field's value
    /// (e.g. the retirement year). For the structural `family_size` facet, the
    /// planned child COUNT (the base cohort length), so the fork reads as a count.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) base: Option<serde_json::Value>,
    /// The non-base values the facet may take — alternative scalars, or (for
    /// `family_size`) the alternative child counts.
    pub(crate) alternatives: Vec<serde_json::Value>,
    /// A display unit for the values (e.g. `children` for `family_size`), or
    /// `None` when the value is self-describing (a year).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) unit: Option<String>,
}

fn tax_label(t: TaxMode) -> &'static str {
    match t {
        TaxMode::Off => "off",
        TaxMode::Proportional => "proportional",
        TaxMode::TaxAware => "tax-aware",
    }
}

fn currency_label(c: CurrencyYaml) -> &'static str {
    match c {
        CurrencyYaml::Usd => "usd",
        CurrencyYaml::Cad => "cad",
    }
}

fn sex_label(s: SexYaml) -> &'static str {
    match s {
        SexYaml::Male => "male",
        SexYaml::Female => "female",
    }
}

/// Index every expense stream (essential + flexible) by its config name — the
/// join key for attaching modeling assumptions, since the event `category` is
/// the stream name (`compile.rs`) and a goal's bound `lines` are stream names.
fn stream_index(schema: &Plan) -> HashMap<&str, &RecurringCashflow> {
    schema
        .expenses
        .essential
        .iter()
        .chain(schema.expenses.flexible.iter())
        .map(|c| (c.name.as_str(), c))
        .collect()
}

/// Index each housing phase's floor spec by its compiled category name
/// (`housing_<phase>`), so a housing-floor essential can be named concretely and
/// carry the (flat-real) rent assumption.
fn housing_index(schema: &Plan) -> HashMap<String, &HousingNeedPhase> {
    schema
        .housing_needs
        .iter()
        .map(|p| (format!("housing_{}", p.phase), p))
        .collect()
}

/// Assumptions for a single stream.
fn stream_assumptions(cf: &RecurringCashflow) -> Assumptions {
    Assumptions {
        real_growth_rate: cf.real_growth_rate,
        amount_per_yr: cf.amount_per_yr,
        currency: currency_label(cf.currency.unwrap_or(CurrencyYaml::Usd)).to_string(),
        growth_varies: false,
    }
}

/// Aggregate assumptions for a goal's bound lines: summed base amount, the
/// representative (first) real-growth rate, and a flag if the rates differ.
/// `None` if no line resolves to a stream (the ownership goal binds none).
fn goal_assumptions(
    lines: &[String],
    streams: &HashMap<&str, &RecurringCashflow>,
) -> Option<Assumptions> {
    let cfs: Vec<&RecurringCashflow> = lines
        .iter()
        .filter_map(|l| streams.get(l.as_str()).copied())
        .collect();
    let first = cfs.first()?;
    let amount_per_yr = cfs.iter().map(|c| c.amount_per_yr).sum();
    let rate = first.real_growth_rate;
    let growth_varies = cfs
        .iter()
        .any(|c| (c.real_growth_rate - rate).abs() > 1e-12);
    Some(Assumptions {
        real_growth_rate: rate,
        amount_per_yr,
        currency: currency_label(first.currency.unwrap_or(CurrencyYaml::Usd)).to_string(),
        growth_varies,
    })
}

/// Strip a leading `child{N}_` cohort prefix from a materialized line name, so
/// `child1_baby_premium` and `child2_baby_premium` collapse to `baby_premium`.
/// Non-child lines (e.g. `luxe_essentials`) pass through unchanged.
fn strip_child_prefix(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("child") {
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        if digits > 0 && rest.as_bytes().get(digits) == Some(&b'_') {
            return &rest[digits + 1..];
        }
    }
    name
}

/// Itemize a goal's bound lines: collapse per-child duplicates of each stream-type
/// into a single [`GoalComponent`] carrying one instance's amount + a `count`, in
/// first-seen order. Lines that don't resolve to a stream are skipped (mirrors
/// [`goal_assumptions`]); STATE-scored goals bind none, yielding an empty vec.
fn goal_components(
    lines: &[String],
    streams: &HashMap<&str, &RecurringCashflow>,
) -> Vec<GoalComponent> {
    let mut order: Vec<String> = Vec::new();
    let mut by: HashMap<String, GoalComponent> = HashMap::new();
    for l in lines {
        let Some(cf) = streams.get(l.as_str()).copied() else {
            continue;
        };
        let key = strip_child_prefix(l).to_string();
        let per_child = key != *l; // the prefix was stripped ⇒ a per-child line
        by.entry(key.clone())
            .or_insert_with(|| {
                order.push(key.clone());
                GoalComponent {
                    stream: key.clone(),
                    label: cf.label.clone(),
                    amount_per_yr: cf.amount_per_yr,
                    currency: currency_label(cf.currency.unwrap_or(CurrencyYaml::Usd)).to_string(),
                    cadence: cf.cadence.unwrap_or(CadenceYaml::Monthly).into(),
                    per_child,
                    count: 0,
                }
            })
            .count += 1;
    }
    order.into_iter().map(|k| by.remove(&k).unwrap()).collect()
}

/// The household's recurring income streams, in declaration order.
fn income_views(schema: &Plan) -> Vec<IncomeView> {
    schema
        .income
        .iter()
        .map(|c| IncomeView {
            name: c.name.clone(),
            label: c.name.replace('_', " "),
            earner: c.member.clone(),
            amount_per_yr: c.amount_per_yr,
            currency: currency_label(c.currency.unwrap_or(CurrencyYaml::Usd)).to_string(),
            start_year: c.start_year,
            end_year: c.end_year,
            real_growth_rate: c.real_growth_rate,
        })
        .collect()
}

/// Build the children cohort view from the plan schema. The parametric
/// `children:` block is consumed during load (the materializer expands it into
/// household members + `descendants:` membership and sets the block to `None`),
/// so the surviving source of truth is the materialized `child{N}` members —
/// named 1-based in cohort/birth order, each carrying its birth year + sex. We
/// read those (sorted by the numeric suffix) so the cohort the viewer shows is
/// exactly the set the `child{N}_` stream claimants join against. At load depth
/// 0 the only `child{N}` members are the cohort (hypothetical grandkids
/// materialize only at `--descendant_depth ≥ 1`). `count_is_fork` is true iff
/// some `uncertainty:` facet varies `children.cohort`.
fn children_view(schema: &Plan) -> ChildrenView {
    let mut modeled: Vec<(u32, CohortChildView)> = schema
        .members
        .iter()
        .filter_map(|m| {
            let n: u32 = m.name.strip_prefix("child")?.parse().ok()?;
            Some((
                n,
                CohortChildView {
                    name: m.name.clone(),
                    birth_year: m.birth_year,
                    sex: sex_label(m.sex).to_string(),
                },
            ))
        })
        .collect();
    modeled.sort_by_key(|(n, _)| *n);
    let modeled: Vec<CohortChildView> = modeled.into_iter().map(|(_, c)| c).collect();
    let count_is_fork = schema
        .uncertainty
        .iter()
        .any(|f| f.target.children.is_some());
    // The family-size range spans the base cohort + every alternative cohort the
    // `family_size` facet declares (each alternative is a cohort sequence; its
    // length is that branch's child count).
    let count_range = if count_is_fork {
        let counts = std::iter::once(modeled.len()).chain(
            schema
                .uncertainty
                .iter()
                .filter(|f| f.target.children.is_some())
                .flat_map(|f| f.alternatives.iter())
                .filter_map(|v| v.as_sequence().map(|s| s.len())),
        );
        let (mut lo, mut hi) = (usize::MAX, usize::MIN);
        for c in counts {
            lo = lo.min(c);
            hi = hi.max(c);
        }
        Some([lo as u32, hi as u32])
    } else {
        None
    };
    ChildrenView {
        modeled,
        count_is_fork,
        count_range,
    }
}

impl From<CashBuffer> for CashBufferView {
    fn from(b: CashBuffer) -> Self {
        CashBufferView {
            months: b.months,
            currency: currency_label(b.currency).to_string(),
        }
    }
}

/// Resolve a scalar facet's base value (the currently-planned value) off the
/// target income line's field. Only `end_year` is a live target today; an
/// unknown field or missing line resolves to `None` (rendered as no base).
fn resolve_base(plan: &Plan, facet: &UncertaintyFacet) -> Option<serde_json::Value> {
    let income_name = facet.target.income.as_deref()?;
    let field = facet.target.field.as_deref()?;
    let line = plan.income.iter().find(|c| c.name == income_name)?;
    match field {
        "end_year" => Some(serde_json::json!(line.end_year)),
        "start_year" => line.start_year.map(|y| serde_json::json!(y)),
        _ => None,
    }
}

/// Render one uncertainty facet for the viewer. A scalar facet shows the target
/// field's planned value vs its alternatives (years). The structural
/// `family_size` facet shows child COUNTS — the planned count vs the alternative
/// cohorts' lengths — with a `children` unit, so it reads as a count fork rather
/// than an opaque cohort list.
fn facet_view(plan: &Plan, f: &UncertaintyFacet, planned_children: usize) -> FacetView {
    if f.target.children.is_some() {
        return FacetView {
            facet: f.facet.clone(),
            target: target_label(f),
            base: Some(serde_json::json!(planned_children)),
            alternatives: f
                .alternatives
                .iter()
                .map(|v| serde_json::json!(v.as_sequence().map(|s| s.len()).unwrap_or(0)))
                .collect(),
            unit: Some("children".to_string()),
        };
    }
    FacetView {
        facet: f.facet.clone(),
        target: target_label(f),
        base: resolve_base(plan, f),
        alternatives: f
            .alternatives
            .iter()
            .map(|v| serde_json::to_value(v).unwrap_or(serde_json::Value::Null))
            .collect(),
        unit: None,
    }
}

/// Render a facet's target as a dotted display string.
fn target_label(facet: &UncertaintyFacet) -> String {
    let t = &facet.target;
    if let (Some(income), Some(field)) = (t.income.as_deref(), t.field.as_deref()) {
        format!("{income}.{field}")
    } else if let Some(children) = t.children.as_deref() {
        format!("children.{children}")
    } else {
        facet.facet.clone()
    }
}

/// Build the materialized Plan Viewer read-model for a plan YAML.
///
/// Two loads of the same plan: the compiled plan for the
/// materialized goal ladder (housing desugared, children expanded), and the
/// schema for the plan-level layers `CompiledPlan` does not retain. `strategy`
/// is the run-context label; it is not part of the plan.
/// Materialize the Plan Viewer read-model for `plan_path`.
pub fn build_plan_view(plan_path: &Path, strategy: Option<String>) -> anyhow::Result<PlanView> {
    let loaded = load_for_scoring(plan_path, plan_path.parent(), None, 0, None)
        .with_context(|| format!("loading plan {}", plan_path.display()))?;
    let compiled = loaded.compiled;
    let schema = loaded.authored;

    // Essentials aggregate over the horizon, split by native currency — the
    // same static, no-FX read describe-plan performs.
    let plan_log = &compiled.log;
    let horizon = horizon_from_log(plan_log);
    let horizon_months = horizon.len_months;
    let cashflow = CashflowState::from_log(plan_log);
    let view = CashflowView::new(&cashflow);
    let start_date = horizon.start_at.date();
    let window_origin = YearMonth::new(start_date.year(), start_date.month()).unwrap();
    let window = MfnWindow::from_origin(window_origin, horizon_months as usize);
    // `+ 0.0` normalizes a `-0.0` sum (an empty/all-zero currency leg) to `0.0`
    // so the JSON read-model never carries a stray negative zero.
    let essentials_usd: f64 = view
        .sum_by_mfn(window, |f| {
            f.is_essential() && f.facets.currency == CurrencyFacet::Usd
        })
        .iter()
        .sum::<f64>()
        + 0.0;
    let essentials_cad: f64 = view
        .sum_by_mfn(window, |f| {
            f.is_essential() && f.facets.currency == CurrencyFacet::Cad
        })
        .iter()
        .sum::<f64>()
        + 0.0;

    // The opening month's remaining cash is prorated; a monthly run-rate is not.
    let opening_fraction = if schema.opening_tax_year.is_some() {
        cashflow::event::remaining_month_fraction(start_date)
    } else {
        1.0
    };
    let monthly_now = recurring_essential_run_rate(plan_log, &view, window, opening_fraction);

    // Per-stream active year-spans (for life-phase bundling), open ends capped
    // at the horizon's last year.
    let horizon_end_year = start_date.year() + (horizon_months as i32) / 12;
    let windows = stream_windows(plan_log, horizon_end_year);

    let streams = stream_index(&schema);
    let housing = housing_index(&schema);
    let by_category = essential_breakdown(plan_log, &view, window, &windows, &streams, &housing);

    // Priced buy-ladder rungs per housing phase (ADR 0117) — a display-only
    // vendor-snapshot read, keyed by phase, for the grade goals' prices.
    let rung_catalogue = buy_rung_display_catalogue(&schema)
        .with_context(|| "pricing buy-ladder rungs for display")?;

    // The compiled goal list is already priority-sorted; map it to GoalViews,
    // then fold contiguous same-group runs into group nodes. The ownership
    // goal binds no flexible line.
    let goals: Vec<GoalView> = compiled
        .goals
        .iter()
        .map(|g| {
            // A housing goal's cost describes the cumulative rental target,
            // matching its score. The incremental expense binding is only the
            // cash partition; it cannot describe a higher grade on its own.
            let lines: Vec<String> = match &g.rent_grade {
                Some(rent) => rent.cumulative_lines.clone(),
                None => g
                    .binds
                    .iter()
                    .flat_map(|b| b.lines.iter().cloned())
                    .collect(),
            };
            // Active span: the union of the bound flexible lines' spans.
            let (start_year, end_year) = span_over_lines(&lines, &windows);
            let assumptions = goal_assumptions(&lines, &streams);
            let components = goal_components(&lines, &streams);
            // Goal cadence is DERIVED, not authored: the shared cadence of its
            // components (None if they disagree or the goal binds no stream).
            let cadence = components
                .first()
                .map(|c| c.cadence)
                .filter(|c0| components.iter().all(|c| c.cadence == *c0));
            // Grade-goal buy price (ADR 0119): parse the mechanical
            // `{phase}_grade_r{n}` id and read grade n's buy-side snapshot
            // price off the phase's catalogue. The `{phase}_own` tenure goal
            // spans every rung, so it carries no single price.
            let grade_entry = g.id.rsplit_once("_grade_r").and_then(|(phase, n)| {
                let rung: usize = n.parse().ok()?;
                rung_catalogue.get(phase)?.get(rung.checked_sub(1)?)
            });
            let buy_price_cad = grade_entry.map(|e| e.price_cad);
            let rent_month_cad = grade_entry.map(|e| e.rent_month_cad);
            GoalView {
                id: g.id.clone(),
                priority: g.priority,
                lines,
                group: g.group.clone(),
                start_year,
                end_year,
                assumptions,
                components,
                label: g.label.clone(),
                description: g.description.clone(),
                cadence,
                buy_price_cad,
                rent_month_cad,
            }
        })
        .collect();

    let ladder = build_ladder(goals);

    // The starting portfolio: project the raw `accounts:` roster, resolving each
    // account's equity / bond / cash split the same way `compile` seeds it (shared
    // `account_allocation`), so the viewer matches the sim. `lots_file` paths are
    // resolved relative to the plan directory. Empty when the plan uses a synthetic
    // `initial_wealth:` instead.
    let plan_dir = plan_path.parent();
    let mut accounts: Vec<AccountView> = Vec::new();
    // The typed account type, index-aligned with `accounts` — kept so the
    // rebalance solve (below) can rank each account by its tax treatment.
    for a in schema.accounts.iter().flatten() {
        let alloc = account_allocation(a, plan_dir)
            .with_context(|| format!("allocating account {}", a.name))?;
        accounts.push(AccountView {
            name: a.name.clone(),
            owner: a.owner_names().join(" & "),
            account_type: account_type_label(a.account_type).to_string(),
            unrestricted_funding: domain::AccountType::from(a.account_type)
                .is_unrestricted_funding(),
            balance_usd: alloc.total_usd() + 0.0,
            equity_usd: alloc.equity_usd + 0.0,
            bond_usd: alloc.bond_usd + 0.0,
            cash_usd: alloc.cash_usd + 0.0,
            lot_backed: a.lots_file.is_some(),
            security_classes: if a.lots_file.is_some() {
                Some(plan_loader::compile::account_security_classes(a, plan_dir)?)
            } else {
                None
            },
            currency: currency_label(a.currency).to_string(),
            // Surface a native figure only when the account isn't USD — a USD
            // account's native balance IS `balance_usd`, so it carries no
            // separate display value (and gets no conversion tooltip).
            native_balance: (a.currency != CurrencyYaml::Usd)
                .then_some(a.native_balance)
                .flatten(),
        });
    }
    let children = children_view(&schema);
    let planned_children = children.modeled.len();
    let uncertainty = schema
        .uncertainty
        .iter()
        .map(|f| facet_view(&schema, f, planned_children))
        .collect();

    Ok(PlanView {
        strategy,
        cash_buffer: CashBufferView::from(schema.cash_buffer),
        tax: tax_label(schema.tax).to_string(),
        horizon_months,
        income: income_views(&schema),
        children,
        essentials: EssentialsView {
            total_real: CurrencyTotals {
                usd: essentials_usd,
                cad: essentials_cad,
            },
            monthly_now,
            by_category,
        },
        ladder,
        uncertainty,
        accounts,
    })
}

/// Human-readable label for an account type (the `type:` YAML enum). Used only
/// for display.
fn account_type_label(t: AccountTypeYaml) -> &'static str {
    use AccountTypeYaml::*;
    match t {
        Taxable => "Taxable",
        TraditionalIra => "Traditional IRA",
        RothIra => "Roth IRA",
        Plan401k => "401(k)",
        Plan457b => "457(b)",
        Ucrp => "UCRP",
        Hsa => "HSA",
        Rrsp => "RRSP",
        Tfsa => "TFSA",
        InsuranceCashValue => "Insurance cash value",
        CaNonRegistered => "CA non-registered",
        Cash => "Cash",
    }
}

/// Map every recurring-expense stream's category name → its active year span
/// `(start, end)`, taken from the source `RecurringExpenseStarted` dates. An
/// open end (no stop) is capped at `horizon_end_year`. Multiple streams sharing
/// a category (rare) union their spans. Covers BOTH essential and flexible
/// lines, so it serves the essentials breakdown and the flex-goal spans.
fn stream_windows(log: &events::EventLog, horizon_end_year: i32) -> HashMap<String, (i32, i32)> {
    let mut map: HashMap<String, (i32, i32)> = HashMap::new();
    for env in log.iter() {
        if env.variant != "CashflowEvent::RecurringExpenseStarted" {
            continue;
        }
        if let Ok(cashflow::CashflowEvent::RecurringExpenseStarted {
            category,
            start,
            end,
            ..
        }) = cashflow::codec::decode(env)
        {
            let s = start.year();
            let e = end.map(|d| d.year()).unwrap_or(horizon_end_year);
            map.entry(category.to_string())
                .and_modify(|(ms, me)| {
                    *ms = (*ms).min(s);
                    *me = (*me).max(e);
                })
                .or_insert((s, e));
        }
    }
    map
}

/// Union the spans of the given lines, → `(Some(start), Some(end))` or
/// `(None, None)` if none resolve.
fn span_over_lines(
    lines: &[String],
    windows: &HashMap<String, (i32, i32)>,
) -> (Option<i32>, Option<i32>) {
    let mut span: Option<(i32, i32)> = None;
    for l in lines {
        if let Some(&(s, e)) = windows.get(l) {
            span = Some(match span {
                Some((ms, me)) => (ms.min(s), me.max(e)),
                None => (s, e),
            });
        }
    }
    match span {
        Some((s, e)) => (Some(s), Some(e)),
        None => (None, None),
    }
}

/// Sum an essential predicate over the window, returning `(horizon_total,
/// monthly_while_active)`. "While active" = total ÷ the number of months the
/// stream actually carries a non-zero amount, so a phase-limited stream reports
/// the monthly bite it carries during its window, not diluted across the whole
/// horizon. `is_essential()` is always required here (this is the floor).
fn total_and_monthly(
    view: &CashflowView<'_>,
    window: MfnWindow,
    pred: impl Fn(&cashflow::RealizedCashflow) -> bool,
) -> (f64, f64) {
    let per_month = view.sum_by_mfn(window, |f| f.is_essential() && pred(f));
    let total: f64 = per_month.iter().sum::<f64>() + 0.0;
    let active = per_month.iter().filter(|&&m| m != 0.0).count();
    let monthly = if active > 0 {
        total / active as f64
    } else {
        0.0
    };
    (total, monthly)
}

/// Attribute a category to a claimant if it is a per-child stream: the
/// parametric-cohort materializer stamps a `child{N}_` prefix (`child1_school`,
/// `child2_baby`), so `child1` / `child2` / … is the claimant. `None` otherwise.
fn claimant_of(category: &str) -> Option<String> {
    let rest = category.strip_prefix("child")?;
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        None
    } else {
        Some(format!("child{digits}"))
    }
}

/// Break the essentials floor down by expense category. The granular category
/// label lives on the source `RecurringExpenseStarted` event, not on the
/// realized flow (which carries only the Essential tier), so we first map each
/// essential stream's `EventId → category`, then sum each category over the
/// horizon with the SAME `sum_by_mfn` machinery the totals use (so the category
/// sums reconcile to `essentials.total_real`). Any essential flow whose source
/// stream isn't categorizable lands in an `other` bucket, never silently
/// dropped. Sorted by combined magnitude, largest first.
fn essential_breakdown(
    log: &events::EventLog,
    view: &CashflowView<'_>,
    window: MfnWindow,
    windows: &HashMap<String, (i32, i32)>,
    streams: &HashMap<&str, &RecurringCashflow>,
    housing: &HashMap<String, &HousingNeedPhase>,
) -> Vec<EssentialCategory> {
    // EventId → category, for essential recurring-expense streams only.
    let mut cat_of: HashMap<EventId, String> = HashMap::new();
    for env in log.iter() {
        if env.variant != "CashflowEvent::RecurringExpenseStarted" {
            continue;
        }
        if let Ok(cashflow::CashflowEvent::RecurringExpenseStarted {
            category, facets, ..
        }) = cashflow::codec::decode(env)
        {
            if facets.category == CategoryFacet::Essential {
                cat_of.insert(env.id, category.to_string());
            }
        }
    }

    // Distinct categories, sorted for a stable per-category pass order.
    let mut categories: Vec<String> = cat_of.values().cloned().collect();
    categories.sort();
    categories.dedup();

    let mut out: Vec<EssentialCategory> = categories
        .into_iter()
        .map(|cat| {
            let (usd_total, usd_monthly) = total_and_monthly(view, window, |f| {
                f.facets.currency == CurrencyFacet::Usd && cat_of.get(&f.source_event) == Some(&cat)
            });
            let (cad_total, cad_monthly) = total_and_monthly(view, window, |f| {
                f.facets.currency == CurrencyFacet::Cad && cat_of.get(&f.source_event) == Some(&cat)
            });
            let (start_year, end_year) = match windows.get(&cat) {
                Some(&(s, e)) => (Some(s), Some(e)),
                None => (None, None),
            };
            // Housing rent is emitted as a constant-real stream (no growth
            // events), outside `expenses:` — so synthesize its assumption (flat
            // real, base = the active monthly × 12) and attach the floor spec.
            let housing_phase = housing.get(&cat).copied();
            let assumptions = match streams.get(cat.as_str()) {
                Some(c) => Some(stream_assumptions(c)),
                None if housing_phase.is_some() => Some(Assumptions {
                    real_growth_rate: 0.0,
                    amount_per_yr: housing_phase
                        .and_then(|p| p.known_rent.as_ref())
                        .map_or(cad_monthly * 12.0, |r| r.monthly_cad * 12.0),
                    currency: "cad".to_string(),
                    growth_varies: false,
                }),
                None => None,
            };
            let housing = housing_phase.map(|p| HousingSpecView {
                neighbourhood: p.spec.neighbourhood.clone(),
                // A phase floor always names a type (compile validates it);
                // "spec" only for an uncompiled type-free spec (ADR 0117).
                property_type: p
                    .spec
                    .property_type
                    .map(|t| t.to_string())
                    .unwrap_or_else(|| "spec".to_owned()),
                niceness_percentile: p.spec.niceness_percentile,
            });
            // Self-describing label (ADR 0101) off the source stream; housing
            // market floors name themselves from `housing`; known leases are explicit.
            let label = streams
                .get(cat.as_str())
                .and_then(|c| c.label.clone())
                .or_else(|| {
                    housing_phase
                        .and_then(|p| p.known_rent.as_ref())
                        .map(|_| "Current lease".to_owned())
                });
            let cadence = streams
                .get(cat.as_str())
                .and_then(|c| c.cadence)
                .map(CadenceView::from);
            EssentialCategory {
                claimant: claimant_of(&cat),
                category: cat,
                label,
                total_real: CurrencyTotals {
                    usd: usd_total,
                    cad: cad_total,
                },
                monthly_real: CurrencyTotals {
                    usd: usd_monthly,
                    cad: cad_monthly,
                },
                start_year,
                end_year,
                assumptions,
                cadence,
                housing,
            }
        })
        .collect();

    // Catch-all for any essential flow not mapped to a category, so the
    // breakdown always reconciles to the total.
    let (other_usd, other_usd_m) = total_and_monthly(view, window, |f| {
        f.facets.currency == CurrencyFacet::Usd && !cat_of.contains_key(&f.source_event)
    });
    let (other_cad, other_cad_m) = total_and_monthly(view, window, |f| {
        f.facets.currency == CurrencyFacet::Cad && !cat_of.contains_key(&f.source_event)
    });
    if other_usd != 0.0 || other_cad != 0.0 {
        out.push(EssentialCategory {
            category: "other".to_string(),
            label: None,
            claimant: None,
            total_real: CurrencyTotals {
                usd: other_usd,
                cad: other_cad,
            },
            monthly_real: CurrencyTotals {
                usd: other_usd_m,
                cad: other_cad_m,
            },
            start_year: None,
            end_year: None,
            assumptions: None,
            cadence: None,
            housing: None,
        });
    }

    out.sort_by(|a, b| {
        let mag = |c: &EssentialCategory| c.total_real.usd + c.total_real.cad;
        mag(b)
            .partial_cmp(&mag(a))
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    out
}

/// Fold a priority-ordered goal list into the ladder tree: each maximal run of
/// adjacent goals sharing the same non-null `group` becomes a [`GroupNode`];
/// everything else is a [`LadderNode::Goal`] leaf. A lone grouped goal stays a
/// leaf (no point wrapping a single child). Because the input is priority-
/// sorted, adjacency = contiguity: a group node's children have no other goal
/// between them. If a group label ever appears in two separate runs (something
/// else slipped between the rungs), it surfaces as two same-named nodes — the
/// honest signal that something else is funded mid-pursuit.
fn build_ladder(goals: Vec<GoalView>) -> Vec<LadderNode> {
    let mut nodes = Vec::new();
    let mut i = 0;
    while i < goals.len() {
        match goals[i].group.clone() {
            Some(grp) => {
                let mut j = i + 1;
                while j < goals.len() && goals[j].group.as_deref() == Some(grp.as_str()) {
                    j += 1;
                }
                if j - i == 1 {
                    nodes.push(LadderNode::Goal(Box::new(goals[i].clone())));
                } else {
                    let children: Vec<GoalView> = goals[i..j].to_vec();
                    let priority_low = children.iter().map(|c| c.priority).min().unwrap();
                    let priority_high = children.iter().map(|c| c.priority).max().unwrap();
                    nodes.push(LadderNode::Group(GroupNode {
                        group: grp,
                        priority_low,
                        priority_high,
                        children,
                    }));
                }
                i = j;
            }
            None => {
                nodes.push(LadderNode::Goal(Box::new(goals[i].clone())));
                i += 1;
            }
        }
    }
    nodes
}

/// Current recurring consumption, excluding one-offs and undoing opening-day
/// proration. Horizon totals still use the actual remaining cash schedule.
fn recurring_essential_run_rate(
    log: &events::EventLog,
    view: &cashflow::CashflowView<'_>,
    window: MfnWindow,
    opening_fraction: f64,
) -> CurrencyTotals {
    let recurring: std::collections::HashSet<_> = log
        .iter()
        .filter(|env| {
            matches!(
                env.variant.as_str(),
                "CashflowEvent::RecurringExpenseStarted"
                    | "CashflowEvent::RecurringExpenseModified"
            )
        })
        .map(|env| env.id)
        .collect();
    let amount = |currency| {
        view.sum_by_mfn(window, |flow| {
            flow.is_essential()
                && flow.facets.currency == currency
                && recurring.contains(&flow.source_event)
        })
        .first()
        .copied()
        .unwrap_or(0.0)
            / opening_fraction
            + 0.0
    };
    CurrencyTotals {
        usd: amount(CurrencyFacet::Usd),
        cad: amount(CurrencyFacet::Cad),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn opening_month_cash_is_prorated_but_monthly_headline_is_not() {
        let plan: plan_loader::schema::Plan = serde_yaml::from_str(
            r#"
evaluation_date: 2026-09-04
initial_wealth: 100000
members: [{name: alice, birth_year: 1985, sex: female}]
income: []
expenses:
  essential: [{name: rent, amount_per_yr: 12000, end_year: 2026}]
  flexible: []
opening_tax_year:
  as_of: 2026-09-04
  provenance: synthetic opening ledger
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: synthetic}
  tax_paid_cad: {}
  remaining_income: {}
"#,
        )
        .unwrap();
        let compiled = plan_loader::compile::compile(plan).unwrap();
        let state = CashflowState::from_log(&compiled.log);
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 9).unwrap(), 4);
        assert_eq!(view.essential_per_month(window)[0], 900.0);
        let rate = recurring_essential_run_rate(&compiled.log, &view, window, 0.9);
        assert_eq!(rate.usd, 1000.0);
        assert_eq!(rate.cad, 0.0);
        assert_eq!(view.essential_per_month(window).iter().sum::<f64>(), 3900.0);
    }

    #[test]
    fn known_lease_prorates_cash_but_displays_full_native_rent() {
        let schema: Plan = serde_yaml::from_str(
            r#"
evaluation_date: 2026-09-04
initial_wealth: 100000
members: [{name: alice, birth_year: 1985, sex: female}]
income: []
expenses: {essential: [], flexible: []}
housing_needs:
  - phase: current
    spec: {neighbourhood: synthetic, type: condo, beds: 2, baths: 1, niceness_percentile: 80}
    end_year: 2028
    rent_only: true
    known_rent:
      monthly_cad: 3000
      reported_on: 2026-09-05
      provenance: synthetic household report
      projection: flat_real
opening_tax_year:
  as_of: 2026-09-04
  provenance: synthetic opening ledger
  income: []
  tax_paid_usd: {value: 0, low: 0, high: 0, provenance: synthetic}
  tax_paid_cad: {}
  remaining_income: {}
"#,
        )
        .unwrap();
        let compiled = plan_loader::compile::compile(schema.clone()).unwrap();
        let state = CashflowState::from_log(&compiled.log);
        let view = CashflowView::new(&state);
        let window = MfnWindow::from_origin(YearMonth::new(2026, 9).unwrap(), 28);
        let cad = view.sum_by_mfn(window, |f| f.facets.currency == CurrencyFacet::Cad);
        assert_eq!(cad[0], 2700.0);
        assert_eq!(cad[1], 3000.0);
        assert_eq!(cad.iter().sum::<f64>(), 83700.0);
        let rate = recurring_essential_run_rate(&compiled.log, &view, window, 0.9);
        assert_eq!(rate.cad, 3000.0);
        assert_eq!(rate.usd, 0.0);
        let categories = essential_breakdown(
            &compiled.log,
            &view,
            window,
            &HashMap::new(),
            &stream_index(&schema),
            &housing_index(&schema),
        );
        let lease = categories
            .iter()
            .find(|c| c.category == "housing_current")
            .unwrap();
        assert_eq!(lease.label.as_deref(), Some("Current lease"));
        assert_eq!(lease.assumptions.as_ref().unwrap().amount_per_yr, 36000.0);
        assert_eq!(lease.total_real.cad, 83700.0);
    }

    /// Minimal GoalView for ladder tests.
    fn gv(id: &str, priority: u32, group: Option<&str>) -> GoalView {
        GoalView {
            id: id.to_string(),
            priority,
            lines: vec![],
            group: group.map(str::to_string),
            start_year: None,
            end_year: None,
            assumptions: None,
            components: vec![],
            label: None,
            description: None,
            cadence: None,
            buy_price_cad: None,
            rent_month_cad: None,
        }
    }

    #[test]
    fn build_ladder_brackets_contiguous_groups() {
        // priority-sorted: leaf, college{3,4}, leaf, child_gift{12,13}.
        let goals = vec![
            gv("early_childhood", 1, None),
            gv("college_canadian_away", 3, Some("college")),
            gv("college", 4, Some("college")),
            gv("international_travel", 7, None),
            gv("child_gift_base", 12, Some("child_gift")),
            gv("child_gift_stretch", 13, Some("child_gift")),
        ];
        let ladder = build_ladder(goals);
        let j = serde_json::to_value(&ladder).unwrap();
        assert_eq!(j[0]["kind"], "goal");
        assert_eq!(j[0]["id"], "early_childhood");
        assert_eq!(j[1]["kind"], "group");
        assert_eq!(j[1]["group"], "college");
        assert_eq!(j[1]["priority_low"], 3);
        assert_eq!(j[1]["priority_high"], 4);
        assert_eq!(j[1]["children"].as_array().unwrap().len(), 2);
        assert_eq!(j[2]["kind"], "goal");
        assert_eq!(j[2]["id"], "international_travel");
        assert_eq!(j[3]["kind"], "group");
        assert_eq!(j[3]["group"], "child_gift");
    }

    #[test]
    fn lone_grouped_goal_stays_a_leaf() {
        // A group label with a single member is not worth wrapping.
        let ladder = build_ladder(vec![gv("solo", 5, Some("housing_family"))]);
        let j = serde_json::to_value(&ladder).unwrap();
        assert_eq!(j[0]["kind"], "goal");
        assert_eq!(j[0]["id"], "solo");
    }

    #[test]
    fn noncontiguous_same_group_splits_into_two_nodes() {
        // If another goal slips between two same-group rungs, it is funded
        // mid-pursuit — surfaced honestly as two same-named nodes, not merged.
        let goals = vec![
            gv("g_a", 1, Some("g")),
            gv("g_b", 2, Some("g")),
            gv("other", 3, None),
            gv("g_c", 4, Some("g")),
        ];
        let ladder = build_ladder(goals);
        let j = serde_json::to_value(&ladder).unwrap();
        assert_eq!(j[0]["kind"], "group");
        assert_eq!(j[0]["group"], "g");
        assert_eq!(j[1]["kind"], "goal");
        assert_eq!(j[1]["id"], "other");
        assert_eq!(j[2]["kind"], "goal");
        assert_eq!(j[2]["id"], "g_c");
    }

    #[test]
    fn claimant_of_extracts_child_prefix() {
        assert_eq!(claimant_of("child1_school"), Some("child1".to_string()));
        assert_eq!(claimant_of("child2_baby"), Some("child2".to_string()));
        assert_eq!(claimant_of("child10_x"), Some("child10".to_string()));
        assert_eq!(claimant_of("housing_family"), None);
        assert_eq!(claimant_of("essentials_groceries"), None);
        assert_eq!(claimant_of("children_fund"), None); // "children" has no digit
    }

    #[test]
    fn tax_and_currency_labels() {
        assert_eq!(tax_label(TaxMode::Off), "off");
        assert_eq!(tax_label(TaxMode::Proportional), "proportional");
        assert_eq!(tax_label(TaxMode::TaxAware), "tax-aware");
        assert_eq!(currency_label(CurrencyYaml::Usd), "usd");
        assert_eq!(currency_label(CurrencyYaml::Cad), "cad");
        assert_eq!(sex_label(SexYaml::Male), "male");
        assert_eq!(sex_label(SexYaml::Female), "female");
    }
}
