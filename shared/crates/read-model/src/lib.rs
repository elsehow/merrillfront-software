//! Materialized plan data for `finplan plan-view` (ADR 0077).
//!
//! Expands children and housing goal tiers, itemizes essential expenses, and
//! reports the flex-goal priority ladder and uncertainty facets as JSON. This
//! crate reads compiled plan artifacts.

use anyhow::Context;
use cashflow::{CashflowState, CashflowView, CategoryFacet, CurrencyFacet, MfnWindow, YearMonth};
use domain::currency::{Currency, USD};
use domain::id::{AccountId, EventId};
use domain::{AccountType, AssetClass};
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
pub mod funded_ratio;

/// The full materialized plan read-model. The shared reporting loader returns
/// the compiled goal ladder and matching materialized schema, including housing
/// expense lines, uncertainty, cash buffer and tax assumptions.
#[derive(Serialize)]
pub struct PlanView {
    /// The strategy label passed by the caller (run context, not plan data).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub strategy: Option<String>,
    pub cash_buffer: CashBufferView,
    /// Tax mode the plan declares: `off` | `proportional` | `tax-aware`.
    pub tax: String,
    pub horizon_months: u32,
    /// The household's recurring income streams (what funds the floor + goals) —
    /// each earner's salary, annuities, etc., with the same real-growth
    /// assumption the expenses carry. The retirement `end_year` is the scalar
    /// uncertainty fork.
    pub income: Vec<IncomeView>,
    /// The household's children cohort (ADR 0100), driving the by-kid view.
    pub children: ChildrenView,
    pub essentials: EssentialsView,
    /// The flex goals in priority order (lower priority = funded first),
    /// as a tree: stepped rungs of one pursuit that share a `group` and sit
    /// contiguously in priority collapse into one interior `group` node (college
    /// away+US, the housing rent+buy rungs, child-gift base+stretch); every
    /// other goal is a `goal` leaf. The ordering is still strict priority —
    /// a group node simply occupies its contiguous priority band.
    pub ladder: Vec<LadderNode>,
    /// The `uncertainty:` facets — the unresolved household decisions (ADR
    /// 0099). Empty if the plan declares none.
    pub uncertainty: Vec<FacetView>,
    /// The household's investment/cash accounts — the starting portfolio the sim
    /// ingests (`accounts:` block). Balances are real USD at the evaluation date;
    /// each carries its equity / bond / cash split. Empty when the plan uses a
    /// synthetic `initial_wealth:` instead of a per-account roster.
    pub accounts: Vec<AccountView>,
    /// The cash-runway reconciliation lane (ADR 0115) — present only on the
    /// advice read (E* supplied) when the plan declares a USD `cash_buffer:`
    /// with `months > 0`, so the plain read stays byte-identical.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cash_runway: Option<CashRunwayView>,
}

/// One investment/cash account from the `accounts:` block, projected for the
/// OPTIMIZE tab (ADR 0107). Balances are real USD at the plan's evaluation date
/// (the USD numéraire). The `{equity,bond,cash}_usd` split is the same one the
/// sim seeds — holdings classified by [`AssetClass::classify_symbol`] (bond ETFs
/// like BSV → bond), the account's `equity_fraction`/per-type default, or, for a
/// cash-type account, the whole balance as cash; broker `EndingCash` on a
/// lots-backed account is counted as cash. `balance_usd` is their sum.
#[derive(Serialize)]
pub struct AccountView {
    /// Display name (e.g. "IBKR Taxable").
    pub name: String,
    /// Owner member name as authored (`member_a` | `member_b`).
    pub owner: String,
    /// Human account-type label ("Taxable", "457(b)", "Roth IRA", …).
    pub account_type: String,
    /// Shared Plan funding boundary; false does not assert permanent inaccessibility.
    pub unrestricted_funding: bool,
    /// Total market-value balance in real USD (`equity + bond + cash`).
    pub balance_usd: f64,
    /// Equity market value (risky sleeve) in real USD.
    pub equity_usd: f64,
    /// Bond / fixed-income market value (safe sleeve) in real USD.
    pub bond_usd: f64,
    /// Cash market value in real USD — cash-type accounts and broker `EndingCash`.
    pub cash_usd: f64,
    /// `true` when the composition comes from a lots file (IBKR Taxable) rather
    /// than an explicit or default scalar.
    pub lot_backed: bool,
    /// Canonical native classification, available only for reported lots.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub security_classes: Option<std::collections::BTreeMap<String, String>>,
    /// The account's native currency ("usd" | "cad"). `balance_usd` above is the
    /// numéraire figure the plan math uses; `currency` + `native_balance` are
    /// display-only so the viewer can show the figure on the user's statement.
    pub currency: String,
    /// This account's balance in its native `currency`, when that isn't USD —
    /// the figure on the user's statement (e.g. 12_345.67 CAD). `None` for USD
    /// accounts (use `balance_usd`). Display-only; never read by the sim.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub native_balance: Option<f64>,
    /// The tax-efficient rebalance recommendation for this account, present only
    /// when the caller supplies a target equity fraction E* (the robust hold —
    /// ADR 0103). `None` on the plain balance-sheet read. See [`RebalanceView`].
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rebalance: Option<RebalanceView>,
}

/// A per-account rebalance recommendation: where this account's dollars should
/// sit to hit the household's overall target equity fraction E* *tax-efficiently*
/// (equities → Roth, bonds → tax-deferred, taxable makes up the difference —
/// the `AssetLocator` policy in `crates/tax-optimize/src/asset_location.rs`).
///
/// The recommendation is a JOINT solve over the whole portfolio, then attributed
/// per account: only the OVERALL equity share targets E*; an individual account
/// may be pushed to all-equity or all-bond so the household blend lands on E*.
/// Cash-type accounts and the UCRP pension accumulation are **pinned** (cash-only
/// / not self-directed) — they keep their current split and the freely-tradable
/// accounts absorb the whole equity target.
#[derive(Serialize)]
pub struct RebalanceView {
    /// Recommended equity market value for this account, real USD.
    pub target_equity_usd: f64,
    /// Recommended bond / fixed-income market value, real USD.
    pub target_bond_usd: f64,
    /// Recommended cash market value, real USD.
    pub target_cash_usd: f64,
    /// Recommended equity share of this account's balance, `[0, 1]`.
    pub target_equity_pct: f64,
    /// Current equity share of this account's balance, `[0, 1]`.
    pub current_equity_pct: f64,
    /// Signed dollars of equity to add (+) or shed (−) to reach the target.
    pub delta_equity_usd: f64,
    /// The rightmost indicator: `increase` | `decrease` | `hold` — whether to
    /// raise, lower, or leave this account's equity share.
    pub direction: String,
    /// `true` when the account is pinned (cash / non-self-directed UCRP): its
    /// allocation is treated as fixed, so `direction` is always `hold`.
    pub pinned: bool,
    /// Signed advisory cash move (ADR 0115 amendment): recommended cash minus
    /// current cash. Negative on a cash-type account holding more than its
    /// share of the runway fill (transfer to brokerage and invest) and on a
    /// free account with idle brokerage cash (deploy it); positive on a
    /// taxable account carrying a runway reserve (sell to cash). Advisory
    /// only — `target_*` and per-account conservation are unchanged (a pinned
    /// account's `target_cash_usd` stays its balance). `0` when the plan
    /// declares no runway: absent a policy the tab must not advise draining
    /// the household's bank accounts.
    pub cash_move_usd: f64,
}

/// The OPTIMIZE tab's cash-runway reconciliation (ADR 0115): the plan's own
/// ADR 0087 buffer target vs the cash actually held, and where the advice
/// parks the runway. Present only on the advice read (E* supplied) when the
/// plan declares a USD `cash_buffer:` with `months > 0`. The target is the
/// SAME months→USD resolution `finplan score` installs in the sim
/// ([`cash_runway::monthly_burn_usd`]) — no parallel approximation.
#[derive(Serialize)]
pub struct CashRunwayView {
    /// The `cash_buffer:` sizing in months (ADR 0087).
    pub months: f64,
    /// Monthly burn, USD: lifestyle (essential + flexible + housing floor)
    /// plus the forward-year planned tax ÷ 12.
    pub monthly_burn_usd: f64,
    /// The runway target: `months × monthly_burn_usd`.
    pub target_usd: f64,
    /// Cash currently usable as runway: cash-type account balances plus
    /// brokerage cash sitting in taxable accounts. Excludes `trapped`.
    pub held_usd: f64,
    /// Runway held once the advice is followed: cash-type balances net of the
    /// advisory drains (`cash_move_usd` ≤ 0 — excess moves to brokerage) plus
    /// the cash the solve reserves in taxable accounts. Lands on `target_usd`
    /// whenever the household can hold the runway; `held_usd − after_usd` is
    /// the cash the advice frees to invest.
    pub after_usd: f64,
    /// `after_usd − target_usd`. Zero ⇒ the moves land the runway on target;
    /// negative ⇒ even the whole taxable side can't hold the full runway.
    pub surplus_usd: f64,
    /// Cash sitting inside registered/deferred accounts — unusable as runway
    /// AND shelter space wasted on the lowest-return asset. The solve already
    /// redeploys it (free-account cash targets are zero outside reserves);
    /// this list makes the defect legible.
    pub trapped: Vec<TrappedCashView>,
    /// The advisory transfers pairing every cash-type drain (−) with its
    /// destination (+): each drained excess routes to the SAME owner's largest
    /// free taxable account — never cross-spouse (that's a gift, with ITA 74.1
    /// attribution consequences). A drain whose owner has no taxable account
    /// stays unrouted (no entry). In-place moves (idle brokerage cash deployed
    /// inside its own account, a taxable reserve raised by selling in place)
    /// are not transfers and don't appear here.
    pub transfers: Vec<CashTransferView>,
}

/// One registered/deferred account holding cash (see [`CashRunwayView::trapped`]).
#[derive(Serialize)]
pub struct TrappedCashView {
    /// Account display name.
    pub account: String,
    /// Cash balance inside it, real USD.
    pub usd: f64,
}

/// One advisory cash transfer (see [`CashRunwayView::transfers`]): move `usd`
/// from the drained cash account to the same owner's investment account.
#[derive(Serialize)]
pub struct CashTransferView {
    /// Source account display name (the cash account draining its excess).
    pub from: String,
    /// Destination account display name (same owner's largest free taxable).
    pub to: String,
    /// Transfer amount, real USD (positive).
    pub usd: f64,
}

/// One node of the priority ladder: either a standalone goal leaf or a group of
/// stepped rungs. Tagged by `kind` (`goal` | `group`); a `goal` node flattens
/// the [`GoalView`] fields alongside `kind`.
#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LadderNode {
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
pub struct GroupNode {
    /// The shared `group` label (e.g. `college`, `housing_family`, `child_gift`).
    pub group: String,
    /// Lowest / highest priority among the rungs — the band this node occupies.
    /// Because the children are adjacent in the priority-sorted ladder, no other
    /// goal falls between them.
    pub priority_low: u32,
    pub priority_high: u32,
    /// The rungs, in priority order, each with its own native unit.
    pub children: Vec<GoalView>,
}

/// The household's children cohort (ADR 0100). The plan models a fixed, ordered
/// cohort; each child is one instance of the same dependent-phase template
/// (baby → toddler → school → college → gift), shifted by birth year. The
/// number of children is itself a candidate uncertainty fork (`children.cohort`),
/// surfaced via `count_is_fork`.
#[derive(Serialize)]
pub struct ChildrenView {
    /// The modeled children, in birth order (1-based `child{i}` naming).
    pub modeled: Vec<CohortChildView>,
    /// `true` if an `uncertainty:` facet varies `children.cohort` — i.e. the
    /// count is a declared fork.
    /// `false` ⇒ the cohort is fixed at the modeled count.
    pub count_is_fork: bool,
    /// `[min, max]` family size the plan's uncertainty spans — the range over the
    /// base cohort + the `family_size` facet's alternative cohorts. `None` when
    /// the count is fixed (`count_is_fork` false).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub count_range: Option<[u32; 2]>,
}

/// One modeled child: the per-child facts the template can't supply.
#[derive(Serialize)]
pub struct CohortChildView {
    /// The materializer's 1-based name (`child1`, `child2`, …) — the claimant
    /// key the by-kid view joins essentials and flex lines on.
    pub name: String,
    pub birth_year: i32,
    /// `male` | `female`.
    pub sex: String,
}

/// One recurring income stream (an earner's salary, an annuity, …).
#[derive(Serialize)]
pub struct IncomeView {
    /// The stream's config name (`member_a_salary`, `annuity_fidelity`).
    pub name: String,
    /// Display label (prettified name).
    pub label: String,
    /// The earning member, if attributed (`member_a` / `member_b`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub earner: Option<String>,
    /// Year-1 gross annual amount, native currency (pre-growth).
    pub amount_per_yr: f64,
    /// `usd` | `cad`.
    pub currency: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub start_year: Option<i32>,
    /// Last year the stream pays — for a salary, the retirement year (the scalar
    /// `*_retirement` uncertainty fork's target).
    pub end_year: i32,
    /// Assumed real (above-inflation) annual growth rate.
    pub real_growth_rate: f64,
}

/// The modeling assumptions behind one line item — the inputs that live in the
/// plan but don't show on the rung itself (real growth, base amount, currency).
/// Surfaced in a tooltip so the rung stays clean. For a rung that aggregates
/// several streams (a flex goal binding multiple lines), `amount_per_yr` is the
/// sum and `growth_varies` flags a non-uniform real-growth assumption.
#[derive(Serialize, Clone)]
pub struct Assumptions {
    /// Real (above-inflation) annual growth rate.
    pub real_growth_rate: f64,
    /// Base (year-1) annual amount, native currency.
    pub amount_per_yr: f64,
    /// `usd` | `cad`.
    pub currency: String,
    /// True when the rung aggregates streams with different growth rates (the
    /// shown rate is representative; the amount is the sum).
    pub growth_varies: bool,
}

/// Cash-buffer sleeve sizing (ADR 0087), as declared on the plan.
#[derive(Serialize)]
pub struct CashBufferView {
    pub months: f64,
    /// `usd` | `cad`.
    pub currency: String,
}

/// A plan-time expense aggregate split by NATIVE currency (no FX conversion —
/// the read-model is a static read with no sampled path, like describe-plan).
#[derive(Serialize)]
pub struct CurrencyTotals {
    pub usd: f64,
    pub cad: f64,
}

#[derive(Serialize)]
pub struct EssentialsView {
    /// Total essential spend over the horizon (the admissibility floor), real,
    /// native currency. The housing-floor rent stream is one of these lines.
    pub total_real: CurrencyTotals,
    /// The CURRENT monthly essential run-rate — the sum of essential flows
    /// active in the first horizon month, excluding one-offs and before
    /// opening-day proration. The intuitive "what the floor costs
    /// per month today" headline (people think monthly, not horizon-total).
    pub monthly_now: CurrencyTotals,
    /// The floor broken down by expense category (housing-floor rent, living,
    /// healthcare, the materialized child-essential streams, …), largest first
    /// by horizon total. The category totals reconcile to `total_real` (any
    /// essential flow whose source stream can't be categorized lands in an
    /// `other` bucket).
    pub by_category: Vec<EssentialCategory>,
}

/// One essential expense category's floor cost.
#[derive(Serialize)]
pub struct EssentialCategory {
    /// The stream category label (e.g. `housing_family`, `living_expenses`,
    /// `child1_healthcare`), read off the source `RecurringExpenseStarted` event.
    pub category: String,
    /// Human display name authored on the stream (ADR 0101 self-describing
    /// primitives) — e.g. `"groceries"`. `None` ⇒ the viewer humanizes `category`.
    /// Market housing uses `housing` (the spec); a known lease has its own label.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    /// The claimant this category is attributed to, if it is a per-child stream
    /// (`child1`, `child2`, …, from the `child{N}_` prefix the parametric-cohort
    /// materializer stamps). `None` for shared/household categories. Drives the
    /// by-kid view.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub claimant: Option<String>,
    /// Horizon total, real, native currency.
    pub total_real: CurrencyTotals,
    /// Average monthly cost WHILE the category is active (total ÷ active months),
    /// so a phase-limited stream (baby care, college) reports the monthly bite it
    /// actually carries during its window, not diluted across the whole horizon.
    pub monthly_real: CurrencyTotals,
    /// First / last calendar year this category is active (from the source
    /// streams' dates, open ends capped at the horizon). Drives the life-phase
    /// bundling — items grouped by WHEN they happen, so a flex upgrade sits with
    /// the floor it is concurrent with. `None` if no dated stream resolved.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub start_year: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end_year: Option<i32>,
    /// Modeling assumptions (real growth, base amount) for the underlying stream,
    /// for the tooltip. For a per-stream essential it's the stream's growth +
    /// base; for a housing-floor rent it's synthesized (flat real — the rent is
    /// emitted as a constant-real stream, no growth events). `None` only for the
    /// `other` reconciliation bucket.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assumptions: Option<Assumptions>,
    /// The category's display cadence, authored on the source stream (ADR 0101).
    /// Drives `/mo` vs `/yr`: a lumpy annual reserve (vehicle replacement, the
    /// cross-border accounting bill) reads `/yr`, not as a misleading monthly
    /// run-rate. `None` ⇒ the viewer's monthly default. Scoring never reads it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cadence: Option<CadenceView>,
    /// For a housing-floor category (`housing_<phase>`), the spec of the floor
    /// home — its neighbourhood + type + quality percentile — so the rung can be
    /// named concretely ("Burnaby condo") instead of generically ("family home").
    #[serde(skip_serializing_if = "Option::is_none")]
    pub housing: Option<HousingSpecView>,
}

/// The spec of a housing-floor home (the genuinely-acceptable minimum for a
/// phase), for naming the floor rung concretely.
#[derive(Serialize)]
pub struct HousingSpecView {
    /// Neighbourhood key (`burnaby`, `mount_pleasant`, `riley_park`).
    pub neighbourhood: String,
    /// `detached` | `townhouse` | `condo`.
    pub property_type: String,
    /// Quality percentile within the neighbourhood×type distribution (1–99).
    pub niceness_percentile: u16,
}

/// One materialized flex goal row (a leaf, or a child of a group node).
#[derive(Serialize, Clone)]
pub struct GoalView {
    pub id: String,
    pub priority: u32,
    /// The materialized flexible cashflow lines this goal funds (per-child
    /// expanded). Empty for the ownership goal, which binds no line.
    /// Rental grades list cumulative prerequisites shared with other grades;
    /// these goal costs are not additive household spending.
    pub lines: Vec<String>,
    /// The goal's affinity group label (`GoalSpec.group`), if any. Redundant
    /// with the enclosing group node but kept so a flattened consumer can still
    /// recover the grouping.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub group: Option<String>,
    /// First / last calendar year this goal is active: the span of its bound
    /// flexible lines. Drives life-phase bundling (a goal sits in the phase
    /// it's concurrent with). `None` if unresolved or the goal binds no line.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub start_year: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub end_year: Option<i32>,
    /// Modeling assumptions for this goal's bound stream(s) (real growth, summed
    /// base amount), for the tooltip. `None` for a goal that binds no flexible
    /// line (the ownership goal).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assumptions: Option<Assumptions>,
    /// The goal's bound lines, itemized: each distinct stream-type (per-child
    /// duplicates collapsed) with its per-instance base amount, currency, and the
    /// number of claimants. Lets the viewer show what a bundled goal actually
    /// funds ("baby premium $25k/yr ×2 + toddler premium $25k/yr ×2") instead of
    /// just an opaque total. Empty for a goal that binds no line.
    pub components: Vec<GoalComponent>,
    /// Human display name authored on the goal (ADR 0101). `None` ⇒ viewer
    /// humanizes `id`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    /// Plain-language gloss of what the goal funds — the prose that used to live in
    /// a YAML comment, now self-describing data. `None` ⇒ no tooltip note.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
    /// The goal's display cadence, DERIVED from its bound streams (the common
    /// cadence of its components). Drives `/mo` vs `/yr` vs `once`. `None` for a
    /// goal with no stream or a cadence-less mix.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cadence: Option<CadenceView>,
    /// The purchase price (CAD, snapshot mid) behind a per-rung ownership goal
    /// (ADR 0118) — each buy rung is its own goal row, and this is what that
    /// rung's home costs. `None` for every non-ownership goal.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub buy_price_cad: Option<f64>,
    /// The grade's rent side (CAD/month): the full lease cost of the home this
    /// grade names — NOT the premium over the phase floor (the goal's cost
    /// figure carries that). `None` for every non-grade goal.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rent_month_cad: Option<f64>,
}

/// One itemized component of a goal — a single flexible stream-type, with the
/// per-child copies folded into a `count`. `amount_per_yr` is one instance's base
/// (a kid's $25k nanny premium); the funded total is `amount_per_yr * count`.
#[derive(Serialize, Clone)]
pub struct GoalComponent {
    /// The stream name with any `child{N}_` prefix stripped (e.g. `baby_premium`,
    /// `family_trip_intl_a`).
    pub stream: String,
    /// Human display name authored on the stream (ADR 0101). `None` ⇒ the viewer
    /// humanizes `stream`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
    /// One instance's annual base amount (NOT multiplied by `count`).
    pub amount_per_yr: f64,
    pub currency: String,
    /// This component's cost cadence (`/mo`, `/yr`, `once`), authored on the stream.
    pub cadence: CadenceView,
    /// `true` when these lines carried a `child{N}_` prefix — a per-child cost, so
    /// the viewer reads "· per child" (count-agnostic, honoring the 1–3 fork)
    /// rather than a hard "×2".
    pub per_child: bool,
    /// How many bound lines share this stream-type (e.g. 2 for a two-kid cohort).
    pub count: u32,
}

/// Serialize-able mirror of [`CadenceYaml`] (Deserialize-only). How a cost recurs;
/// drives the displayed unit. `Monthly` is the absent-cadence default.
#[derive(Serialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum CadenceView {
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
pub struct FacetView {
    pub facet: String,
    /// What the facet varies, as `income.field` (scalar) or `children.<field>`
    /// (structural), for display.
    pub target: String,
    /// The current planned value. For a scalar facet, the target field's value
    /// (e.g. the retirement year). For the structural `family_size` facet, the
    /// planned child COUNT (the base cohort length), so the fork reads as a count.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<serde_json::Value>,
    /// The non-base values the facet may take — alternative scalars, or (for
    /// `family_size`) the alternative child counts.
    pub alternatives: Vec<serde_json::Value>,
    /// A display unit for the values (e.g. `children` for `family_size`), or
    /// `None` when the value is self-describing (a year).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unit: Option<String>,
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
///
/// `e_star` is the household's target equity fraction (the robust hold, ADR 0103,
/// in `[0, 1]`). When `Some`, every [`AccountView`] is enriched with a
/// [`RebalanceView`] recommending the per-account allocation that lands the
/// OVERALL portfolio on E*, attributed across partners per `objective`
/// ([`RebalanceObjective`], ADR 0114). When `None`, accounts carry no
/// recommendation (the plain balance-sheet read the CLI / corners use) and
/// `objective` is inert.
pub fn build_plan_view(
    plan_path: &Path,
    strategy: Option<String>,
    e_star: Option<f64>,
    objective: RebalanceObjective,
) -> anyhow::Result<PlanView> {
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
    let mut account_types: Vec<AccountTypeYaml> = Vec::new();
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
            rebalance: None,
            currency: currency_label(a.currency).to_string(),
            // Surface a native figure only when the account isn't USD — a USD
            // account's native balance IS `balance_usd`, so it carries no
            // separate display value (and gets no conversion tooltip).
            native_balance: (a.currency != CurrencyYaml::Usd)
                .then_some(a.native_balance)
                .flatten(),
        });
        account_types.push(a.account_type);
    }
    // ADR 0115: the plan's own runway target — the SAME months→USD resolution
    // `finplan score` installs in the sim. Only a declared USD buffer with
    // months > 0 creates a lane (a CAD buffer is rejected by score anyway);
    // absent ⇒ target 0 ⇒ the reservation-free solve, byte-identical.
    let runway = (schema.cash_buffer.months > 0.0
        && schema.cash_buffer.currency == CurrencyYaml::Usd
        && !accounts.is_empty())
    .then(|| {
        cash_runway::monthly_burn_usd(&schema, plan_log)
            .map(|burn| (burn, schema.cash_buffer.months * burn))
    })
    .transpose()?;
    let mut cash_runway_lane = None;
    if let Some(e) = e_star {
        let target_usd = runway.map_or(0.0, |(_, t)| t);
        attach_rebalance(&mut accounts, &account_types, e, objective, target_usd);
        cash_runway_lane = runway.map(|(burn, target)| {
            cash_runway_view(
                &accounts,
                &account_types,
                schema.cash_buffer.months,
                burn,
                target,
            )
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
        cash_runway: cash_runway_lane,
    })
}

/// Assemble the [`CashRunwayView`] from the rebalance-enriched roster: what is
/// usable as runway now (cash-type balances + taxable brokerage cash), what the
/// advice leaves as runway (cash-type + the reserves the solve parked in
/// taxable `target_cash_usd`), and any cash trapped in registered/deferred
/// accounts. UCRP is a pension accumulation, not runway — ignored entirely.
fn cash_runway_view(
    accounts: &[AccountView],
    types: &[AccountTypeYaml],
    months: f64,
    monthly_burn_usd: f64,
    target_usd: f64,
) -> CashRunwayView {
    let mut cash_type = 0.0_f64;
    let mut cash_type_after = 0.0_f64;
    let mut taxable_cash = 0.0_f64;
    let mut reserved = 0.0_f64;
    let mut trapped = Vec::new();
    for (a, t) in accounts.iter().zip(types) {
        match t {
            AccountTypeYaml::Cash => {
                cash_type += a.balance_usd;
                // Post-advice: the balance net of the advisory drain (ADR 0115
                // amendment — cash beyond the runway fill moves to brokerage).
                cash_type_after +=
                    a.balance_usd + a.rebalance.as_ref().map_or(0.0, |r| r.cash_move_usd);
            }
            AccountTypeYaml::Ucrp => {}
            AccountTypeYaml::Taxable | AccountTypeYaml::CaNonRegistered => {
                taxable_cash += a.cash_usd;
                reserved += a.rebalance.as_ref().map_or(0.0, |r| r.target_cash_usd);
            }
            _ => {
                if a.cash_usd > 0.005 {
                    trapped.push(TrappedCashView {
                        account: a.name.clone(),
                        usd: a.cash_usd,
                    });
                }
            }
        }
    }
    // Pair every cash-type drain with its destination: the SAME owner's
    // largest free taxable account. Never cross-spouse (a gift, ITA 74.1
    // attribution); an owner with no taxable account leaves the drain
    // unrouted rather than inventing a bad destination.
    let mut transfers = Vec::new();
    for (a, t) in accounts.iter().zip(types) {
        if !matches!(t, AccountTypeYaml::Cash) {
            continue;
        }
        let drain = a.rebalance.as_ref().map_or(0.0, |r| r.cash_move_usd);
        if drain >= -0.5 {
            continue;
        }
        let dest = accounts
            .iter()
            .zip(types)
            .filter(|(b, bt)| {
                matches!(
                    bt,
                    AccountTypeYaml::Taxable | AccountTypeYaml::CaNonRegistered
                ) && b.owner == a.owner
            })
            .max_by(|(x, _), (y, _)| {
                // Prefer a destination that shares the drained account's currency
                // so the move needs no FX conversion — this outranks the
                // largest-account consolidation heuristic (avoiding a real-world
                // conversion beats parking in the single biggest brokerage).
                // Largest free taxable account breaks the within-currency choice.
                let xs = x.currency == a.currency;
                let ys = y.currency == a.currency;
                xs.cmp(&ys).then(
                    x.balance_usd
                        .partial_cmp(&y.balance_usd)
                        .unwrap_or(std::cmp::Ordering::Equal),
                )
            });
        if let Some((b, _)) = dest {
            transfers.push(CashTransferView {
                from: a.name.clone(),
                to: b.name.clone(),
                usd: -drain,
            });
        }
    }

    let held_usd = cash_type + taxable_cash;
    let after_usd = cash_type_after + reserved;
    CashRunwayView {
        months,
        monthly_burn_usd,
        target_usd,
        held_usd,
        after_usd,
        surplus_usd: after_usd - target_usd,
        trapped,
        transfers,
    }
}

/// A per-account equity move smaller than this share of the account's balance is
/// reported as `hold` (no indicator) — keeps rounding-level deltas from reading
/// as a rebalance. One percentage point of the account.
const REBALANCE_EPS_PCT: f64 = 0.01;

/// Which household objective the rebalance recommendation serves (ADR 0114).
/// Both are the same joint solve to E*; they differ only in which key is
/// PRIMARY when attributing equity vs bonds across the two partners:
///
/// - `Wealth` — *maximize household wealth, consistent with redistribution.*
///   Tax tiers are primary (bonds → tax-deferred for everyone); owner net worth
///   is the within-tier tiebreak, so the less-wealthy partner holds equity only
///   where placement is tax-neutral (the ADR 0109 Policy 2 placement).
/// - `Redistribution` — *maximize redistribution between partners, consistent
///   with household wealth.* Owner is primary: the less-wealthy partner maxes
///   equity across ALL their non-cash accounts (catch-up), the bond burden
///   lands on the wealthier partner, and tax tiers place within each owner.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum RebalanceObjective {
    Wealth,
    #[default]
    Redistribution,
}

/// Enrich each [`AccountView`] with a [`RebalanceView`] for the target equity
/// fraction `e_star` (`[0, 1]`). `types` is index-aligned with `accounts` (both
/// in config order).
///
/// The overall target is `equity = e_star · W`, the remainder safe (bonds +
/// cash). Cash-type accounts and the UCRP pension accumulation are PINNED
/// (cash-only / not self-directed): they keep their current split, so the whole
/// equity target is solved over the freely-tradable accounts via the
/// [`AssetLocator`](tax_optimize::asset_location::AssetLocator) tax tiers
/// (equity → Roth → taxable → deferred; bonds → deferred → … → taxable). Cash
/// sitting inside a tradable brokerage account (e.g. IBKR broker cash) is treated
/// as investable and deployed; only cash-TYPE accounts stay in cash.
///
/// **Owner policy (household choice, ADR 0114).** `objective` picks which key is
/// primary — see [`RebalanceObjective`]. `Redistribution` deliberately overrides
/// tax-efficient placement for the less-wealthy partner (equity growth in their
/// tax-deferred is ordinary-taxed at withdrawal and misses the basis step-up) —
/// a priced preference, not a tax result, so it lives here as an explicit,
/// documented dial rather than in the tax engine. Under BOTH objectives each
/// owner's own equity/bond split lands in their most tax-efficient accounts;
/// single-owner households are objective-invariant.
///
/// **Cash runway (ADR 0115).** `runway_target_usd` is the plan's ADR 0087
/// buffer target. Whatever pinned cash-type accounts don't already cover is
/// RESERVED as `target_cash` in free TAXABLE accounts before the equity/bond
/// solve — wealthiest owner first (the runway is the most-senior tranche of
/// the safe leg, so the same 0114 owner rank answers cash; no per-objective
/// difference), within an owner preferring accounts that already hold cash
/// (fewest trades). Reserved dollars leave the locator's investable base, so
/// the attainable household equity cap becomes `min(E*·W, free − reserve)` —
/// the plan itself demands that cash. `0.0` ⇒ the reservation-free solve.
fn attach_rebalance(
    accounts: &mut [AccountView],
    types: &[AccountTypeYaml],
    e_star: f64,
    objective: RebalanceObjective,
    runway_target_usd: f64,
) {
    use rust_decimal::Decimal;
    use rust_decimal::prelude::FromPrimitive;
    use std::collections::BTreeMap;
    use tax_optimize::asset_location::{
        AccountInput, AllocationWeight, AssetLocator, TargetAllocation,
    };

    let w_total: f64 = accounts.iter().map(|a| a.balance_usd).sum();
    if w_total <= 0.0 {
        return;
    }
    let e_star = e_star.clamp(0.0, 1.0);
    let weight = |x: f64| {
        AllocationWeight::new(Decimal::from_f64(x).unwrap_or(Decimal::ZERO))
            .unwrap_or(AllocationWeight::zero())
    };

    // Pinned = cash-only accounts + the UCRP pension accumulation (not
    // self-directed). They hold their current allocation.
    let is_pinned = |t: AccountTypeYaml| matches!(t, AccountTypeYaml::Cash | AccountTypeYaml::Ucrp);

    // Owner equity-priority rank (0 = LEAST wealthy). Under `Equity` it is the
    // PRIMARY fill order; under `Wealth` it is the within-tier tiebreak.
    let owner_rank = owner_equity_priority_rank(accounts);

    // Free (tradable) account indices grouped by owner, least-wealthy first.
    // Pinned cash-type balances count toward the runway target as-held.
    let mut free_by_owner: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
    let mut pinned_equity = 0.0_f64;
    let mut cash_type_total = 0.0_f64;
    for (i, (a, t)) in accounts.iter().zip(types).enumerate() {
        if is_pinned(*t) {
            pinned_equity += a.equity_usd;
            if matches!(t, AccountTypeYaml::Cash) {
                cash_type_total += a.balance_usd;
            }
            continue;
        }
        let rank = owner_rank.get(&a.owner).copied().unwrap_or(0);
        free_by_owner.entry(rank).or_default().push(i);
    }

    let rank_of = |i: usize| owner_rank.get(&accounts[i].owner).copied().unwrap_or(0);

    // ADR 0115 runway reservation (doc comment above): shortfall not covered by
    // cash-type accounts, reserved in free taxable accounts wealthiest-first.
    let mut reserve: Vec<f64> = vec![0.0; accounts.len()];
    let mut shortfall = (runway_target_usd - cash_type_total).max(0.0);
    if shortfall > 0.0 {
        let mut order: Vec<usize> = free_by_owner
            .values()
            .flatten()
            .copied()
            .filter(|&i| {
                matches!(
                    types[i],
                    AccountTypeYaml::Taxable | AccountTypeYaml::CaNonRegistered
                )
            })
            .collect();
        order.sort_by(|&a, &b| {
            rank_of(b)
                .cmp(&rank_of(a))
                .then(
                    accounts[b]
                        .cash_usd
                        .partial_cmp(&accounts[a].cash_usd)
                        .unwrap_or(std::cmp::Ordering::Equal),
                )
                .then(a.cmp(&b))
        });
        for i in order {
            if shortfall <= 0.0 {
                break;
            }
            let r = shortfall.min(accounts[i].balance_usd);
            reserve[i] = r;
            shortfall -= r;
        }
    }
    // What the locator may place per free account, and its total.
    let invest: Vec<f64> = accounts
        .iter()
        .enumerate()
        .map(|(i, a)| a.balance_usd - reserve[i])
        .collect();
    let w_free: f64 = free_by_owner.values().flatten().map(|&i| invest[i]).sum();

    // All equity must live in the free accounts (pinned hold cash/bonds). Free
    // equity dollars = overall equity target minus any equity sitting in pinned
    // accounts (normally zero), capped at free investable capacity.
    let equity_target_free = (e_star * w_total - pinned_equity).clamp(0.0, w_free);

    // Per-account targets. Default every account to hold-at-current, then
    // overwrite the tradable ones up front: reserved runway cash (the locator
    // never emits cash for free accounts) plus zeroed equity/bond, which the
    // locator passes below fill in. Pinned keep their split.
    let mut target_eq: Vec<f64> = accounts.iter().map(|a| a.equity_usd).collect();
    let mut target_bd: Vec<f64> = accounts.iter().map(|a| a.bond_usd).collect();
    let mut target_cash: Vec<f64> = accounts.iter().map(|a| a.cash_usd).collect();
    for &i in free_by_owner.values().flatten() {
        target_eq[i] = 0.0;
        target_bd[i] = 0.0;
        target_cash[i] = reserve[i];
    }

    // Each locator pass is a (target, accounts) pair; results are applied to the
    // shared per-account target vectors. `Wealth` runs ONE pass over all free
    // accounts (tiers primary; owner rank rides the id's high bits so the
    // locator's `(tier, id)` sort tiebreaks within a tier). `Redistribution`
    // runs one pass PER OWNER, least-wealthy first, each against the household
    // equity budget remaining (owner primary; tiers place within the owner).
    // The locator sees only the INVESTABLE balance (net of any runway reserve)
    // and emits no cash for free accounts — brokerage cash beyond the reserve
    // is deployed. The config index rides in the id's low bits (recovered when
    // applying).
    let mut passes: Vec<(TargetAllocation, Vec<AccountInput>)> = Vec::new();
    match objective {
        RebalanceObjective::Wealth => {
            if w_free > 0.0 {
                let target = TargetAllocation {
                    equity: weight(equity_target_free / w_free),
                    bond: weight((w_free - equity_target_free) / w_free),
                    reit: AllocationWeight::zero(),
                    cash: AllocationWeight::zero(),
                };
                let mut inputs = Vec::new();
                for (rank, idxs) in &free_by_owner {
                    for &i in idxs {
                        inputs.push(AccountInput {
                            id: AccountId::from_path_local(*rank, i as u64),
                            balance: Currency::<USD>::from_f64(invest[i]),
                            account_type: AccountType::from(types[i]),
                        });
                    }
                }
                passes.push((target, inputs));
            }
        }
        RebalanceObjective::Redistribution => {
            // Greedy owner-primary fill: each owner takes as much of the
            // remaining household equity budget as their free capacity holds;
            // the remainder of their balance is bonds, so the bond burden lands
            // on the wealthier partner. Weights are fractions of the OWNER
            // investable total.
            let mut equity_left = equity_target_free;
            for indices in free_by_owner.values() {
                let w_owner: f64 = indices.iter().map(|&i| invest[i]).sum();
                if w_owner <= 0.0 {
                    continue;
                }
                let eq_owner = equity_left.min(w_owner);
                equity_left -= eq_owner;
                let target = TargetAllocation {
                    equity: weight(eq_owner / w_owner),
                    bond: weight((w_owner - eq_owner) / w_owner),
                    reit: AllocationWeight::zero(),
                    cash: AllocationWeight::zero(),
                };
                let inputs = indices
                    .iter()
                    .map(|&i| AccountInput {
                        id: AccountId::from_path_local(0, i as u64),
                        balance: Currency::<USD>::from_f64(invest[i]),
                        account_type: AccountType::from(types[i]),
                    })
                    .collect();
                passes.push((target, inputs));
            }
        }
    }
    // ADR 0115 amendment — per-account advisory cash moves. Cash-type
    // accounts: fill the runway target across them wealthiest-owner-first,
    // larger balances first (consolidates the runway and drains the tail into
    // brokerage); the move is `fill − balance` (≤ 0). Free accounts: the move
    // is `recommended cash − current cash` (deploy idle brokerage cash /
    // raise a reserve). Advisory only — targets and conservation untouched.
    // No declared runway (target 0) ⇒ no cash-type moves: absent a policy the
    // tab must not advise draining the household's bank accounts.
    let mut cash_move: Vec<f64> = vec![0.0; accounts.len()];
    if runway_target_usd > 0.0 {
        let mut cash_idx: Vec<usize> = types
            .iter()
            .enumerate()
            .filter(|(_, t)| matches!(t, AccountTypeYaml::Cash))
            .map(|(i, _)| i)
            .collect();
        // ADR 0115 currency amendment: does each cash account's owner hold an
        // investable brokerage (taxable / non-registered) in the SAME currency?
        // If so its excess invests WITHOUT converting; if not, draining it would
        // force an FX conversion. We hold the convertible-only cash as runway and
        // drain the cash that invests cleanly — so a CAD account isn't sold to
        // fund a USD brokerage while USD cash sits idle. (FX is modeled
        // frictionless, so this changes only WHICH same-value dollars move, never
        // the household's equity/bond targets or the runway total.)
        let same_ccy_brokerage: Vec<bool> = accounts
            .iter()
            .map(|ai| {
                accounts.iter().zip(types).any(|(b, bt)| {
                    matches!(
                        bt,
                        AccountTypeYaml::Taxable | AccountTypeYaml::CaNonRegistered
                    ) && b.owner == ai.owner
                        && b.currency == ai.currency
                })
            })
            .collect();
        cash_idx.sort_by(|&a, &b| {
            rank_of(b)
                .cmp(&rank_of(a))
                // Mismatched-currency cash (no same-ccy brokerage → false) fills
                // the runway FIRST, so the matchable cash is left to drain.
                .then(same_ccy_brokerage[a].cmp(&same_ccy_brokerage[b]))
                .then(
                    accounts[b]
                        .balance_usd
                        .partial_cmp(&accounts[a].balance_usd)
                        .unwrap_or(std::cmp::Ordering::Equal),
                )
                .then(accounts[a].name.cmp(&accounts[b].name))
        });
        let mut left = runway_target_usd;
        for &i in &cash_idx {
            let fill = left.min(accounts[i].balance_usd);
            left -= fill;
            cash_move[i] = fill - accounts[i].balance_usd;
        }
    }

    for (target, inputs) in &passes {
        for entry in AssetLocator::locate(target, inputs) {
            let i = (entry.account_id.as_uuid().as_u128() & 0xFFFF_FFFF_FFFF_FFFF) as usize;
            let amt = entry.amount.to_f64_lossy();
            match entry.asset_class {
                AssetClass::Equity => target_eq[i] += amt,
                AssetClass::Bond | AssetClass::Reit => target_bd[i] += amt,
                AssetClass::Cash => target_cash[i] += amt,
            }
        }
    }

    // Free accounts' advisory cash move falls out of the solve: recommended
    // cash (reserve or zero) minus the brokerage cash currently held.
    for &i in free_by_owner.values().flatten() {
        cash_move[i] = target_cash[i] - accounts[i].cash_usd;
    }

    for (i, a) in accounts.iter_mut().enumerate() {
        let bal = a.balance_usd;
        let cur_eq_pct = if bal > 0.0 { a.equity_usd / bal } else { 0.0 };
        let tgt_eq_pct = if bal > 0.0 { target_eq[i] / bal } else { 0.0 };
        let pinned = is_pinned(types[i]);
        let direction = if pinned || (tgt_eq_pct - cur_eq_pct).abs() < REBALANCE_EPS_PCT {
            "hold"
        } else if tgt_eq_pct > cur_eq_pct {
            "increase"
        } else {
            "decrease"
        };
        a.rebalance = Some(RebalanceView {
            target_equity_usd: target_eq[i],
            target_bond_usd: target_bd[i],
            target_cash_usd: target_cash[i],
            target_equity_pct: tgt_eq_pct,
            current_equity_pct: cur_eq_pct,
            delta_equity_usd: target_eq[i] - a.equity_usd,
            direction: direction.to_string(),
            pinned,
            cash_move_usd: cash_move[i],
        });
    }
}

/// Rank owners by total net worth across ALL their accounts, LEAST-wealthy first
/// (rank 0). Ties break by owner name for determinism. Under
/// [`RebalanceObjective::Redistribution`] this is the PRIMARY fill order (the
/// less-wealthy partner maxes equity, catch-up); under
/// [`RebalanceObjective::Wealth`] it is the within-tier tiebreak (ADR 0114).
fn owner_equity_priority_rank(accounts: &[AccountView]) -> HashMap<String, u64> {
    let mut totals: HashMap<String, f64> = HashMap::new();
    for a in accounts {
        *totals.entry(a.owner.clone()).or_insert(0.0) += a.balance_usd;
    }
    let mut owners: Vec<(String, f64)> = totals.into_iter().collect();
    // Least-wealthy first; tiebreak by name for determinism.
    owners.sort_by(|a, b| {
        a.1.partial_cmp(&b.1)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.0.cmp(&b.0))
    });
    owners
        .into_iter()
        .enumerate()
        .map(|(rank, (owner, _))| (owner, rank as u64))
        .collect()
}

/// Human-readable label for an account type (the `type:` YAML enum). Used only
/// for display in the OPTIMIZE tab.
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

    /// Minimal AccountView for rebalance tests: name, current split, no lots.
    fn av(name: &str, equity: f64, bond: f64, cash: f64) -> AccountView {
        AccountView {
            name: name.to_string(),
            owner: "t".to_string(),
            account_type: "x".to_string(),
            unrestricted_funding: true,
            balance_usd: equity + bond + cash,
            equity_usd: equity,
            bond_usd: bond,
            cash_usd: cash,
            lot_backed: false,
            security_classes: None,
            rebalance: None,
            currency: "usd".to_string(),
            native_balance: None,
        }
    }

    // Property harness (proptest, replacing the earlier fixed-seed LCG sweep so
    // failures SHRINK to a minimal roster; deterministic replay comes from the
    // committed regression file if one ever appears). One generated account:
    // (kind roll, balance, equity fraction, owner flag).
    fn arb_account() -> impl proptest::strategy::Strategy<Value = (u8, f64, f64, bool)> {
        use proptest::prelude::*;
        (0u8..6, 5_000.0..2_000_000.0f64, 0.0..=1.0f64, any::<bool>())
    }

    /// Materialize a generated roster. Roll 0 ⇒ pinned all-cash account,
    /// roll 1 ⇒ pinned all-bond UCRP (so pinned_equity stays 0 and the equity
    /// expectation below is the clean min-formula); other rolls draw from the
    /// free-account type pool with a random equity/bond split.
    fn build_roster(spec: &[(u8, f64, f64, bool)]) -> (Vec<AccountView>, Vec<AccountTypeYaml>) {
        use AccountTypeYaml as T;
        let pool = [
            T::RothIra,
            T::Taxable,
            T::Plan457b,
            T::CaNonRegistered,
            T::TraditionalIra,
        ];
        let mut accts = Vec::new();
        let mut types = Vec::new();
        for (i, &(roll, bal, ef, is_member_a)) in spec.iter().enumerate() {
            let (t, mut a) = match roll {
                0 => (T::Cash, av(&format!("cash{i}"), 0.0, 0.0, bal)),
                1 => (T::Ucrp, av(&format!("ucrp{i}"), 0.0, bal, 0.0)),
                r => {
                    let tt = pool[(r as usize - 2) % pool.len()];
                    (tt, av(&format!("acct{i}"), bal * ef, bal * (1.0 - ef), 0.0))
                }
            };
            a.owner = if is_member_a { "member_a" } else { "member_b" }.to_string();
            accts.push(a);
            types.push(t);
        }
        (accts, types)
    }

    proptest::proptest! {
        /// The one integrated ruleset, property-checked over random rosters,
        /// E*, and runway targets, under BOTH objectives (ADR 0109/0114/0115):
        /// (a) every dollar conserved (per-account target eq+bond+cash ==
        /// balance; total == W); (b) household equity == min(E*W, free
        /// capacity - runway reserve); (c) pinned accounts never move; (d) the
        /// reserve == min(shortfall, free taxable capacity), parked ONLY in
        /// taxable accounts; (e) cash-type accounts only ever DRAIN, exactly
        /// down to the min(target, cash capacity) fill, and never without a
        /// declared target; (f) every drain whose owner holds a free taxable
        /// account pairs with exactly ONE transfer of the same magnitude
        /// routed to that owner's LARGEST taxable (never cross-spouse), and no
        /// transfer exists without its drain; (g) the whole cash lane -- moves
        /// and CashRunwayView alike -- is byte-identical across the
        /// wealth and redistribution modes.
        #[test]
        fn prop_rebalance_ruleset_invariants(
            spec in proptest::collection::vec(arb_account(), 3..10),
            e_star in 0.05..0.95f64,
            runway_target in proptest::prop_oneof![
                proptest::strategy::Just(0.0f64),
                0.0..1_000_000.0f64,
            ],
        ) {
            use AccountTypeYaml as T;
            let mut lanes = Vec::new();
            for objective in [
                RebalanceObjective::Wealth,
                RebalanceObjective::Redistribution,
            ] {
                let (mut accts, types) = build_roster(&spec);
                let pinned_before: Vec<(f64, f64, f64)> = accts
                    .iter()
                    .zip(&types)
                    .filter(|(_, t)| matches!(t, T::Cash | T::Ucrp))
                    .map(|(a, _)| (a.equity_usd, a.bond_usd, a.cash_usd))
                    .collect();

                attach_rebalance(&mut accts, &types, e_star, objective, runway_target);

                let w: f64 = accts.iter().map(|a| a.balance_usd).sum();
                let w_free: f64 = accts
                    .iter()
                    .zip(&types)
                    .filter(|(_, t)| !matches!(t, T::Cash | T::Ucrp))
                    .map(|(a, _)| a.balance_usd)
                    .sum();
                let cash_type: f64 = accts
                    .iter()
                    .zip(&types)
                    .filter(|(_, t)| matches!(t, T::Cash))
                    .map(|(a, _)| a.balance_usd)
                    .sum();
                let taxable_cap: f64 = accts
                    .iter()
                    .zip(&types)
                    .filter(|(_, t)| matches!(t, T::Taxable | T::CaNonRegistered))
                    .map(|(a, _)| a.balance_usd)
                    .sum();
                let expected_reserve =
                    (runway_target - cash_type).max(0.0).min(taxable_cap);

                // (a) conservation, (d) reserve placement, (e) drains.
                let mut teq = 0.0;
                let mut total = 0.0;
                let mut free_cash = 0.0;
                let mut cash_fill = 0.0;
                for (a, t) in accts.iter().zip(&types) {
                    let r = a.rebalance.as_ref().unwrap();
                    let s = r.target_equity_usd + r.target_bond_usd + r.target_cash_usd;
                    proptest::prop_assert!(
                        (s - a.balance_usd).abs() < 1.0,
                        "per-account conservation: {} vs {}",
                        s,
                        a.balance_usd
                    );
                    teq += r.target_equity_usd;
                    total += s;
                    if !matches!(t, T::Cash | T::Ucrp) {
                        free_cash += r.target_cash_usd;
                        proptest::prop_assert!(
                            matches!(t, T::Taxable | T::CaNonRegistered)
                                || r.target_cash_usd < 1.0,
                            "runway cash may only sit in taxable accounts, found {} in {:?}",
                            r.target_cash_usd,
                            t
                        );
                    }
                    if matches!(t, T::Cash) {
                        proptest::prop_assert!(
                            r.cash_move_usd <= 1e-9,
                            "cash-type move must be <= 0, got {}",
                            r.cash_move_usd
                        );
                        if runway_target == 0.0 {
                            proptest::prop_assert_eq!(
                                r.cash_move_usd,
                                0.0,
                                "no runway policy => no bank-drain advice"
                            );
                        }
                        cash_fill += a.balance_usd + r.cash_move_usd;
                    }
                }
                proptest::prop_assert!(
                    (total - w).abs() < 1.0,
                    "total conservation: {} vs {}",
                    total,
                    w
                );
                proptest::prop_assert!(
                    (free_cash - expected_reserve).abs() < 1.0,
                    "reserved cash {} != min(shortfall, taxable) {}",
                    free_cash,
                    expected_reserve
                );
                if runway_target > 0.0 {
                    let expected_fill = runway_target.min(cash_type);
                    proptest::prop_assert!(
                        (cash_fill - expected_fill).abs() < 1.0,
                        "cash-type fill {} != min(target, cash-type) {}",
                        cash_fill,
                        expected_fill
                    );
                }

                // (b) household equity lands on the capped E* exactly.
                let expected_eq = (e_star * w).min(w_free - expected_reserve);
                proptest::prop_assert!(
                    (teq - expected_eq).abs() < 1.0,
                    "household equity {} != min(E*W, free - reserve) {} (E*={})",
                    teq,
                    expected_eq,
                    e_star
                );

                // (c) pinned accounts unchanged.
                let pinned_after: Vec<(f64, f64, f64)> = accts
                    .iter()
                    .zip(&types)
                    .filter(|(_, t)| matches!(t, T::Cash | T::Ucrp))
                    .map(|(a, _)| {
                        let r = a.rebalance.as_ref().unwrap();
                        (r.target_equity_usd, r.target_bond_usd, r.target_cash_usd)
                    })
                    .collect();
                proptest::prop_assert_eq!(
                    pinned_before,
                    pinned_after,
                    "pinned accounts must not move"
                );

                // (f) drain <-> transfer pairing.
                let lane = cash_runway_view(&accts, &types, 12.0, 1.0, runway_target);
                for (a, t) in accts.iter().zip(&types) {
                    if !matches!(t, T::Cash) {
                        continue;
                    }
                    let drain = a.rebalance.as_ref().unwrap().cash_move_usd;
                    let matching: Vec<_> =
                        lane.transfers.iter().filter(|x| x.from == a.name).collect();
                    if drain < -0.5 {
                        let owner_taxable = accts.iter().zip(&types).any(|(b, bt)| {
                            matches!(bt, T::Taxable | T::CaNonRegistered)
                                && b.owner == a.owner
                        });
                        if owner_taxable {
                            proptest::prop_assert_eq!(
                                matching.len(),
                                1,
                                "one transfer per routed drain"
                            );
                            proptest::prop_assert!(
                                (matching[0].usd + drain).abs() < 0.01,
                                "transfer {} must equal drain {}",
                                matching[0].usd,
                                -drain
                            );
                            let dest_owner = accts
                                .iter()
                                .find(|b| b.name == matching[0].to)
                                .map(|b| b.owner.clone());
                            proptest::prop_assert_eq!(
                                dest_owner,
                                Some(a.owner.clone()),
                                "never route a transfer cross-spouse"
                            );
                        } else {
                            proptest::prop_assert!(
                                matching.is_empty(),
                                "no same-owner taxable => drain stays unrouted"
                            );
                        }
                    } else {
                        proptest::prop_assert!(
                            matching.is_empty(),
                            "no transfer without a drain"
                        );
                    }
                }

                lanes.push((
                    serde_json::to_value(&lane).unwrap(),
                    accts
                        .iter()
                        .map(|a| {
                            let r = a.rebalance.as_ref().unwrap();
                            (r.cash_move_usd, r.target_cash_usd)
                        })
                        .collect::<Vec<_>>(),
                ));
            }

            // (g) the cash lane is objective-invariant: the wealth and
            // redistribution runs must agree byte-for-byte on the lane view
            // and on every per-account cash field.
            proptest::prop_assert_eq!(&lanes[0].0, &lanes[1].0, "lane view differs by objective");
            proptest::prop_assert_eq!(&lanes[0].1, &lanes[1].1, "cash moves differ by objective");
        }
    }

    #[test]
    fn attach_rebalance_places_tax_efficiently_to_e_star() {
        use AccountTypeYaml as T;
        // Single owner ⇒ objective-invariant (ADR 0114): assert BOTH modes.
        for objective in [
            RebalanceObjective::Wealth,
            RebalanceObjective::Redistribution,
        ] {
            // Roth all-bond, taxable all-equity, 457b all-bond, cash pinned.
            let mut accts = vec![
                av("roth", 0.0, 100_000.0, 0.0),
                av("taxable", 100_000.0, 0.0, 0.0),
                av("457b", 0.0, 100_000.0, 0.0),
                av("cash", 0.0, 0.0, 50_000.0),
            ];
            let types = vec![T::RothIra, T::Taxable, T::Plan457b, T::Cash];
            attach_rebalance(&mut accts, &types, 0.5, objective, 0.0);

            let r = |i: usize| accts[i].rebalance.as_ref().unwrap();
            // Overall equity lands on E* · W = 0.5 · 350k = 175k.
            let total_eq: f64 = accts.iter().map(r_target_eq).sum();
            assert!(
                (total_eq - 175_000.0).abs() < 1.0,
                "overall equity = {total_eq} ({objective:?})"
            );

            // Roth is the top equity tier → filled with equity first → increase to 100%.
            assert_eq!(r(0).direction, "increase");
            assert!((r(0).target_equity_pct - 1.0).abs() < 1e-6);
            // 457b is the top bond tier → stays all bond → hold.
            assert_eq!(r(2).direction, "hold");
            assert!(r(2).target_equity_usd.abs() < 1.0);
            // Taxable absorbs the remainder → drops below 100% equity → decrease.
            assert_eq!(r(1).direction, "decrease");
            assert!(r(1).target_equity_pct < 1.0);
            // Cash is pinned: fixed, hold, unchanged.
            assert!(r(3).pinned);
            assert_eq!(r(3).direction, "hold");
            assert!((r(3).target_cash_usd - 50_000.0).abs() < 1e-6);
        }
    }

    fn r_target_eq(a: &AccountView) -> f64 {
        a.rebalance
            .as_ref()
            .map(|r| r.target_equity_usd)
            .unwrap_or(0.0)
    }

    #[test]
    fn attach_rebalance_gives_equity_to_less_wealthy_owner() {
        use AccountTypeYaml as T;
        // Catch-up on same-tier accounts holds under BOTH objectives: the
        // LESS-wealthy owner's taxable fills with equity first, bonds overflow
        // into the WEALTHIER owner's. Poorer owner starts all-bond, wealthier
        // all-equity, to make the moves visible.
        for objective in [
            RebalanceObjective::Wealth,
            RebalanceObjective::Redistribution,
        ] {
            let mut accts = vec![
                av("rich_taxable", 800_000.0, 0.0, 0.0),
                av("poor_taxable", 0.0, 200_000.0, 0.0),
            ];
            accts[0].owner = "rich".to_string();
            accts[1].owner = "poor".to_string();
            let types = vec![T::Taxable, T::Taxable];
            attach_rebalance(&mut accts, &types, 0.5, objective, 0.0); // equity target 500k of 1M
            let rich = accts[0].rebalance.as_ref().unwrap();
            let poor = accts[1].rebalance.as_ref().unwrap();
            // Poorer owner's $200k all goes to equity (100%); the wealthier owner
            // holds the remaining $300k equity + all $500k bonds (37.5% equity).
            assert!(
                (poor.target_equity_usd - 200_000.0).abs() < 1.0,
                "poor equity = {} ({objective:?})",
                poor.target_equity_usd
            );
            assert!((poor.target_equity_pct - 1.0).abs() < 1e-6);
            assert_eq!(poor.direction, "increase");
            assert!(rich.target_equity_pct < poor.target_equity_pct);
            assert_eq!(rich.direction, "decrease");
        }
    }

    #[test]
    fn attach_rebalance_wealth_mode_keeps_tax_tiers_primary() {
        use AccountTypeYaml as T;
        // Wealth objective (ADR 0109 Policy 2 placement): tax tiers stay primary,
        // so the poorer owner's 457(b) holds BONDS (bonds → deferred first) even
        // though the equity objective would flip it. Owner rank still tiebreaks
        // within the taxable tier: the poorer taxable fills with equity first.
        let mut accts = vec![
            av("rich_taxable", 800_000.0, 0.0, 0.0),
            av("poor_457b", 0.0, 150_000.0, 0.0),
            av("poor_taxable", 50_000.0, 0.0, 0.0),
        ];
        accts[0].owner = "rich".to_string();
        accts[1].owner = "poor".to_string();
        accts[2].owner = "poor".to_string();
        let types = vec![T::Taxable, T::Plan457b, T::Taxable];
        attach_rebalance(&mut accts, &types, 0.5, RebalanceObjective::Wealth, 0.0); // equity budget 500k of 1M
        let r = |i: usize| accts[i].rebalance.as_ref().unwrap();
        // Tier primacy: the 457(b) takes the bond leg first.
        assert!(
            r(1).target_equity_usd.abs() < 1.0,
            "poor 457(b) equity = {} (should hold bonds)",
            r(1).target_equity_usd
        );
        // Within the taxable tier the poorer owner gets equity priority (100%);
        // the wealthier taxable holds the rest: 450k equity + 350k bonds.
        assert!((r(2).target_equity_pct - 1.0).abs() < 1e-6);
        assert!((r(0).target_equity_usd - 450_000.0).abs() < 1.0);
        assert!((r(0).target_bond_usd - 350_000.0).abs() < 1.0);
    }

    #[test]
    fn attach_rebalance_owner_primacy_overrides_tax_tiers() {
        use AccountTypeYaml as T;
        // Owner is PRIMARY (ADR 0114): the poorer owner's 457(b) holds EQUITY —
        // overriding the bonds→deferred tax tier — because the household bond
        // burden belongs to the wealthier owner.
        let mut accts = vec![
            av("rich_taxable", 800_000.0, 0.0, 0.0),
            av("poor_457b", 0.0, 150_000.0, 0.0),
            av("poor_taxable", 50_000.0, 0.0, 0.0),
        ];
        accts[0].owner = "rich".to_string();
        accts[1].owner = "poor".to_string();
        accts[2].owner = "poor".to_string();
        let types = vec![T::Taxable, T::Plan457b, T::Taxable];
        attach_rebalance(
            &mut accts,
            &types,
            0.5,
            RebalanceObjective::Redistribution,
            0.0,
        ); // equity budget 500k of 1M
        let r = |i: usize| accts[i].rebalance.as_ref().unwrap();
        // The poorer owner's ENTIRE $200k — 457(b) included — goes to equity.
        assert!(
            (r(1).target_equity_pct - 1.0).abs() < 1e-6,
            "poor 457(b) equity = {}",
            r(1).target_equity_pct
        );
        assert!((r(2).target_equity_pct - 1.0).abs() < 1e-6);
        // The wealthier owner absorbs the bond burden: $300k equity, $500k bonds.
        assert!((r(0).target_equity_usd - 300_000.0).abs() < 1.0);
        assert!((r(0).target_bond_usd - 500_000.0).abs() < 1.0);
    }

    #[test]
    fn attach_rebalance_spilled_bonds_stay_tax_efficient_within_owner() {
        use AccountTypeYaml as T;
        // E* so low that even the poorest owner must hold bonds. WITHIN that
        // owner the locator still places tax-efficiently: bonds land in their
        // 457(b) first, the remaining equity budget in their taxable.
        let mut accts = vec![
            av("rich_taxable", 800_000.0, 0.0, 0.0),
            av("poor_457b", 100_000.0, 0.0, 0.0),
            av("poor_taxable", 0.0, 100_000.0, 0.0),
        ];
        accts[0].owner = "rich".to_string();
        accts[1].owner = "poor".to_string();
        accts[2].owner = "poor".to_string();
        let types = vec![T::Taxable, T::Plan457b, T::Taxable];
        attach_rebalance(
            &mut accts,
            &types,
            0.1,
            RebalanceObjective::Redistribution,
            0.0,
        ); // equity budget 100k of 1M
        let r = |i: usize| accts[i].rebalance.as_ref().unwrap();
        // Poor owner: $100k equity in taxable, $100k bonds in the 457(b).
        assert!((r(2).target_equity_pct - 1.0).abs() < 1e-6);
        assert!(
            r(1).target_equity_usd.abs() < 1.0,
            "poor 457(b) holds bonds"
        );
        // Rich owner: no equity budget left → all bonds.
        assert!(r(0).target_equity_usd.abs() < 1.0);
    }

    #[test]
    fn attach_rebalance_pins_ucrp() {
        use AccountTypeYaml as T;
        // UCRP is not self-directed → pinned at its current split even though the
        // tax-efficient target would otherwise fill a deferred account with bonds.
        for objective in [
            RebalanceObjective::Wealth,
            RebalanceObjective::Redistribution,
        ] {
            let mut accts = vec![
                av("taxable", 100_000.0, 0.0, 0.0),
                av("ucrp", 40_000.0, 10_000.0, 0.0),
            ];
            let types = vec![T::Taxable, T::Ucrp];
            attach_rebalance(&mut accts, &types, 0.8, objective, 0.0);
            let ucrp = accts[1].rebalance.as_ref().unwrap();
            assert!(ucrp.pinned);
            assert_eq!(ucrp.direction, "hold");
            assert!((ucrp.target_equity_usd - 40_000.0).abs() < 1e-6);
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

    /// ADR 0115: the runway shortfall (target − cash-type coverage) is reserved
    /// as cash in the WEALTHIEST owner's taxable account — the most-senior
    /// tranche of the safe leg — never the poorer partner's taxable and never a
    /// registered account. Identical under both objectives.
    #[test]
    fn runway_shortfall_reserved_in_wealthiest_taxable() {
        use AccountTypeYaml as T;
        for objective in [
            RebalanceObjective::Wealth,
            RebalanceObjective::Redistribution,
        ] {
            let mut accts = vec![
                av("rich_taxable", 600_000.0, 0.0, 0.0),
                av("rich_ira", 0.0, 200_000.0, 0.0),
                av("poor_taxable", 100_000.0, 0.0, 0.0),
                av("bank", 0.0, 0.0, 40_000.0),
            ];
            accts[0].owner = "rich".to_string();
            accts[1].owner = "rich".to_string();
            accts[2].owner = "poor".to_string();
            accts[3].owner = "rich".to_string();
            let types = vec![T::Taxable, T::TraditionalIra, T::Taxable, T::Cash];
            // Target $100k; the bank covers $40k ⇒ $60k reserved in rich_taxable.
            attach_rebalance(&mut accts, &types, 0.6, objective, 100_000.0);
            let r = |i: usize| accts[i].rebalance.as_ref().unwrap();
            assert!(
                (r(0).target_cash_usd - 60_000.0).abs() < 1.0,
                "wealthiest taxable holds the $60k reserve, got {} ({objective:?})",
                r(0).target_cash_usd
            );
            assert!(
                r(2).target_cash_usd < 1.0,
                "poorer partner's taxable holds no runway ({objective:?})"
            );
            assert!(
                r(1).target_cash_usd < 1.0,
                "registered account holds no cash ({objective:?})"
            );
            // The reserved account still conserves: eq + bond + cash == balance.
            let s0 = r(0).target_equity_usd + r(0).target_bond_usd + r(0).target_cash_usd;
            assert!(
                (s0 - 600_000.0).abs() < 1.0,
                "conservation on reserved acct"
            );
        }
    }

    /// ADR 0115: cash-type accounts beyond the target reserve nothing — the
    /// excess surfaces as lane surplus, and brokerage cash in free accounts is
    /// still fully deployed (target cash 0 outside reserves).
    #[test]
    fn runway_surplus_reserves_nothing() {
        use AccountTypeYaml as T;
        let mut accts = vec![
            av("taxable", 100_000.0, 0.0, 50_000.0),
            av("bank", 0.0, 0.0, 200_000.0),
        ];
        let types = vec![T::Taxable, T::Cash];
        attach_rebalance(
            &mut accts,
            &types,
            0.5,
            RebalanceObjective::Redistribution,
            100_000.0,
        );
        let taxable = accts[0].rebalance.as_ref().unwrap();
        assert!(
            taxable.target_cash_usd < 1.0,
            "no reservation when cash-type already covers the target; got {}",
            taxable.target_cash_usd
        );
        // The excess $100k reads as an advisory drain on the bank (ADR 0115
        // amendment), and the taxable's $50k idle brokerage cash as a deploy.
        let bank = accts[1].rebalance.as_ref().unwrap();
        assert!(
            (bank.cash_move_usd + 100_000.0).abs() < 1.0,
            "bank drains the excess: {}",
            bank.cash_move_usd
        );
        assert!(
            (taxable.cash_move_usd + 50_000.0).abs() < 1.0,
            "idle brokerage cash deploys: {}",
            taxable.cash_move_usd
        );
    }

    /// ADR 0115 amendment: the runway fill consolidates wealthiest-owner-first,
    /// larger balances first — so the drain lands on the TAIL (the poorer
    /// owner's smaller account), and a taxable reserve reads as a positive move.
    #[test]
    fn runway_fill_drains_the_tail_cash_account() {
        use AccountTypeYaml as T;
        let mut accts = vec![
            av("rich_taxable", 500_000.0, 0.0, 0.0),
            av("rich_bank_big", 0.0, 0.0, 140_000.0),
            av("rich_bank_small", 0.0, 0.0, 10_000.0),
            av("poor_bank", 0.0, 0.0, 20_000.0),
        ];
        accts[0].owner = "rich".to_string();
        accts[1].owner = "rich".to_string();
        accts[2].owner = "rich".to_string();
        accts[3].owner = "poor".to_string();
        let types = vec![T::Taxable, T::Cash, T::Cash, T::Cash];
        // Target $155k: rich_bank_big 140k + rich_bank_small 10k fill first
        // (wealthiest owner, balance desc), poor_bank keeps 5k → drains 15k.
        attach_rebalance(
            &mut accts,
            &types,
            0.5,
            RebalanceObjective::Redistribution,
            155_000.0,
        );
        let mv = |i: usize| accts[i].rebalance.as_ref().unwrap().cash_move_usd;
        assert!(mv(1).abs() < 1.0, "big bank holds: {}", mv(1));
        assert!(mv(2).abs() < 1.0, "small rich bank holds: {}", mv(2));
        assert!(
            (mv(3) + 15_000.0).abs() < 1.0,
            "poor bank drains the tail: {}",
            mv(3)
        );
    }

    /// ADR 0115 amendment: every cash drain pairs with a + destination — the
    /// SAME owner's largest taxable account; a drain whose owner holds no
    /// taxable account stays unrouted (never advise a cross-spouse transfer).
    #[test]
    fn cash_runway_transfers_route_to_same_owner_largest_taxable() {
        use AccountTypeYaml as T;
        let mut accts = vec![
            av("a_taxable_big", 300_000.0, 0.0, 0.0),
            av("a_taxable_small", 50_000.0, 0.0, 0.0),
            av("a_bank", 0.0, 0.0, 80_000.0),
            av("b_bank", 0.0, 0.0, 40_000.0),
        ];
        accts[0].owner = "a".to_string();
        accts[1].owner = "a".to_string();
        accts[2].owner = "a".to_string();
        accts[3].owner = "b".to_string();
        let types = vec![T::Taxable, T::Taxable, T::Cash, T::Cash];
        // Target $60k. Owner a is wealthier, so a_bank fills first (keeps
        // $60k, drains $20k); b_bank drains everything but has no taxable
        // destination — unrouted, not cross-spouse.
        attach_rebalance(
            &mut accts,
            &types,
            0.5,
            RebalanceObjective::Wealth,
            60_000.0,
        );
        let v = cash_runway_view(&accts, &types, 6.0, 10_000.0, 60_000.0);
        assert_eq!(v.transfers.len(), 1, "b's drain must stay unrouted");
        assert_eq!(v.transfers[0].from, "a_bank");
        assert_eq!(v.transfers[0].to, "a_taxable_big");
        assert!((v.transfers[0].usd - 20_000.0).abs() < 1.0);
    }

    /// ADR 0115 currency amendment: given a same-owner USD and CAD cash account
    /// and a USD-only brokerage, the runway holds the CAD cash (can't invest it
    /// without converting) and drains the USD cash into the USD brokerage — no
    /// FX conversion. Without the amendment the larger balance would be held and
    /// the CAD cash sold to fund a USD account.
    #[test]
    fn runway_drains_matched_currency_and_holds_mismatched() {
        use AccountTypeYaml as T;
        for objective in [
            RebalanceObjective::Wealth,
            RebalanceObjective::Redistribution,
        ] {
            let mut accts = vec![
                av("usd_bank", 0.0, 0.0, 30_000.0),
                av("cad_bank", 0.0, 0.0, 20_000.0),
                av("usd_broker", 100_000.0, 0.0, 0.0),
            ];
            for a in &mut accts {
                a.owner = "o".to_string();
            }
            accts[1].currency = "cad".to_string();
            let types = vec![T::Cash, T::Cash, T::Taxable];
            // Target $35k of $50k cash ⇒ $15k must drain. The USD bank matches
            // the USD broker (drain, no conversion); the CAD bank is held.
            attach_rebalance(&mut accts, &types, 0.5, objective, 35_000.0);
            let mv = |i: usize| accts[i].rebalance.as_ref().unwrap().cash_move_usd;
            assert!(
                mv(1).abs() < 1.0,
                "CAD cash is held as runway (no conversion): {} ({objective:?})",
                mv(1)
            );
            assert!(
                (mv(0) + 15_000.0).abs() < 1.0,
                "USD cash drains into the USD broker: {} ({objective:?})",
                mv(0)
            );
        }
    }

    /// ADR 0115 currency amendment: a drain pairs with a same-currency brokerage
    /// even when a larger different-currency brokerage exists — routing to the
    /// bigger account isn't worth an FX conversion.
    #[test]
    fn cash_drain_prefers_same_currency_destination_over_larger() {
        use AccountTypeYaml as T;
        let mut accts = vec![
            av("cad_bank", 0.0, 0.0, 50_000.0),
            av("cad_broker", 40_000.0, 0.0, 0.0),
            av("usd_broker", 100_000.0, 0.0, 0.0),
        ];
        for a in &mut accts {
            a.owner = "o".to_string();
        }
        accts[0].currency = "cad".to_string();
        accts[1].currency = "cad".to_string();
        let types = vec![T::Cash, T::Taxable, T::Taxable];
        // Target $30k ⇒ the CAD bank drains $20k. It should land in the CAD
        // broker (same currency) though the USD broker is 2.5× larger.
        attach_rebalance(
            &mut accts,
            &types,
            0.5,
            RebalanceObjective::Wealth,
            30_000.0,
        );
        let v = cash_runway_view(&accts, &types, 6.0, 5_000.0, 30_000.0);
        assert_eq!(v.transfers.len(), 1);
        assert_eq!(v.transfers[0].from, "cad_bank");
        assert_eq!(
            v.transfers[0].to, "cad_broker",
            "drain routes to the same-currency brokerage, not the larger USD one"
        );
        assert!((v.transfers[0].usd - 20_000.0).abs() < 1.0);
    }

    /// The lane view (ADR 0115): `held` = cash-type balances + taxable
    /// brokerage cash; `after` = cash-type + the solve's reserves; registered
    /// cash lands in `trapped`, not in `held`.
    #[test]
    fn cash_runway_view_reconciles_and_flags_trapped() {
        use AccountTypeYaml as T;
        let mut accts = vec![
            av("taxable", 80_000.0, 0.0, 20_000.0),
            av("ira", 0.0, 40_000.0, 10_000.0),
            av("bank", 0.0, 0.0, 30_000.0),
        ];
        let types = vec![T::Taxable, T::TraditionalIra, T::Cash];
        attach_rebalance(
            &mut accts,
            &types,
            0.5,
            RebalanceObjective::Wealth,
            90_000.0,
        );
        let v = cash_runway_view(&accts, &types, 12.0, 7_500.0, 90_000.0);
        assert_eq!(v.months, 12.0);
        assert!((v.target_usd - 90_000.0).abs() < 1e-9);
        // Held now: $30k bank + $20k taxable brokerage cash; the IRA's $10k is
        // trapped, not held.
        assert!((v.held_usd - 50_000.0).abs() < 1.0, "held {}", v.held_usd);
        // After advice: $30k bank + $60k reserved in taxable = on target.
        assert!(
            (v.after_usd - 90_000.0).abs() < 1.0,
            "after {}",
            v.after_usd
        );
        assert!(v.surplus_usd.abs() < 1.0, "surplus {}", v.surplus_usd);
        assert_eq!(v.trapped.len(), 1);
        assert_eq!(v.trapped[0].account, "ira");
        assert!((v.trapped[0].usd - 10_000.0).abs() < 1e-6);
    }
}
