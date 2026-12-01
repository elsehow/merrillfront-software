//! Serde structs mirroring the v0.10.1 alpha `config/household.yaml`
//! format. The v0.10.1-specific `policy:` block is intentionally
//! captured-and-discarded — study config lives in
//! `tools/bo/studies/<x>/config.toml` per Phase 4 design.
//!
//! `real_growth_rate` is emitted as a `Modified` event stream
//! (merrillfront-3yzi): one `PercentIncrease(rate)` per plan year after the
//! stream's first. Income rates must be ≥ 0 (negative collides with the
//! income seam's disability-reduction signature); expense rates must be
//! finite and > -1.0. See the growth note in `compile.rs`.

use cashflow::facet::TaxFacet;
use chrono::NaiveDate;
use domain::account_type::AccountType;
use serde::Deserialize;

#[derive(Debug, Deserialize, Clone)]
pub struct Plan {
    /// Required for top-level plans (passed to `--plan`); optional
    /// when the same Plan struct is loaded as a beneficiary's child
    /// plan, in which case the parent's `evaluation_date` is used.
    #[serde(default)]
    pub evaluation_date: Option<NaiveDate>,
    /// Past tax-year position already included in the opening valuation, and
    /// explicit forecasts for income still to be received in that year.
    #[serde(default)]
    pub opening_tax_year: Option<OpeningTaxYearSpec>,
    /// Optional. Defaults to 0 — sensible for child plans (no portfolio
    /// yet) and required for top-level plans (which the CLI passes via
    /// `--initial_wealth` anyway; the YAML field is informational).
    ///
    /// Mutually exclusive with `accounts:` at compile time. Plans that
    /// declare `accounts:` describe the portfolio per-account; plans that
    /// use only `initial_wealth` get a single synthesized Taxable account
    /// owned by the primary member.
    #[serde(default)]
    pub initial_wealth: f64,
    pub members: Vec<Member>,
    #[serde(default)]
    pub income: Vec<RecurringCashflow>,
    pub expenses: Expenses,
    #[serde(default)]
    pub lump_sums: Vec<LumpSum>,
    /// Per-account portfolio declaration. When present, the loader
    /// synthesizes one `AccountEvent::Opened` + one `AccountEvent::Contributed`
    /// per entry, and the scalar `initial_wealth` MUST be unset (compile
    /// errors otherwise). When absent, fall back to the single-Taxable
    /// bootstrap derived from `initial_wealth`.
    #[serde(default)]
    pub accounts: Option<Vec<AccountSpec>>,
    /// Per-member CA net-capital-loss carryforward, *allowable* (50%-included)
    /// CAD — each spouse's "net capital losses of other years" balance from
    /// their own CRA Notice of Assessment. Canada files per-individual, so the
    /// loss bank is per-member (ADR 0045 §3); keyed by member name, with absent
    /// members defaulting to 0. Seeds the ADR 0044 per-member loss banks.
    /// Historical balances and their evidence belong to the selected private
    /// plan. No person's loss balance is a software default.
    #[serde(default)]
    pub ca_net_capital_loss_carryforward: std::collections::BTreeMap<String, f64>,
    /// Household-level US capital-loss carryover (Schedule D / Form 8949 carryover
    /// worksheet), split short-term vs long-term. The US files jointly (MFJ), so
    /// this is a SINGLE household balance — contrast the per-member CA field above.
    /// USD; absent → $0/$0. Seeds the ADR 0044 US loss bank (merrillfront-nqt).
    #[serde(default)]
    pub us_capital_loss_carryover: UsLossCarryoverYaml,
    /// Per-owner disability-insurance product (ADR 0070, merrillfront-izio).
    /// A CONFIGURED, vendored policy per insured member — keyed by member name,
    /// absent members uninsured. The premium is an EXPLICIT input, not derived:
    /// a real quote drops in as a `(premium, benefit, terms)` unit (the b4su
    /// endogenous pricing is retired). The `{tpaw,spaw}-with-di` strategy
    /// variants wear whatever owners are configured here; the bare base and
    /// every non-DI strategy ignore it.
    #[serde(default)]
    pub disability_insurance: std::collections::BTreeMap<String, DisabilityInsuranceYaml>,
    /// v0.10.1 policy block — captured and discarded. Phase 4 study
    /// config lives in `tools/bo/studies/<x>/config.toml`.
    #[serde(default)]
    pub policy: Option<serde_yaml::Value>,
    /// Household-level descendants. Each entry references existing
    /// Members of this Plan (via `members:`) and represents "the
    /// household's actual kids" for auto-gift generation + lifecycle
    /// template application. Per-Member `descendants:` on Member
    /// declares *hypothetical* future kids of that Member instead.
    #[serde(default)]
    pub descendants: Vec<DescendantDecl>,
    /// Household-level hazard switches: whether the v3.0.0 unemployment and
    /// disability samplers and the CAD/USD FX risk leg are live. Absent block
    /// (or an absent field within it) → production-on, so every fixture that
    /// predates the block keeps the pre-flag behavior. These set the per-run
    /// DEFAULT; the `finplan score` CLI flags (`--unemployment`,
    /// `--disability`, `--fx_risk`) override them for what-if experiments.
    #[serde(default)]
    pub hazards: Hazards,
    /// Household-level tax-engine mode (see [`TaxMode`]). A top-level *layer*
    /// toggle, sibling of `hazards:` — absent key → [`TaxMode::Off`] (pre-tax,
    /// byte-identical goldens). Sets the per-run DEFAULT; the `finplan score`
    /// `--sequencer {off|proportional|tax-aware}` flag overrides it for a
    /// what-if run.
    #[serde(default)]
    pub tax: TaxMode,
    /// Native-unit scoring goals (ADR 0076). Absent → no goal scoring (existing
    /// plans stay byte-identical). Each [`GoalSpec`] binds the **flexible**
    /// cashflows whose funding it measures; the essential floor is the
    /// always-funded guarantee and is never a goal.
    #[serde(default)]
    pub goals: Vec<GoalSpec>,
    /// Household-level cash-buffer sizing (ADR 0087). See [`CashBuffer`]. A
    /// top-level *layer* block, sibling of `hazards:` / `tax:`. Absent block (or
    /// `months: 0`) ⇒ no buffer installed ⇒ byte-identical to the pre-buffer
    /// model.
    #[serde(default)]
    pub cash_buffer: CashBuffer,
    /// Household evaluation preferences (ADR 0093). A top-level *layer* block,
    /// sibling of `cash_buffer:` / `tax:`. Absent block (or an absent field
    /// within it) ⇒ the canonical defaults — notably `discretionary_spending_
    /// ceiling: 0`, the no-off-scorecard-residual policy. The `finplan score`
    /// CLI flags override per-run (same YAML-default-then-flag contract as
    /// `cash_buffer` / `hazards` / `tax`).
    #[serde(default)]
    pub preferences: Preferences,
    /// Housing demand schedule (ADR 0074, accepted). Each phase states *what the
    /// household wants* — `(neighbourhood, type, beds, baths, niceness_percentile)`
    /// — and the loader DERIVES the `(market_rent, price)` anchor from the
    /// `home-cost` calculator (Decision 1) instead of hand-elicited dollars; the
    /// phase compiles to the universal-rent essential `Out` stream (Decision 2).
    /// Absent → empty ⇒ byte-identical to the pre-`housing_needs` model (no anchor
    /// table is even loaded), so every existing plan is untouched.
    #[serde(default)]
    pub housing_needs: Vec<HousingNeedPhase>,
    /// The whole-house rent BRACKET selector (ADR 0117 § 4): which edge of the
    /// committed whole-house listings band every whole-house-priced object —
    /// the `whole_house: true` rent rung AND the owned house-form home's
    /// imputed-rent dividend — reads at compile. Defaults `mid`; the
    /// `finplan score --housing_whole_house_rent` flag overrides per-run
    /// (YAML-default-then-flag, ADR 0093 precedent). The stratum is thin, so
    /// a verdict counts only if invariant across `low`..`high`.
    #[serde(default)]
    pub housing_whole_house_rent_edge: home_cost::BandEdge,
    /// Parametric children block (draft ADR 0100). When present, the loader
    /// materializes one `child{i}` Member + the dependent-phase template streams
    /// (named `child{i}_{stream}`) per cohort entry, adds the children to a
    /// household-level `descendants:` membership, and expands the per-child goal
    /// bindings — replacing the former hand-authored `child1_*`/`child2_*`
    /// members, expense lines, and goal bindings. Consumed (set back to `None`)
    /// during [`crate::children::materialize_children`], which runs at load time
    /// before validation/compile. Absent → no children synthesized (every plan
    /// that predates the block stays byte-identical).
    #[serde(default)]
    pub children: Option<Children>,
    /// Declared *uncertainty space* (ADR 0099): the unresolved household decisions
    /// we refuse to assign a prior to — e.g. when each earner retires. Each facet
    /// names a target field and its alternative value(s); the canonical value stays
    /// in-line on the target field, so a plan carrying this block is still a valid
    /// single-valued (all-base) plan. The block is **scoring-inert**: the compiler
    /// never reads it (like `policy:`), so a plan with it scores byte-identically to
    /// one without. The `robust-equity` deliverable reads it to enumerate the
    /// scenario ensemble (base × alternatives) and price the cost of leaving each
    /// facet undecided. Absent → empty ⇒ no ensemble.
    #[serde(default)]
    pub uncertainty: Vec<UncertaintyFacet>,
}

/// A documented amount and deterministic stress interval, not a probability
/// distribution. Equal endpoints can represent a sourced observation; unknown
/// amounts must state their assumption and the range to test.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct PlanningAmount {
    pub value: f64,
    pub low: f64,
    pub high: f64,
    pub provenance: String,
}

#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct OpeningTaxIncomeSpec {
    pub member: String,
    pub usd: PlanningAmount,
    pub cad: PlanningAmount,
    pub tax_character: TaxCharacterYaml,
    pub employer: Option<EmployerYaml>,
}

#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct OpeningTaxYearSpec {
    pub as_of: NaiveDate,
    pub income: Vec<OpeningTaxIncomeSpec>,
    pub tax_paid_usd: PlanningAmount,
    pub tax_paid_cad: std::collections::BTreeMap<String, PlanningAmount>,
    /// Native-currency totals remaining in the evaluation year, keyed by
    /// active income stream. Every stream already underway must be named.
    pub remaining_income: std::collections::BTreeMap<String, PlanningAmount>,
    pub provenance: String,
}

/// One axis of the [`Plan::uncertainty`] space (ADR 0099). `deny_unknown_fields`
/// makes a typo'd key a loud parse error rather than a silently-ignored facet.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct UncertaintyFacet {
    /// Human-readable name of the unresolved decision (e.g. `example_primary_retirement`).
    /// The marginalization key when pricing per-facet cost-of-uncertainty.
    pub facet: String,
    /// The plan field this facet varies.
    pub target: UncertaintyTarget,
    /// The non-base value(s) the field may take. The base value is read from the
    /// target field itself; the enumerated ensemble is base × {alternatives}.
    pub alternatives: Vec<serde_yaml::Value>,
}

/// The field an [`UncertaintyFacet`] varies. Two kinds (the engine reads neither —
/// the `robust-equity` expander interprets them):
/// - **scalar:** `{income, field}` varies one income line's field (e.g. `end_year`).
/// - **structural:** `{children}` varies the parametric `children:` block's field
///   (currently `cohort`), so kid-count is a facet (ADR 0100). All fields optional
///   so either shape parses; `deny_unknown_fields` still rejects typos.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct UncertaintyTarget {
    /// Scalar target: name of the income line (see [`RecurringCashflow::name`]).
    #[serde(default)]
    pub income: Option<String>,
    /// Scalar target: the field on that income line (currently `end_year`).
    #[serde(default)]
    pub field: Option<String>,
    /// Structural target: the [`Children`] field to vary (currently `cohort`).
    #[serde(default)]
    pub children: Option<String>,
}

/// Parametric children declaration (draft ADR 0100). `template` is a path
/// (relative to the plan YAML's directory) to a dependent-phase child lifecycle
/// template — see [`crate::children::ChildDependentTemplate`] and
/// `config/child_dependent_default.yaml`. `cohort` lists the actual children;
/// the materializer names them `child1`, `child2`, … in declaration order.
#[derive(Debug, Deserialize, Clone, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Children {
    /// Path to the dependent-phase template YAML, relative to the plan file.
    pub template: String,
    /// The actual children, in birth/declaration order (1-based naming).
    pub cohort: Vec<CohortChild>,
}

/// One child in a [`Children`] cohort: the per-child facts the template can't
/// supply (birth year + sex). The `descendants: [{count: 2}]` each materialized
/// child carries (hypothetical grandkids, inert at depth 0) is fixed by the
/// materializer, matching the former hand-authored children.
#[derive(Debug, Deserialize, Clone, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct CohortChild {
    pub birth_year: i32,
    pub sex: SexYaml,
}

/// One phase of the [`Plan::housing_needs`] schedule (ADR 0074 Decision 1). A
/// life-phase housing need expressed as a spec the `home-cost` calculator resolves
/// to a `(market_rent, price)` anchor. Phase boundaries are date-valued in v1
/// (`start_year` / `end_year`); they re-key to child events when event-sampling
/// lands, with no schema change.
#[derive(Debug, Deserialize, Clone)]
pub struct HousingNeedPhase {
    /// Human-legible phase label (e.g. `"family"`); becomes the compiled stream's
    /// category as `housing_<phase>`.
    pub phase: String,
    /// The spec of the home wanted in this phase — the **essential floor** (the
    /// genuinely-acceptable minimum). Compiles to the universal-rent `housing_<phase>`
    /// essential stream.
    pub spec: HousingSpec,
    /// First plan year the need applies (inclusive). Absent ⇒ the evaluation year
    /// (the opening phase).
    #[serde(default)]
    pub start_year: Option<i32>,
    /// Last plan year the need applies (inclusive).
    pub end_year: i32,
    /// GRADE rungs above the essential floor (ADR 0119, revising the ADR 0074 /
    /// 0117 / 0118 rent-and-buy tier split). Each grade is ONE tenure-agnostic
    /// lived outcome — "an N-bedroom home of this class in this neighbourhood" —
    /// carrying BOTH the spec it rents at and the spec it buys at (the unit
    /// types may differ per regime; the beds + neighbourhood are the
    /// equivalence). A grade desugars to one flex goal funded by EITHER
    /// mechanism: the derived rent premium (rent regime) or ownership at >= its
    /// ladder rung (buy regime, monotone credit). Absent ⇒ empty ⇒ a
    /// single-essential phase, byte-identical to the pre-ladder model.
    #[serde(default)]
    pub flex_tiers: Vec<HousingFlexTier>,
    /// Priority of the phase's single "own our home" goal (ADR 0119): the
    /// tenure preference, any grade — `own_and_hold` state-scored, credited by
    /// ANY purchase. Absent ⇒ no ownership goal (tenure carries no intrinsic
    /// value; rent-vs-buy is then decided purely by consequences).
    #[serde(default)]
    pub own_priority: Option<u32>,
    /// JND of the ownership goal. Defaults like the grade tiers.
    #[serde(default = "default_flex_tier_jnd")]
    pub own_jnd: f64,
    /// Tenure is a WORLD property (a buy world purchases in every phase that
    /// carries a windowed buy rung), EXCEPT phases flagged `rent_only`: this
    /// phase is ALWAYS rented, in every world. Its grades are credited solely
    /// through the rent-premium waterfall (affordability-gated), never by an
    /// auto-engaged purchase — the compiler suppresses the flex-buy window here.
    /// The downsize/empty-nest home is the canonical case: we do not model
    /// buying our post-downsize place. Absent ⇒ false (buy follows the world).
    #[serde(default)]
    pub rent_only: bool,
    /// Sourced payment for the opening lease (ADR 0131). Only an active,
    /// rent-only phase without grades/ownership goals may override market rent.
    #[serde(default)]
    pub known_rent: Option<KnownRent>,
}

/// A household observation and its explicit projection, not a market anchor.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct KnownRent {
    pub monthly_cad: f64,
    /// Date the household reported this input, not the lease's effective date.
    pub reported_on: chrono::NaiveDate,
    pub provenance: String,
    /// Required: there is no inferred statutory escalation or renewal rule.
    pub projection: KnownRentProjection,
}

#[derive(Debug, Deserialize, Clone)]
#[serde(rename_all = "snake_case")]
pub enum KnownRentProjection {
    /// Keep the payment constant in real CAD through the phase's end_year.
    FlatReal,
}

/// One GRADE rung above a phase's essential floor (ADR 0119): a tenure-agnostic
/// home class the household wants to live in, priced on BOTH sides at compile.
/// The rent premium is never declared — DERIVED from the home-cost anchor
/// (grade rent − floor rent); the buy side re-specs the buyable-home catalogue
/// at this grade's ladder rung. Grades are 1-based in declaration order — the
/// same rung index `--housing_buy_rung` selects.
#[derive(Debug, Deserialize, Clone)]
pub struct HousingFlexTier {
    /// Ordinal priority of the synthesized grade goal (lower = more important),
    /// slotting into the same leximin order as hand-written goals. Distinct
    /// across grades (each grade is its own goal).
    pub priority: u32,
    /// Just-noticeable-difference of the synthesized goal (ADR 0076). Defaults 0.03.
    #[serde(default = "default_flex_tier_jnd")]
    pub jnd: f64,
    /// The native unit of the synthesized goal's RENT-side funding. Absent ⇒
    /// `p_no_sustained_breach` (commitment: hold the grade consistently, a
    /// forced downsize even one year is the harm). Owned years score through
    /// the same unit via the ADR 0119 merge (owned at >= this rung ⇒ the year
    /// is fully funded).
    #[serde(default)]
    pub unit: Option<GoalUnitYaml>,
    /// First plan year the flexible-start purchase may fire (buy regime).
    /// Absent ⇒ the phase start. Under `--housing_buy_rung <this rung>` the buy
    /// AUTO-ENGAGES at the earliest affordable month in
    /// `[window_start_year, window_end_year]`.
    #[serde(default)]
    pub window_start_year: Option<i32>,
    /// Last plan year the purchase may fire; after it the path stays renting.
    /// Absent ⇒ the phase end.
    #[serde(default)]
    pub window_end_year: Option<i32>,
    /// The grade's rent-side lived meaning is an **entire house to ourselves**
    /// (ADR 0117 § 2): the rent prices off the committed whole-house listings
    /// band at the plan's `housing_whole_house_rent_edge`, not the vendor
    /// snapshot. Requires a type-free `rent_spec`.
    #[serde(default)]
    pub rent_whole_house: bool,
    /// How this grade RENTS (typed, type-free/pooled, or whole-house). Must
    /// agree with `buy_spec` on neighbourhood and beds — that agreement IS the
    /// grade-equivalence claim (validated loud).
    pub rent_spec: HousingSpec,
    /// How this grade BUYS — a concrete purchasable dwelling (typed; the price
    /// stratum and carrying rate are typed).
    pub buy_spec: HousingSpec,
}

fn default_flex_tier_jnd() -> f64 {
    0.03
}

/// A home spec: *what the household wants*, not dollars (ADR 0074 Decision 1).
/// `neighbourhood` + `property_type` + `beds` select the vendor-snapshot stratum
/// (ADR 0116); `niceness_percentile` reads the stratum's empirical price AND
/// rent quantile curves. `baths` is elicitation flavour the calculator never
/// reads (the snapshot does not stratify baths — thin strata).
#[derive(Debug, Deserialize, Clone)]
pub struct HousingSpec {
    /// A home-cost neighbourhood key (closed set; validated at compile against the
    /// snapshot — an unknown key is a loud `CompileError`, never an imputation).
    pub neighbourhood: String,
    /// Property type. YAML key `type`. OPTIONAL since ADR 0117 — a **type-free
    /// rent rung** means "N bedrooms in this neighbourhood, delivered by
    /// whatever inventory exists" and prices off the pooled spec-rent stratum.
    /// Phase floors and `buy` rungs must still name a type (validated at
    /// compile: a floor is a concrete rental, a buy needs a price stratum).
    #[serde(rename = "type", default)]
    pub property_type: Option<home_cost::PropertyType>,
    /// Bedrooms — LOAD-BEARING since ADR 0116: selects the price/rent stratum
    /// (exact match against the real stock).
    pub beds: u8,
    /// Bathrooms — elicitation surface only; the calculator does not consume it.
    #[serde(default)]
    pub baths: u8,
    /// The quality dial: a data-anchored percentile (`1..=99`) within the
    /// neighbourhood×type×beds distribution. NOT a free taste number.
    pub niceness_percentile: u16,
}

/// Household-level cash-buffer sizing (ADR 0087). A runner-owned, currency-tagged
/// cash sleeve sized at `months` of essential spend that income / consumption /
/// the annual tax settlement route through (investments are sold only to keep it
/// in band), removing the avoidable-realization tax artifact (`rtc6sq`). A
/// top-level *layer*, not a hazard — it lives beside `hazards:` / `tax:`.
///
/// The scorer resolves `months` against the plan's monthly essential spend to a
/// USD-numéraire target before handing it to `MCRunner::with_cash_buffer`; the
/// `finplan score --cash_buffer_target <USD>` flag overrides that resolved
/// magnitude per-run (the same YAML-default-then-flag-override contract the
/// `hazards:` / `tax:` blocks use). Absent block or `months: 0` ⇒ target 0 ⇒ no
/// buffer ⇒ byte-identical goldens + Layer-1 parity.
#[derive(Debug, Deserialize, Clone, Copy, PartialEq)]
#[serde(default, deny_unknown_fields)]
pub struct CashBuffer {
    /// Buffer target in MONTHS of essential spend (resolved to USD by the scorer).
    /// `0.0` (the default) ⇒ no buffer is installed.
    pub months: f64,
    /// Native currency the buffer is held in. Defaults to `Usd` (the numéraire).
    /// `Cad` is plumbed through the schema but the income-credit USD→native
    /// conversion is not yet wired in the fold — the scorer rejects it pending
    /// `fy0eem` (ADR 0087 phase 2).
    pub currency: CurrencyYaml,
}

impl Default for CashBuffer {
    /// Absent block ⇒ 0 months / USD ⇒ no buffer ⇒ byte-identical to the
    /// pre-buffer model (parity with goldens + Layer-1 fixtures).
    fn default() -> Self {
        Self {
            months: 0.0,
            currency: CurrencyYaml::Usd,
        }
    }
}

/// Household evaluation preferences (ADR 0093). A top-level *layer* block that
/// carries the household's declared scoring policy, so a config-driven run is
/// self-sufficient (no per-run preference flags required).
///
/// The `finplan score --discretionary_spending_ceiling <USD>` flag overrides the
/// YAML value per-run (the same YAML-default-then-flag-override contract the
/// `cash_buffer` / `hazards` / `tax` blocks use). The library-level
/// `PreferenceSnapshot` keeps `Option`al fields (a `None` ceiling = unlimited)
/// for unit tests; the config path never produces `None` — the goals-based
/// design names every pursuit as an explicit flex envelope, so "unlimited
/// discretionary residual" is intentionally not a config option.
#[derive(Debug, Deserialize, Clone, Copy, PartialEq)]
#[serde(default, deny_unknown_fields)]
pub struct Preferences {
    /// Discretionary spending ceiling in real USD. `0.0` (the canonical default,
    /// ADR 0093) disables all extra-plan discretionary spending — every pursuit
    /// is a named flex envelope, so there is no off-scorecard residual.
    pub discretionary_spending_ceiling: f64,
}

impl Default for Preferences {
    /// Absent block ⇒ the canonical default: discretionary ceiling 0 (no
    /// off-scorecard residual).
    fn default() -> Self {
        Self {
            discretionary_spending_ceiling: 0.0,
        }
    }
}

/// Household-level hazard switches read from the `hazards:` block of a plan
/// YAML. Each field defaults to its production ("on") value via the custom
/// [`Default`] impl, and the container-level `#[serde(default)]` fills any
/// field the block omits — so an absent block AND a partial block both leave
/// the unspecified hazards production-on. `deny_unknown_fields` makes a typo'd
/// key (`disabilty:`) a loud parse error rather than a silent no-op. The
/// `finplan score` CLI flags override these per-run (ADR 0060 unemployment,
/// ADR 0059 disability, ADR 0054 FX).
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(default, deny_unknown_fields)]
pub struct Hazards {
    /// v3.0.0 unemployment hazard live (ADR 0060). `false` pins the per-turn
    /// separation probability to 0 (no separation episode is ever drawn).
    pub unemployment: bool,
    /// v3.0.0 disability hazard live (ADR 0059). `false` forces every member's
    /// default occupation to a zero incidence multiplier (no episode drawn).
    pub disability: bool,
    /// CAD/USD FX risk leg mode (ADR 0054). See [`FxRiskMode`].
    pub fx_risk: FxRiskMode,
}

impl Default for Hazards {
    /// Production default: every hazard live. Matches the pre-YAML CLI-flag
    /// defaults (`--unemployment`/`--disability` defaulted `true`, `--fx_risk`
    /// defaulted `on`), preserving behavior for absent-block fixtures.
    fn default() -> Self {
        Self {
            unemployment: true,
            disability: true,
            fx_risk: FxRiskMode::On,
        }
    }
}

/// CAD/USD FX risk leg mode in the `hazards:` block — the YAML mirror of the
/// `finplan score` `--fx_risk` enum (which lives in the CLI crate; this crate
/// can't depend on it, so the CLI maps `FxRiskMode → FxRisk`). Snake-case
/// variant names match the CLI value-enum spellings. NB serde_yaml 0.9 follows
/// the YAML 1.2 core schema, so bare `on` is the string `"on"` (not a boolean)
/// and deserializes here to [`FxRiskMode::On`].
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum FxRiskMode {
    /// PRODUCTION: realistic stochastic FX leg (FX variance + crash-time
    /// flight-to-USD flow into the spending numéraire and the tax seam).
    #[default]
    On,
    /// Pin CAD/USD to the calibrated constant rate every turn (no FX variance);
    /// the leg stays present so all other samplers' draws are byte-identical.
    Off,
    /// FX live in the spending numéraire but pinned at the tax seam (the
    /// additive seam-split diagnostic arm).
    SpendingOnly,
}

/// Household-level tax-engine mode read from the top-level `tax:` key of a plan
/// YAML — a *layer*, not a hazard (exogenous debits are a runner layer, not a
/// strategy primitive), so it lives beside `hazards:` rather than inside it.
/// The three states are the YAML mirror of the `finplan score --sequencer`
/// enum: `off` runs the pre-tax scoring path (byte-identical goldens), while
/// `proportional` / `tax-aware` run the tax-settlement-enabled rewriter chain
/// with the named withdrawal sequencer. Defaults to [`TaxMode::Off`] when the
/// key is absent, so every fixture that predates the key keeps its pre-tax
/// behavior. The `--sequencer` CLI flag overrides this per-run (the same
/// YAML-default-then-flag-override contract the `hazards:` switches use).
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq, Default)]
#[serde(rename_all = "kebab-case")]
pub enum TaxMode {
    /// PRE-TAX (default): no tax engine; the pre-tax scoring path runs and its
    /// goldens stay byte-identical. The override-to-off CLI spelling is
    /// `--sequencer off`.
    #[default]
    Off,
    /// Tax-on with the no-op proportional sequencer: compute + pay tax via the
    /// settlement rewriter, but keep the strategy's proportional withdrawal
    /// attribution (no treaty drainage hierarchy).
    Proportional,
    /// Tax-on with the treaty-aware drainage hierarchy (Cash → Taxable → TFSA
    /// → Deferred → Roth) plus tax settlement.
    TaxAware,
}

/// Household-level US capital-loss carryover, split short-term / long-term
/// (USD). Single balance because the US files jointly (MFJ) — unlike the
/// per-member CA carryforward. Both fields default to 0.0 when absent.
#[derive(Debug, Deserialize, Clone, Default)]
pub struct UsLossCarryoverYaml {
    #[serde(default)]
    pub short_term: f64,
    #[serde(default)]
    pub long_term: f64,
    /// Filing year the balances were taken from — the last FILED US return's
    /// Schedule D carryover worksheet. Captured-and-discarded here (nothing in
    /// the sim reads it), declared so the fact travels with its number:
    /// ibkr-transition reads it from this file and shows it in its UI so a
    /// stale entry is visible instead of silently trusted.
    #[serde(default)]
    pub as_of_year: Option<u16>,
}

/// One account entry under `accounts:`. Mirrors the ibkr-transition
/// `config/household.yaml` shape (`name` + `owner` + `type` + `balance`).
/// The `allocation:` field is parsed-and-discarded for now — per-account
/// allocation policy is deferred to a future ADR; portfolio routing today
/// uses `proportional_by_balance`.
#[derive(Debug, Deserialize, Clone)]
pub struct AccountSpec {
    /// Display name (e.g. "IBKR Taxable"). Not load-bearing for the event
    /// log — `AccountEvent::Opened` carries an `AccountId`, not a name —
    /// but useful for diagnostics.
    pub name: String,
    /// Owner member name. Must resolve to a declared Member; becomes the
    /// `SoleOwner` in the synthesized `TaxAttribution`.
    pub owner: String,
    /// Attested retirement facts. These travel with frozen plans and receipts;
    /// they do not themselves create income or change the account's balance.
    #[serde(default)]
    pub retirement_facts: Option<crate::retirement::RetirementFacts>,
    /// Tax / regulatory account type. Maps to [`AccountType`] via the
    /// `From<AccountTypeYaml>` impl.
    #[serde(rename = "type")]
    pub account_type: AccountTypeYaml,
    /// Market-value balance in real USD at the plan's evaluation date.
    /// **Optional only when `lots_file` is present** (ADR 0107): the lots then
    /// define the account's value (`sum(PositionValue)`), and a declared
    /// `balance` — if given — is validated against them within $1.00. For a
    /// lots-free account `balance` is required (the loader errors with
    /// `MissingBalance` otherwise). Past the loader boundary the value is always
    /// concrete — this `Option` is a config-input convenience, not a runtime type.
    #[serde(default)]
    pub balance: Option<f64>,
    /// Optional path to an IBKR CSV lots export (relative to the plan
    /// YAML's directory). When present on a taxable account, each STK row
    /// is seeded as a [`RuntimeLot`] with real cost basis and holding-
    /// period date, so realized-gain calculations see the actual embedded
    /// gain rather than zero. When absent, investment accounts receive
    /// synthetic sleeve lots; cash accounts receive a lot-free cash balance.
    /// Emits a warning (not error) if set on a non-taxable account type.
    #[serde(default)]
    pub lots_file: Option<String>,
    /// Provisional native costs in a separate, fingerprinted YAML document.
    #[serde(default)]
    pub opening_basis_file: Option<String>,
    /// Materialized document; retained in scoring provenance.
    #[serde(skip)]
    pub opening_basis: Option<OpeningBasisSpec>,
    /// Per-symbol allocation weights (e.g. `Bonds: 0.1, US: 0.6, ...`).
    /// Captured-and-discarded — per-account allocation policy is deferred
    /// to a future ADR; current strategies use aggregate `stock_fraction`
    /// and `proportional_by_balance` routing.
    #[serde(default)]
    pub allocation: Option<serde_yaml::Value>,
    /// Optional initial equity fraction (0..1) for the sleeve seeding
    /// (ADR 0043). Used only when `lots_file` is absent — when lots are
    /// present they are authoritative for composition. When both are
    /// absent, a type default applies (taxable/roth_ira → 1.0; tax-deferred
    /// → 0.0, reflecting asset-located bonds). Validated to [0,1].
    #[serde(default)]
    pub equity_fraction: Option<f64>,
    /// The account's native currency (default USD). **Display-only metadata.**
    /// `balance` above is ALWAYS real USD (the ledger numéraire) and stays
    /// authoritative for the sim/tax — this and `native_balance` only let the
    /// viewer show the figure the user reads on their real statement, with a
    /// numéraire-conversion tooltip. Nothing past the read-model display reads
    /// them (a CAD account is not simulated in CAD — that is `cash_buffer`'s job,
    /// and a CAD buffer is rejected upstream anyway).
    #[serde(default)]
    pub currency: CurrencyYaml,
    /// This account's balance in its native `currency`, as it appears on the
    /// statement (e.g. `12_345.67` CAD). Optional — omit for USD accounts, where
    /// the native figure IS `balance`. Display-only (see `currency`); never read
    /// by the sim/objective, so it does not need to reconcile to the cent.
    #[serde(default)]
    pub native_balance: Option<f64>,
}

/// YAML enum for the `type:` field on `accounts:` entries. Snake-cased
/// variants matching the ibkr-transition shape; converts into the canonical
/// [`AccountType`] via [`From`].
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum AccountTypeYaml {
    Taxable,
    TraditionalIra,
    RothIra,
    #[serde(rename = "401k")]
    Plan401k,
    #[serde(rename = "457b")]
    Plan457b,
    Ucrp,
    Hsa,
    Rrsp,
    Tfsa,
    InsuranceCashValue,
    CaNonRegistered,
    Cash,
}

impl From<AccountTypeYaml> for AccountType {
    fn from(y: AccountTypeYaml) -> Self {
        match y {
            AccountTypeYaml::Taxable => AccountType::Taxable,
            AccountTypeYaml::TraditionalIra => AccountType::TraditionalIra,
            AccountTypeYaml::RothIra => AccountType::RothIra,
            AccountTypeYaml::Plan401k => AccountType::Plan401k,
            AccountTypeYaml::Plan457b => AccountType::Plan457b,
            AccountTypeYaml::Ucrp => AccountType::Ucrp,
            AccountTypeYaml::Hsa => AccountType::Hsa,
            AccountTypeYaml::Rrsp => AccountType::Rrsp,
            AccountTypeYaml::Tfsa => AccountType::Tfsa,
            AccountTypeYaml::InsuranceCashValue => AccountType::InsuranceCashValue,
            AccountTypeYaml::CaNonRegistered => AccountType::CaNonRegistered,
            AccountTypeYaml::Cash => AccountType::Cash,
        }
    }
}

#[derive(Debug, Deserialize, Clone)]
pub struct Member {
    pub name: String,
    pub birth_year: i32,
    pub sex: SexYaml,
    /// Per-Member descendants — this Member's own future kids. Empty
    /// for Members the user doesn't want to model offspring of.
    /// Expanded at depth ≥ 1.
    #[serde(default)]
    pub descendants: Vec<DescendantDecl>,
}

/// A descendant declaration. Two flavors:
///
/// - **Reference**: `members: [...]` references existing Members of
///   the parent Plan. Materialization: apply lifecycle template to
///   give each referenced Member their adult phase + auto-generate
///   gifts from each adult of the household to each referenced kid.
///   Used at the household level for "the household's actual kids."
///
/// - **Hypothetical**: `count: N` (no `members:`) declares N new
///   template-derived descendants of a specific parent. Materialization
///   adds them as new Members + gift cashflows. Used per-Member for
///   "this Member's future kids."
#[derive(Debug, Deserialize, Clone, Default)]
pub struct DescendantDecl {
    /// Reference existing Members by name. Mutually exclusive with `count`.
    #[serde(default)]
    pub members: Vec<String>,
    /// Materialize N new template-derived Members. Mutually exclusive
    /// with `members`.
    #[serde(default)]
    pub count: u32,
    /// Optional override YAML path (template for this specific
    /// declaration). None → use the global template.
    #[serde(default)]
    pub lifecycle: Option<String>,
    /// Optional per-kid identity overrides. Length must equal `count`
    /// when present.
    #[serde(default)]
    pub overrides: Vec<DescendantOverride>,
}

#[derive(Debug, Deserialize, Clone)]
pub struct DescendantOverride {
    pub name: String,
    pub birth_year: i32,
    #[serde(default)]
    pub sex: Option<SexYaml>,
}

#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum SexYaml {
    Male,
    Female,
}

#[derive(Debug, Deserialize, Clone)]
pub struct RecurringCashflow {
    pub name: String,
    /// Flow attribution. For INCOME this is the earning member (required in
    /// practice). For EXPENSES it selects the aliveness semantics (tmkt /
    /// ADR 0048 interim): ABSENT = a SHARED household expense — compiled
    /// with `Condition::AnyMemberAlive(adults)` so it continues until the
    /// LAST adult dies (survivor-phase consumption); PRESENT = a PERSONAL
    /// expense that dies with that member (`Condition::MemberAlive`).
    /// There is deliberately no silent default-to-primary for expenses any
    /// more; hard validation requiring explicit attribution lands with the
    /// full FlowCause refactor (merrillfront-yen).
    #[serde(default)]
    pub member: Option<String>,
    pub amount_per_yr: f64,
    #[serde(default)]
    pub start_year: Option<i32>,
    pub end_year: i32,
    #[serde(default)]
    pub real_growth_rate: f64,
    /// Within-flex priority tier. Higher = higher priority. Default 0
    /// (unprioritized). Consumed by future Das DP tier-aware strategy;
    /// ignored by TPAW which treats all flex as a single bucket.
    #[serde(default)]
    pub priority: u8,
    /// Recipient tag for gift cashflows: the name of the beneficiary
    /// this gift is directed at (must match the stem of a child-plan
    /// YAML file passed via `--beneficiary_plan`). v1.1.4 CLI uses this
    /// to wire gift schedules into `BeneficiaryTargets` for child-plan
    /// scoring. Distinct from `member`, which remains the donor/payer.
    /// Default `None`: cashflow is not a beneficiary gift.
    #[serde(default)]
    pub beneficiary: Option<String>,
    /// Tax character of this cashflow. Optional in YAML; defaults
    /// based on direction + category (income → EmploymentSalary;
    /// expense → TaxFree). Override for self-employment, dividends,
    /// pensions, etc. See `cashflow::facet::TaxFacet` for the full
    /// 17-variant matrix.
    #[serde(default)]
    pub tax_character: Option<TaxCharacterYaml>,
    /// Employer regime of this income stream — the real-world fact from
    /// which the social-insurance regime (CPP/EI vs FICA vs SE-tax) is
    /// derived (× the household's CA tax residency). Optional in YAML;
    /// `None` for non-payroll income (dividends, distributions, gifts),
    /// which carries no social-insurance obligation. The compiler
    /// validates `employer` ⇔ `tax_character` consistency (see
    /// `compile::CompileError::EmployerTaxCharacterMismatch`):
    /// `SelfEmployed` ⇔ `SelfEmploymentNet`; `Canadian`/`Us` ⇔
    /// `EmploymentSalary`. See merrillfront-9zk.61.
    #[serde(default)]
    pub employer: Option<EmployerYaml>,
    /// Settlement currency of this cashflow (bead 1th / ADR 0054). The
    /// native currency of the real-world income/liability. Optional in
    /// YAML; defaults to `Usd` (the ledger numéraire) so plans that don't
    /// declare it stay byte-identical. Tag day-to-day CA spend `cad` so its
    /// USD value moves with the realized CAD/USD path rate.
    #[serde(default)]
    pub currency: Option<CurrencyYaml>,
    /// Human display name for the Plan Viewer (e.g. `"market daycare / nanny"`).
    /// Absent ⇒ the viewer humanizes `name`. Self-describing-primitives (ADR 0101):
    /// presentation text lives WITH the line, not in a viewer-side lookup map.
    #[serde(default)]
    pub label: Option<String>,
    /// One-line plain-language gloss — what this cost actually funds / the
    /// assumption behind the dollar figure. Surfaces in the viewer tooltip and,
    /// crucially, makes the plan readable as a statement of its own assumptions.
    #[serde(default)]
    pub description: Option<String>,
    /// The cost's natural rhythm (ADR 0101). Absent ⇒ `Monthly`.
    #[serde(default)]
    pub cadence: Option<CadenceYaml>,
}

/// A configured per-owner disability-insurance product (ADR 0070). Every field
/// is a vendored term of the real (or placeholder) policy; `monthly_premium` /
/// `monthly_benefit` are NATIVE-currency monthly dollars (per `currency`).
/// `deny_unknown_fields` makes a typo'd term a loud parse error.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct DisabilityInsuranceYaml {
    /// Configured monthly premium (the vendored price). `0` ⇒ employer-paid
    /// (e.g. group LTD) — no household premium charged.
    pub monthly_premium: f64,
    /// Configured monthly benefit (the vendored coverage amount).
    pub monthly_benefit: f64,
    /// Elimination period in months — the benefit starts only after the member
    /// has been disabled this many months. jvch modal 90 days = 3.
    pub elimination_months: u32,
    /// Benefit + premium stop at this age. jvch to-65.
    pub benefit_to_age: u32,
    /// Own-occ + residual rider on (`true`) vs the plain any-occ binary policy
    /// (`false`). Drives the residual-rider benefit mechanic (partial loss WITH
    /// rider pays ∝ loss; WITHOUT pays nothing).
    pub own_occ: bool,
    /// Whether the benefit is taxable income — employer-paid group LTD,
    /// ITA 6(1)(f) (`true`) vs tax-free self-paid own-occ IDI (`false`).
    /// Defaults to tax-free (the individual own-occ case).
    #[serde(default)]
    pub benefit_taxable: bool,
    /// Native denomination of the premium/benefit amounts. Defaults to `Usd`
    /// (the numéraire) per the schema-wide convention. Set `cad` explicitly
    /// for a Canadian-dollar contract.
    #[serde(default)]
    pub currency: CurrencyYaml,
}

/// YAML-facing settlement-currency enum (bead 1th / ADR 0054). Snake-cased
/// variants map onto [`cashflow::facet::CurrencyFacet`]. Default (absent) =
/// `Usd`, the ledger numéraire.
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq, Default)]
#[serde(rename_all = "snake_case")]
pub enum CurrencyYaml {
    /// U.S. dollar — the ledger numéraire (the default).
    #[default]
    Usd,
    /// Canadian dollar — converted to USD at the realized path FX rate.
    Cad,
}

impl CurrencyYaml {
    pub fn to_facet(self) -> cashflow::facet::CurrencyFacet {
        match self {
            Self::Usd => cashflow::facet::CurrencyFacet::Usd,
            Self::Cad => cashflow::facet::CurrencyFacet::Cad,
        }
    }
}

/// How a cost recurs — its natural rhythm, authored so the read-model and Plan
/// Viewer never have to *infer* it. Drives the displayed unit (`/mo`, `/yr`,
/// `once`) AND makes the modeling assumption legible: a vacation is a yearly
/// event, not a monthly burn; a gift is a single transfer. Presentation/semantic
/// metadata only — **scoring never reads this** (a goal's discrete-opportunity
/// count lives in its `unit`, independent of the stream), so it is byte-identical
/// to the objective. Absent ⇒ the read-model treats the line as `Monthly` (the
/// prior implicit behavior of every continuous expense).
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum CadenceYaml {
    /// A continuous monthly burn (rent, groceries, daycare). Shown `/mo`.
    Monthly,
    /// A recurring yearly event (a trip, a year of tuition). Shown `/yr`.
    Annual,
    /// A single non-recurring transfer (an age-30 gift). Shown as the lump, `once`.
    OneShot,
}

/// YAML-facing employer regime for income streams. Snake-cased variants.
/// Decomposes the real-world fact (who the employer is); the engine derives
/// the social-insurance regime from this × the household's CA tax residency
/// (a constant today). See merrillfront-9zk.61 / ADR 0045.
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum EmployerYaml {
    /// Canadian (T4) employer — employee CPP + EI.
    Canadian,
    /// US (W-2) employer — FICA is employer-withheld, off the income-tax
    /// return; the engine computes nothing extra.
    Us,
    /// Self-employed contractor — CA CPP both halves (and US SE tax, $0 for
    /// a CA-resident under the totalization agreement).
    SelfEmployed,
}

#[derive(Debug, Deserialize, Clone)]
pub struct Expenses {
    #[serde(default)]
    pub essential: Vec<RecurringCashflow>,
    #[serde(default)]
    pub flexible: Vec<RecurringCashflow>,
}

/// A native-unit scoring goal (ADR 0076). The `unit` defines the metric; `binds`
/// maps the goal to the **flexible** cashflows whose funding it measures. The
/// essential FLOOR (e.g. `rent_*_floor`, `child*_college_ubc_floor`) is the
/// always-funded guarantee and is *not* a goal — every goal binds the
/// market-contingent PREMIUM lines that sit in `expenses.flexible` (the
/// pool-provenance rule; ADR 0076 Decision 2b + the canonical plan's floor/premium
/// split). The compiler rejects a binding to an essential/income line.
///
/// This is the YAML DTO; `scoring` converts it to a `scoring::Goal` (the
/// dependency runs scoring → plan-loader, so the conversion can't live here).
#[derive(Debug, Deserialize, Clone, PartialEq)]
pub struct GoalSpec {
    /// Stable, human-legible key (e.g. `"college"`, `"housing"`).
    pub id: String,
    /// Ordinal priority; **lower = more important** (rank 1 is the top goal).
    /// Must be distinct across goals — the leximin walk needs a total order.
    pub priority: u32,
    /// Practical just-noticeable-difference on the `[0,1]` scale — the smallest
    /// change worth acting on for this goal (ADR 0076 Decision 4). In `[0,1]`.
    pub jnd: f64,
    pub unit: GoalUnitYaml,
    /// The flexible cashflows this goal binds, grouped by claimant. A goal with
    /// no claimant split has a single group (`claimant` absent); a claimant-split
    /// goal (college) has exactly one group per claimant, indices `0..claimants`.
    pub binds: Vec<GoalBinding>,
    /// **Presentation-only** affinity label for the Plan Viewer tree (ADR 0077):
    /// stepped rungs of one pursuit that share a `group` and sit contiguously in
    /// priority render as one interior node (college away+US, the housing
    /// rent+buy rungs, the child-gift base+stretch). SCORING-INERT — the leximin
    /// objective (`goal-rank` / `goal-diff` / scoring) never reads it; it exists
    /// purely so `plan-view` can assemble the tree without id-prefix guessing.
    /// Absent ⇒ the goal renders as a standalone leaf. The housing-flex desugar
    /// sets it automatically; authored goals declare it in YAML.
    #[serde(default)]
    pub group: Option<String>,
    /// Human display name for the Plan Viewer (e.g. `"early-childhood premium"`).
    /// Absent ⇒ the viewer humanizes `id`. Self-describing-primitives (ADR 0101).
    #[serde(default)]
    pub label: Option<String>,
    /// One-line plain-language gloss of what the goal funds — the prose that used
    /// to live only in a YAML comment ("market daycare or a nanny for both kids").
    /// Goal *cadence* is not authored here; the read-model derives it from the
    /// bound streams' cadence.
    #[serde(default)]
    pub description: Option<String>,
    /// How this goal's `[0,1]` achievement grade reads in HUMAN terms, so the Plan
    /// Viewer can show "≈$3.06M/child" or "~21 of 22 trips" beside the bare
    /// percentage. The grade is delivered ÷ intended; this declares what "intended"
    /// is (the `basis`) and how to render it. SCORING-INERT — presentation only,
    /// like `label`/`description` (ADR 0101). Absent ⇒ the rung shows just the
    /// grade. Synthesized housing rungs leave it unset.
    #[serde(default)]
    pub natural_unit: Option<NaturalUnitYaml>,
    /// ADR 0119 grade-goal merge: when set, this goal's bound rent-premium
    /// funding is OVERLAID with the ownership trajectory — a year at/after a
    /// purchase of rung >= `min_rung` scores fully funded (the household lives
    /// at the grade by owning), a year after a SMALLER purchase scores 0 (the
    /// rent lines are suppressed and the grade is not lived), pre-purchase
    /// years keep their waterfall funding. Synthesized by the housing grade
    /// desugar; never hand-authored.
    #[serde(default)]
    pub grade_own: Option<GradeOwnYaml>,
    /// Compiler-generated cumulative rental target (ADR 0132). The ordinary
    /// binding owns one marginal expense; these prerequisite lines together
    /// deliver the grade. Financial semantics, independent of display `group`.
    #[serde(skip)]
    pub rent_grade: Option<RentGradeYaml>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct RentGradeYaml {
    pub phase: String,
    pub cumulative_lines: Vec<String>,
}

/// The ownership overlay of an ADR 0119 grade goal — window + minimum rung.
#[derive(Debug, Deserialize, Clone, Copy, PartialEq)]
pub struct GradeOwnYaml {
    /// First year a purchase may deliver this grade (the buy window start).
    pub window_start_year: i32,
    /// The phase's downsize/sale year (exclusive end of the lived window).
    pub sale_year: i32,
    /// Minimum purchased ladder rung that delivers this grade (monotone
    /// credit, ADR 0118 § 2).
    pub min_rung: u8,
}

/// The human reading of a goal's achievement grade (ADR 0101 self-describing
/// primitives, extended from cost to achievement). `basis` is the quantity at a
/// grade of 1.0; the viewer renders the achievement as `⌊grade×basis⌉ / basis`
/// (n/m) — the target is the only quantitative anchor the plan carries, no
/// editorial noun (ADR 0102 amendment 2026-06-28).
#[derive(Debug, Deserialize, Clone, PartialEq)]
#[serde(rename_all = "snake_case", tag = "kind")]
pub enum NaturalUnitYaml {
    /// A discrete countable target — trips, years. `basis` is the count at full
    /// achievement (e.g. 22 trips); the viewer reads "~⌊grade×basis⌉/basis".
    Count { basis: f64 },
    /// A real-dollar target — the bequest gifts. `basis` is the intended dollars
    /// (per claimant when `per_claimant`); the viewer reads "≈$X/$basis".
    Money {
        currency: CurrencyYaml,
        #[serde(default)]
        per_claimant: bool,
        basis: f64,
    },
}

/// One claimant's slice of a goal's binding: the flexible cashflow lines whose
/// monthly demand this slice sums, tagged with the claimant it is attributed to.
#[derive(Debug, Deserialize, Clone, PartialEq, Default)]
pub struct GoalBinding {
    /// Claimant index this group's funding is attributed to (college: child
    /// `0`/`1`). Absent for goals that don't split by claimant (the funding is
    /// then untagged — `PeriodFunding.claimant == None`).
    #[serde(default)]
    pub claimant: Option<u32>,
    /// Names of **flexible** `RecurringCashflow`s whose monthly demand this group
    /// sums. Each must resolve to a declared `expenses.flexible` line. Optional
    /// in YAML when a per-child form is used instead (the materializer fills this
    /// in); after [`crate::children::materialize_children`] this is the resolved,
    /// concrete line list the validator and scorer consume.
    #[serde(default)]
    pub lines: Vec<String>,
    /// Per-child aggregate form (draft ADR 0100): each bare stream `name` here
    /// expands to `child{i}_{name}` for **every** child `i` in the cohort
    /// (1-based, child-major order), merged into [`Self::lines`]. Used by
    /// aggregate goals (`early_childhood`, `schooling`, `child_gift_*`). Mutually
    /// exclusive with [`Self::per_child_claimant_line`]. Cleared to empty after
    /// materialization.
    #[serde(default)]
    pub per_child_lines: Vec<String>,
    /// Per-child claimant form (draft ADR 0100): this one binding fans out into
    /// **one binding per child** — claimant `j` binds `child{j+1}_{name}` — and
    /// the owning goal's `claimants` count is DERIVED = cohort length. Used by
    /// the claimant-split college goals (`college_canadian_away`, `college`).
    /// Mutually exclusive with [`Self::per_child_lines`]. Cleared to `None` after
    /// materialization (which replaces this binding with the fanned-out set).
    #[serde(default)]
    pub per_child_claimant_line: Option<String>,
}

/// YAML DTO mirroring `scoring::GoalUnit` (the native unit a goal is scored in).
/// The threshold parameters *define the unit* (ADR 0076 Decision 4) — per-goal
/// definitions, not cross-goal exchange rates. `scoring::GoalUnit` is the
/// runtime form; this is what the plan declares.
#[derive(Debug, Deserialize, Clone, PartialEq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum GoalUnitYaml {
    /// Windowed recurring need (early childhood, schooling): fraction of active
    /// periods funded to at least `cover_threshold`.
    FractionOfPeriodsCovered { cover_threshold: f64 },
    /// One-shot / fixed-window / threshold liability (college): fraction of
    /// `claimants` whose total funded fraction clears `clear_threshold`.
    FractionOfClaimantsCleared {
        clear_threshold: f64,
        claimants: u32,
    },
    /// Persistent commitment, not skippable (housing): success iff no run of
    /// `sustained_periods` consecutive periods falls below `short_threshold`.
    PNoSustainedBreach {
        short_threshold: f64,
        sustained_periods: u32,
    },
    /// Repeating / skippable / divisible (travel): count of periods funded to at
    /// least `fund_threshold`, normalized by `available` opportunities.
    FractionOfTimesFunded { fund_threshold: f64, available: u32 },
    /// Continuous / divisible (luxe): dollar-weighted average funding level.
    FractionOfCostFunded,
    /// STATE-derived home-ownership goal (ADR 0074 Stage B, tk 215qsp): the
    /// fraction of possible ownership years the household actually owned the home,
    /// `(years owned) / (years in [window_start_year, sale_year))` over the lived
    /// horizon. UNLIKE every other unit it scores from sim STATE (the per-path
    /// ownership trajectory), not from flexible-spending funding — so its goal
    /// binds no flexible line (see the `OwnAndHold` carve-out in `validate_goals`
    /// and the dispatch in `goal_funding`). Never buys ⇒ 0; buys at the window
    /// start and holds ⇒ ~1.0; buys late ⇒ partial. Synthesized by the `flex_buy`
    /// rung desugar, never hand-authored.
    OwnAndHold {
        window_start_year: i32,
        sale_year: i32,
        /// Minimum ladder rung that satisfies this goal (ADR 0118 monotone
        /// credit): a purchase of rung `k` credits every ownership goal with
        /// `min_rung <= k` — owning the bigger house certainly delivers the
        /// smaller-grade outcome. Default 1 (any purchase satisfies it — the
        /// single-rung / pre-ladder reading).
        #[serde(default = "default_min_rung")]
        min_rung: u8,
    },
}

fn default_min_rung() -> u8 {
    1
}

#[derive(Debug, Deserialize, Clone)]
pub struct LumpSum {
    pub name: String,
    pub category: LumpSumCategory,
    #[serde(default)]
    pub member: Option<String>,
    pub amount: f64,
    pub date: NaiveDate,
    /// Tax character of this lump sum. Optional in YAML; defaults
    /// based on category (income → EmploymentSalary; essential/flexible
    /// expense → TaxFree). See `cashflow::facet::TaxFacet`.
    #[serde(default)]
    pub tax_character: Option<TaxCharacterYaml>,
    /// Settlement currency of this lump sum (bead 1th / ADR 0054). Optional;
    /// defaults to `Usd`. e.g. the `330_sale` proceeds are USD; a CAD lump
    /// sum would tag `cad`.
    #[serde(default)]
    pub currency: Option<CurrencyYaml>,
}

#[derive(Debug, Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
pub enum LumpSumCategory {
    Income,
    Essential,
    Flexible,
}

/// YAML-facing tax-character enum. Snake-cased variants map onto the
/// canonical [`TaxFacet`] (which keeps Rust-idiomatic acronym casing
/// for `LTCG`/`STCG`/`ROCDistribution`/`OIDAccrual`). See ADR 0035
/// (forthcoming — beads merrillfront-9zk.44).
#[derive(Debug, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum TaxCharacterYaml {
    OrdinaryInterest,
    QualifiedDividendUs,
    EligibleDividendCanadian,
    NonEligibleDividendCa,
    ForeignDividendWithheld,
    SelfEmploymentNet,
    EmploymentSalary,
    UcrpPension,
    Plan457bDistribution,
    RothIraDistribution,
    RrspDistribution,
    TfsaGrowth,
    Ltcg,
    Stcg,
    RocDistribution,
    OidAccrual,
    TaxFree,
    /// In-kind charitable contribution of appreciated securities (ADR 0094).
    /// On an `expenses.flexible` stream this marks the gift as tax-deductible
    /// and delivered in-kind: the sim transfers shares instead of selling
    /// (no capital gain realized) and emits the § 170 / § 118.1 deduction base.
    CharitableInKind,
}

impl TaxCharacterYaml {
    pub fn to_facet(self) -> TaxFacet {
        match self {
            Self::OrdinaryInterest => TaxFacet::OrdinaryInterest,
            Self::QualifiedDividendUs => TaxFacet::QualifiedDividendUS,
            Self::EligibleDividendCanadian => TaxFacet::EligibleDividendCanadian,
            Self::NonEligibleDividendCa => TaxFacet::NonEligibleDividendCA,
            Self::ForeignDividendWithheld => TaxFacet::ForeignDividendWithheld,
            Self::SelfEmploymentNet => TaxFacet::SelfEmploymentNet,
            Self::EmploymentSalary => TaxFacet::EmploymentSalary,
            Self::UcrpPension => TaxFacet::UcrpPension,
            Self::Plan457bDistribution => TaxFacet::Plan457bDistribution,
            Self::RothIraDistribution => TaxFacet::RothIraDistribution,
            Self::RrspDistribution => TaxFacet::RrspDistribution,
            Self::TfsaGrowth => TaxFacet::TfsaGrowth,
            Self::Ltcg => TaxFacet::LTCG,
            Self::Stcg => TaxFacet::STCG,
            Self::RocDistribution => TaxFacet::ROCDistribution,
            Self::OidAccrual => TaxFacet::OIDAccrual,
            Self::TaxFree => TaxFacet::TaxFree,
            Self::CharitableInKind => TaxFacet::CharitableContribution,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // ----- ADR 0076 goals schema (increment 2a) -----

    #[test]
    fn parses_claimant_split_goal_college() {
        // College: a FractionOfClaimantsCleared goal binding one premium line per
        // child, each tagged with its claimant index.
        let yaml = r#"
id: college
priority: 3
jnd: 0.5
unit:
  kind: fraction_of_claimants_cleared
  clear_threshold: 0.95
  claimants: 2
binds:
  - claimant: 0
    lines: [child1_college_us_premium]
  - claimant: 1
    lines: [child2_college_us_premium]
"#;
        let g: GoalSpec = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(g.id, "college");
        assert_eq!(g.priority, 3);
        assert_eq!(
            g.unit,
            GoalUnitYaml::FractionOfClaimantsCleared {
                clear_threshold: 0.95,
                claimants: 2,
            }
        );
        assert_eq!(g.binds.len(), 2);
        assert_eq!(g.binds[0].claimant, Some(0));
        assert_eq!(g.binds[1].claimant, Some(1));
        assert_eq!(g.binds[1].lines, vec!["child2_college_us_premium"]);
    }

    #[test]
    fn parses_unsplit_goal_housing_with_claimant_defaulting_none() {
        // Housing: a PNoSustainedBreach goal binding the premium lines in a single
        // group; no claimant split, so `claimant` defaults to None.
        let yaml = r#"
id: housing
priority: 1
jnd: 0.03
unit:
  kind: p_no_sustained_breach
  short_threshold: 0.8
  sustained_periods: 24
binds:
  - lines: [rent_family_premium, rent_empty_nest_premium]
"#;
        let g: GoalSpec = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(
            g.unit,
            GoalUnitYaml::PNoSustainedBreach {
                short_threshold: 0.8,
                sustained_periods: 24,
            }
        );
        assert_eq!(g.binds.len(), 1);
        assert_eq!(g.binds[0].claimant, None);
        assert_eq!(g.binds[0].lines.len(), 2);
    }

    #[test]
    fn parses_all_goal_unit_variants() {
        let cases = [
            (
                "kind: fraction_of_periods_covered\ncover_threshold: 0.99",
                GoalUnitYaml::FractionOfPeriodsCovered {
                    cover_threshold: 0.99,
                },
            ),
            (
                "kind: fraction_of_times_funded\nfund_threshold: 0.8\navailable: 22",
                GoalUnitYaml::FractionOfTimesFunded {
                    fund_threshold: 0.8,
                    available: 22,
                },
            ),
            (
                "kind: fraction_of_cost_funded",
                GoalUnitYaml::FractionOfCostFunded,
            ),
        ];
        for (yaml, expected) in cases {
            let u: GoalUnitYaml = serde_yaml::from_str(yaml).unwrap();
            assert_eq!(u, expected);
        }
    }

    #[test]
    fn goals_default_to_empty_when_absent() {
        // A plan with no `goals:` key parses to an empty goal list (back-compat).
        let yaml = r#"
members:
  - name: solo
    birth_year: 1990
    sex: male
expenses: {}
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert!(plan.goals.is_empty());
    }

    #[test]
    fn parses_employer_self_employed() {
        let yaml = r#"
name: example_primary_salary
member: example_primary
amount_per_yr: 45000
end_year: 2039
tax_character: self_employment_net
employer: self_employed
"#;
        let cf: RecurringCashflow = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(cf.employer, Some(EmployerYaml::SelfEmployed));
    }

    #[test]
    fn parses_employer_canadian() {
        let yaml = r#"
name: example_partner_salary
member: example_partner
amount_per_yr: 64000
end_year: 2041
tax_character: employment_salary
employer: canadian
"#;
        let cf: RecurringCashflow = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(cf.employer, Some(EmployerYaml::Canadian));
    }

    #[test]
    fn employer_defaults_to_none_when_absent() {
        let yaml = r#"
name: dividends
amount_per_yr: 10000
end_year: 2047
"#;
        let cf: RecurringCashflow = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(cf.employer, None);
    }

    #[test]
    fn parses_ca_net_capital_loss_carryforward() {
        let yaml = r#"
members:
  - name: A
    birth_year: 1985
    sex: male
expenses:
  essential: []
  flexible: []
ca_net_capital_loss_carryforward:
  A: 12345.67
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(
            plan.ca_net_capital_loss_carryforward.get("A").copied(),
            Some(12_345.67)
        );
    }

    #[test]
    fn ca_carryforward_defaults_to_empty_when_absent() {
        let yaml = r#"
members:
  - name: A
    birth_year: 1985
    sex: male
expenses:
  essential: []
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert!(plan.ca_net_capital_loss_carryforward.is_empty());
    }

    #[test]
    fn parses_us_capital_loss_carryover() {
        let yaml = r#"
members:
  - name: A
    birth_year: 1985
    sex: male
expenses:
  essential: []
  flexible: []
us_capital_loss_carryover:
  short_term: 1000.0
  long_term: 2000.0
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.us_capital_loss_carryover.short_term, 1000.0);
        assert_eq!(plan.us_capital_loss_carryover.long_term, 2000.0);
    }

    #[test]
    fn us_capital_loss_carryover_defaults_to_zero_when_absent() {
        let yaml = r#"
members:
  - name: A
    birth_year: 1985
    sex: male
expenses:
  essential: []
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.us_capital_loss_carryover.short_term, 0.0);
        assert_eq!(plan.us_capital_loss_carryover.long_term, 0.0);
    }

    #[test]
    fn parses_hazards_block() {
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
hazards:
  unemployment: false
  disability: true
  fx_risk: spending_only
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert!(!plan.hazards.unemployment);
        assert!(plan.hazards.disability);
        assert_eq!(plan.hazards.fx_risk, FxRiskMode::SpendingOnly);
    }

    #[test]
    fn hazards_default_to_production_on_when_block_absent() {
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.hazards, Hazards::default());
        assert!(plan.hazards.unemployment);
        assert!(plan.hazards.disability);
        assert_eq!(plan.hazards.fx_risk, FxRiskMode::On);
    }

    #[test]
    fn hazards_partial_block_fills_unspecified_with_production_on() {
        // Only `disability` declared → the container-level serde default fills
        // `unemployment` and `fx_risk` with their production-on values.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
hazards:
  disability: false
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert!(!plan.hazards.disability);
        assert!(plan.hazards.unemployment);
        assert_eq!(plan.hazards.fx_risk, FxRiskMode::On);
    }

    #[test]
    fn hazards_bare_on_parses_as_fx_mode_not_bool() {
        // YAML 1.2 core schema (serde_yaml 0.9): bare `on` is the string "on",
        // so it deserializes to the FX *mode*, not a boolean coercion.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
hazards:
  fx_risk: on
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.hazards.fx_risk, FxRiskMode::On);
    }

    #[test]
    fn hazards_rejects_unknown_field() {
        // `deny_unknown_fields` on `Hazards`: a typo'd key fails loudly rather
        // than silently leaving the mistyped hazard at its default.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
hazards:
  disabilty: false
"#;
        assert!(
            serde_yaml::from_str::<Plan>(yaml).is_err(),
            "a typo'd hazard key must be rejected, not silently ignored"
        );
    }

    #[test]
    fn parses_cash_buffer_block() {
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
cash_buffer:
  months: 6
  currency: usd
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.cash_buffer.months, 6.0);
        assert_eq!(plan.cash_buffer.currency, CurrencyYaml::Usd);
    }

    #[test]
    fn cash_buffer_defaults_to_zero_months_usd_when_block_absent() {
        // Absent block ⇒ 0 months / USD ⇒ no buffer ⇒ byte-identical goldens.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.cash_buffer, CashBuffer::default());
        assert_eq!(plan.cash_buffer.months, 0.0);
        assert_eq!(plan.cash_buffer.currency, CurrencyYaml::Usd);
    }

    #[test]
    fn cash_buffer_partial_block_fills_currency_with_usd_default() {
        // Only `months` declared → the container-level serde default fills
        // `currency` with its `Usd` default.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
cash_buffer:
  months: 3
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.cash_buffer.months, 3.0);
        assert_eq!(plan.cash_buffer.currency, CurrencyYaml::Usd);
    }

    #[test]
    fn cash_buffer_rejects_unknown_field() {
        // `deny_unknown_fields` on `CashBuffer`: a typo'd key fails loudly.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
cash_buffer:
  monthz: 6
"#;
        assert!(
            serde_yaml::from_str::<Plan>(yaml).is_err(),
            "a typo'd cash_buffer key must be rejected, not silently ignored"
        );
    }

    #[test]
    fn parses_preferences_block() {
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
preferences:
  discretionary_spending_ceiling: 1500
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.preferences.discretionary_spending_ceiling, 1500.0);
    }

    #[test]
    fn preferences_default_to_zero_ceiling_when_block_absent() {
        // Absent block ⇒ canonical default: discretionary ceiling 0 (no
        // off-scorecard residual, ADR 0093).
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.preferences, Preferences::default());
        assert_eq!(plan.preferences.discretionary_spending_ceiling, 0.0);
    }

    #[test]
    fn preferences_rejects_unknown_field() {
        // `deny_unknown_fields` on `Preferences`: a typo'd key fails loudly.
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
preferences:
  discretionary_spending_celing: 0
"#;
        assert!(
            serde_yaml::from_str::<Plan>(yaml).is_err(),
            "a typo'd preferences key must be rejected, not silently ignored"
        );
    }

    #[test]
    fn parses_tax_mode_tax_aware() {
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
tax: tax-aware
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.tax, TaxMode::TaxAware);
    }

    #[test]
    fn parses_tax_mode_proportional_and_off() {
        for (key, want) in [
            ("proportional", TaxMode::Proportional),
            ("off", TaxMode::Off),
        ] {
            let yaml = format!(
                r#"
members:
  - {{ name: A, birth_year: 1985, sex: male }}
expenses:
  essential: []
  flexible: []
tax: {key}
"#
            );
            let plan: Plan = serde_yaml::from_str(&yaml).unwrap();
            assert_eq!(plan.tax, want, "tax: {key}");
        }
    }

    #[test]
    fn tax_mode_defaults_to_off_when_absent() {
        // Absent `tax:` key → pre-tax (the byte-identical-goldens default).
        let yaml = r#"
members:
  - { name: A, birth_year: 1985, sex: male }
expenses:
  essential: []
  flexible: []
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(plan.tax, TaxMode::Off);
        assert_eq!(plan.tax, TaxMode::default());
    }

    #[test]
    fn per_member_ca_loss_carryforward_parses() {
        // Independent schema example: distinguish a positive carryforward,
        // an explicit zero, and an omitted member without any household input.
        let yaml = r#"
members:
  - { name: example_a, birth_year: 1965, sex: female }
  - { name: example_b, birth_year: 1975, sex: male }
  - { name: example_c, birth_year: 1985, sex: female }
expenses:
  essential: []
  flexible: []
ca_net_capital_loss_carryforward:
  example_a: 1200.0
  example_b: 0.0
"#;
        let plan: Plan = serde_yaml::from_str(yaml).unwrap();
        assert_eq!(
            plan.ca_net_capital_loss_carryforward
                .get("example_a")
                .copied(),
            Some(1200.0)
        );
        assert_eq!(
            plan.ca_net_capital_loss_carryforward
                .get("example_b")
                .copied(),
            Some(0.0)
        );
        assert!(
            !plan
                .ca_net_capital_loss_carryforward
                .contains_key("example_c")
        );
    }
}

/// Costs per USD of opening market value, independent of portfolio allocation.
#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct SleeveOpeningBasis {
    pub us_per_usd: PlanningAmount,
    pub cad_per_usd: PlanningAmount,
}

#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct ImportedOpeningBasis {
    /// Zero-based ordinal of the positive-value STK rows in the bound export.
    pub row: usize,
    pub symbol: String,
    pub cad_per_usd: PlanningAmount,
}

#[derive(Debug, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct OpeningBasisSpec {
    pub as_of: NaiveDate,
    pub provenance: String,
    #[serde(default)]
    pub equity: Option<SleeveOpeningBasis>,
    #[serde(default)]
    pub bond: Option<SleeveOpeningBasis>,
    /// Required for imported rows, preventing application to a different export.
    #[serde(default)]
    pub lots_sha256: Option<String>,
    #[serde(default)]
    pub lots: Vec<ImportedOpeningBasis>,
}
