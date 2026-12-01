//! Lunch Money ingest (ADR 0104, tk `cxygzk`) — the OBSERVED side of the
//! spending-adherence "%ile world".
//!
//! Holds the bearer tokens (a secret → server-side only, never browser JS),
//! pulls categories + transactions from explicitly configured accounts,
//! maps each LM category into an [`Assignment`] (`essential` / a plan
//! `goal` / `unmodeled` / excluded) via a webapp-owned mapping (ADR 0105), adds
//! configured manual contributions, and returns the
//! trailing-12-month (TTM) run-rate per goal + the floor + the unmodeled total in
//! USD. Observed spend is taken from LM's own `to_base` field — each transaction
//! already converted to the account's primary currency (which we require to be
//! USD) at its own contemporaneous rate — so the ingest carries no FX table and
//! every source currency (CAD and foreign alike) is handled uniformly. The only
//! residual fixed spot is for authored/synthetic CAD (manual contributions +
//! the plan's authored floor), never an observed transaction. The frontend places
//! each goal's run-rate in that goal's `goal_spending.json` cloud (recurring) or
//! against its planned lump (lump).
//!
//! This route legitimately uses the wall clock (TTM is "the last 12 months")
//! and external I/O — it is the secret-holding ingest seam ADR 0077 §2 carves
//! out, distinct from the pure read-model path.

use anyhow::{Context, Result};
use chrono::{Datelike, Months, NaiveDate, Utc};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

const LM_BASE: &str = "https://dev.lunchmoney.app";
/// Household observation choices belong to private runtime configuration.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpendingSettings {
    pub window_start: Option<NaiveDate>,
    pub manual: Vec<ManualContribution>,
    pub accounts: Vec<SpendingAccount>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpendingAccount {
    pub label: String,
    pub token_env: String,
}

impl SpendingSettings {
    pub fn load(path: &Path) -> Result<Self> {
        let settings: Self = serde_json::from_slice(&std::fs::read(path)?)?;
        settings.validate()?;
        Ok(settings)
    }

    fn validate(&self) -> Result<()> {
        let mut labels = std::collections::BTreeSet::new();
        for account in &self.accounts {
            anyhow::ensure!(
                !account.label.trim().is_empty() && labels.insert(&account.label),
                "Spending accounts need unique labels"
            );
            anyhow::ensure!(
                !account.token_env.is_empty()
                    && account
                        .token_env
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_'),
                "Spending account token names must be environment keys"
            );
        }
        for row in &self.manual {
            anyhow::ensure!(
                row.ttm_usd.is_finite() && row.ttm_usd >= 0.0,
                "Manual annual spending must be finite and nonnegative"
            );
            anyhow::ensure!(
                !matches!(row.assignment, Assignment::Income(_)),
                "Manual spending cannot target income"
            );
        }
        Ok(())
    }
}

/// Where an LM category lands in the plan (ADR 0105 Decision 1): the floor, a
/// specific leximin goal, real spend the plan never modeled, or — absent from the
/// map — the excluded pool (transfers, tax, card payments). Itemizes ADR 0104's
/// `flex` into the goals + an explicit `unmodeled` bin. On the income side (ADR
/// 0110) a category can instead resolve to a plan income line (`Income`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Assignment {
    /// The uncuttable floor.
    Essential,
    /// Real spend with no plan goal (estate restructuring) — surfaced as
    /// plan-incompleteness, never folded into a goal's drift. On the income side
    /// (ADR 0110) this is also the sink for investment income (dividends): it is
    /// already inside total returns, so it is surfaced, never calibrated.
    Unmodeled,
    /// A plan goal id (`luxe`, `international_travel`, `child_gift_base`, …).
    /// Serializes as `{ "goal": "<id>" }`.
    Goal(String),
    /// A plan income-stream id (`salary_primary`, `salary_partner`,
    /// `annuity_fidelity`) — the income-calibration target (ADR 0110).
    /// Serializes as `{ "income": "<id>" }`.
    Income(String),
}

// ---- Lunch Money wire types (only the fields we read) ----

#[derive(Deserialize)]
struct LmTxn {
    /// The amount converted to the account's primary currency (USD, enforced by
    /// [`assert_usd_base`]) at the transaction's own rate — contemporaneous FMV,
    /// present for every currency. `None` only on books LM never populated it for,
    /// where we fall back to `amount` (which LM guarantees equals `to_base` in the
    /// single-currency case).
    #[serde(default)]
    to_base: Option<f64>,
    #[serde(default)]
    amount: String,
    category_id: Option<i64>,
}
#[derive(Deserialize)]
struct LmTxns {
    transactions: Vec<LmTxn>,
}

/// `/v1/me` — used only to enforce that the account's primary currency is USD, so
/// `to_base` is a USD figure and not e.g. CAD (which would silently mislabel every
/// total). Flat object; we read one field.
#[derive(Deserialize)]
struct LmMe {
    #[serde(default)]
    primary_currency: String,
}

// `/v1/transactions` carries `category_id`; `/v1/categories` carries `id` +
// `name` + `is_income`. We build the id→name map (and the income set) from it.
#[derive(Deserialize)]
struct LmCategory {
    id: i64,
    name: String,
    #[serde(default)]
    is_income: bool,
    /// True for a parent GROUP category (a container, not a leaf you map).
    #[serde(default)]
    is_group: bool,
    /// The parent group's id for a leaf category (None ⇒ top-level / ungrouped).
    #[serde(default)]
    group_id: Option<i64>,
}
#[derive(Deserialize)]
struct LmCategories {
    categories: Vec<LmCategory>,
}

// ---- Response shape (what the frontend reads) ----

#[derive(Serialize)]
pub struct SpendingObserved {
    /// TTM window (inclusive ISO dates) the run-rate covers.
    pub window_start: String,
    pub window_end: String,
    /// Wall-clock instant this pull was made (RFC 3339 UTC) — surfaced so the UI
    /// can show when the Lunch Money data was last refreshed.
    pub fetched_at: String,
    /// CAD→USD spot for the plan's authored CAD floor. Observed LM spend does NOT use it — it's read
    /// from LM's per-txn `to_base` (contemporaneous). Surfaced for transparency.
    pub cad_usd: f64,
    /// The plan's AUTHORED annual essential floor, USD (read-model `monthly_now`
    /// ×12, CAD→USD) — the reference the observed essentials band is tested against
    /// (ADR 0106). 0 if the plan couldn't be read.
    pub authored_essential_usd: f64,
    /// TTM run-rate on the floor, USD (essential estimate included).
    pub essential_usd: f64,
    /// Per-goal TTM run-rate, USD — one row per goal that has any mapped spend.
    pub goals: Vec<GoalObserved>,
    /// Real spend mapped to no plan goal (ADR 0105) — plan-incompleteness, not drift.
    pub unmodeled_usd: f64,
    /// Spend in still-excluded (pool) categories — surfaced, never silently dropped.
    pub excluded_usd: f64,
    /// Fixed non-LM contributions (manual estimate) the frontend folds
    /// into the totals alongside `categories` for an optimistic local re-roll.
    pub manual: Vec<ManualContribution>,
    /// Every category seen (both accounts, merged by name) with its current
    /// assignment + TTM spend — the palette + transparency for the drag-drop UI.
    pub categories: Vec<CategoryRow>,
    /// INCOME side (ADR 0110): every `is_income` LM category (both accounts,
    /// merged by name) with its current assignment + TTM inflow run-rate — the
    /// income palette, kept SEPARATE from `categories` so no spend total moves.
    pub income_categories: Vec<CategoryRow>,
    /// INCOME side (ADR 0110): the plan's income-line references active in the
    /// window's year (from the read-model), the point each mapped income run-rate
    /// is calibrated against.
    pub income_lines: Vec<IncomeLineRef>,
    /// Human notes (FX rate, manual estimates, accounts hit, anomalies).
    pub notes: Vec<String>,
}

/// A plan income-stream reference (ADR 0110) — the authored, current-year USD
/// amount the observed inflow for this line is calibrated against. Computed live
/// from the read-model `PlanView.income` (income is deterministic; no path/MC
/// needed), mirroring how `authored_essential_usd` is derived for the floor.
#[derive(Serialize)]
pub struct IncomeLineRef {
    /// The income stream's config name (`salary_primary`, `annuity_fidelity`).
    pub id: String,
    /// Display label (the read-model's prettified `label`).
    pub label: String,
    /// The earning member, if attributed (configured member identifiers).
    pub earner: Option<String>,
    /// Authored annual amount for the window's year, in USD (native ×`cad_usd`
    /// for CAD lines). The plan tick the observed run-rate is tested against.
    pub planned_usd: f64,
}

#[derive(Serialize)]
pub struct CategoryRow {
    pub name: String,
    /// Where this category is mapped (`None` ⇒ excluded pool).
    pub assignment: Option<Assignment>,
    pub ttm_usd: f64,
    /// The window's per-transaction USD amounts (RAW, un-annualized) — the raw
    /// material the frontend bootstraps per bucket to get an observed error band
    /// (ADR 0106). Lumpy categories (few large charges) ⇒ wide bands.
    pub amounts: Vec<f64>,
    /// Parent group name (LM `group_id` → name), if the category is grouped —
    /// disambiguates leaves like "operational" vs "improvement" and seeds the
    /// auto-suggest mapping. `None` for ungrouped categories.
    pub group: Option<String>,
    /// Which account(s) define this category — configured account labels.
    pub accounts: Vec<String>,
}

/// One goal's observed TTM run-rate (real USD), the live side the frontend places
/// in that goal's `goal_spending.json` cloud (recurring) or against its planned
/// lump (lump).
#[derive(Serialize)]
pub struct GoalObserved {
    pub id: String,
    pub ttm_usd: f64,
}

/// A synthetic (non-Lunch-Money) contribution with a FIXED assignment — partner's
/// manual estimate. Carried separately so the frontend can re-roll the bucket
/// totals locally (optimistic remapping) without re-pulling Lunch Money: a local
/// roll-up is `Σ categories-by-mapping + Σ manual-by-its-own-assignment`.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ManualContribution {
    pub assignment: Assignment,
    pub ttm_usd: f64,
}

// ---- Mapping persistence (webapp-owned config; the drag-drop target) ----

pub type Mapping = BTreeMap<String, Assignment>;

/// Load the LM-category → [`Assignment`] mapping, leniently (ADR 0105 Decision 1).
/// The file is gitignored webapp config, so the shape is changed outright: a
/// legacy ADR-0104 `"flex"` value folds to [`Assignment::Unmodeled`] (itemize-or-
/// surface, never silently attribute to a goal). Unparseable entries are dropped.
pub fn load_mapping(path: &Path) -> Mapping {
    let Ok(s) = std::fs::read_to_string(path) else {
        return Mapping::new(); // absent ⇒ everything unmapped (expected first run)
    };
    let Ok(raw) = serde_json::from_str::<BTreeMap<String, serde_json::Value>>(&s) else {
        return Mapping::new();
    };
    raw.into_iter()
        .filter_map(|(k, v)| assignment_from_legacy(&v).map(|a| (k, a)))
        .collect()
}

/// Coerce a stored mapping value into an [`Assignment`], accepting both the new
/// shape (`"essential"` / `"unmodeled"` / `{"goal":"id"}`) and the legacy ADR-0104
/// `"flex"` (→ `Unmodeled`). Unknown ⇒ `None` (dropped).
fn assignment_from_legacy(v: &serde_json::Value) -> Option<Assignment> {
    if let Some(s) = v.as_str() {
        return match s {
            "essential" => Some(Assignment::Essential),
            "unmodeled" => Some(Assignment::Unmodeled),
            "flex" => Some(Assignment::Unmodeled), // legacy ADR-0104 bucket
            _ => None,
        };
    }
    serde_json::from_value::<Assignment>(v.clone()).ok()
}

pub fn save_mapping(path: &Path, mapping: &Mapping) -> Result<()> {
    let s = serde_json::to_string_pretty(mapping)?;
    std::fs::write(path, s).with_context(|| format!("writing LM mapping {}", path.display()))
}

// ---- Account ingest ----

/// Collect the configured LM accounts from env. Missing/empty tokens are
/// skipped (not an error) so the route degrades gracefully.
pub fn accounts_from_env(settings: &SpendingSettings) -> Vec<(String, String)> {
    settings
        .accounts
        .iter()
        .filter_map(|account| {
            std::env::var(&account.token_env)
                .ok()
                .filter(|t| !t.trim().is_empty())
                .map(|token| (account.label.clone(), token))
        })
        .collect()
}

async fn lm_get<T: for<'de> Deserialize<'de>>(
    client: &reqwest::Client,
    token: &str,
    path: &str,
) -> Result<T> {
    let resp = client
        .get(format!("{LM_BASE}{path}"))
        .bearer_auth(token)
        .send()
        .await
        .with_context(|| format!("GET {path}"))?;
    let status = resp.status();
    let body = resp.text().await.unwrap_or_default();
    if !status.is_success() {
        anyhow::bail!("Lunch Money {path} returned {status}: {}", body);
    }
    serde_json::from_str(&body).with_context(|| format!("parsing {path} response"))
}

/// A transaction's spend in USD. Prefer LM's `to_base` (already converted to the
/// account's primary currency — USD, guaranteed by [`assert_usd_base`] — at the
/// transaction's contemporaneous rate). Fall back to the raw `amount` string only
/// when `to_base` is absent, which LM only does on single-currency books where the
/// two are equal.
fn txn_usd(to_base: Option<f64>, amount: &str) -> f64 {
    to_base.unwrap_or_else(|| amount.trim().parse().unwrap_or(0.0))
}

/// Loudly reject an account whose LM primary currency isn't USD — `to_base` is
/// "converted to the primary currency", so a non-USD base would make every total
/// silently wrong rather than USD. Better a clear 500 than a mislabeled figure.
async fn assert_usd_base(client: &reqwest::Client, token: &str, label: &str) -> Result<()> {
    let me: LmMe = lm_get(client, token, "/v1/me").await?;
    if !me.primary_currency.eq_ignore_ascii_case("usd") {
        anyhow::bail!(
            "Lunch Money account '{label}' has primary currency '{}', not USD — \
             observed spend is read from `to_base` (the primary-currency amount), so \
             the base must be USD. Change it in LM settings or point this account elsewhere.",
            me.primary_currency
        );
    }
    Ok(())
}

fn observation_window(
    settings: &SpendingSettings,
    today: NaiveDate,
) -> (String, String, f64, String) {
    // Compare complete months; partial months are not annualized.
    let start = settings
        .window_start
        .filter(|s| *s < today)
        .unwrap_or_else(|| today.checked_sub_months(Months::new(12)).unwrap_or(today));
    // First day of the current month — the exclusive end of the completed window.
    let month_start = NaiveDate::from_ymd_opt(today.year(), today.month(), 1).unwrap_or(today);
    let completed_months = if month_start > start {
        (month_start.year() - start.year()) * 12 + month_start.month() as i32 - start.month() as i32
    } else {
        0
    };
    // `end` is the last day we count; `annualize` scales the window total to a year.
    let (end, annualize, span_note) = if completed_months >= 1 {
        let last_day = month_start.pred_opt().unwrap_or(month_start);
        (
            last_day,
            12.0 / completed_months as f64,
            format!("{completed_months} completed month(s)"),
        )
    } else {
        // Degenerate: the whole window sits inside the current month — no completed
        // month to annualize by, so fall back to elapsed-time over the actual span.
        let ye = ((today - start).num_days() as f64 / 365.25).max(1.0 / 365.25);
        (today, 1.0 / ye, format!("{ye:.2} yr elapsed (partial)"))
    };
    let (start_s, end_s) = (
        start.format("%Y-%m-%d").to_string(),
        end.format("%Y-%m-%d").to_string(),
    );

    (start_s, end_s, annualize, span_note)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ObservedAccount {
    label: String,
    primary_currency: String,
    categories: Vec<LmCategory>,
    transactions: Vec<LmTxn>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InventedObservations {
    schema_version: u32,
    invented: bool,
    as_of: chrono::DateTime<Utc>,
    window_start: String,
    window_end: String,
    accounts: Vec<ObservedAccount>,
}

pub fn demo_year(path: &Path) -> Result<i32> {
    let fixture: InventedObservations = serde_json::from_slice(&std::fs::read(path)?)?;
    anyhow::ensure!(
        fixture.schema_version == 1 && fixture.invented,
        "Unsupported invented spending fixture"
    );
    Ok(fixture.as_of.year())
}

pub fn demo_spending(
    path: &Path,
    settings: &SpendingSettings,
    mapping: &Mapping,
    cad_usd: f64,
    authored_essential_usd: f64,
    income_lines: Vec<IncomeLineRef>,
) -> Result<SpendingObserved> {
    anyhow::ensure!(
        domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
        "Invented spending requires demo mode"
    );
    let fixture: InventedObservations = serde_json::from_slice(&std::fs::read(path)?)?;
    anyhow::ensure!(
        fixture.schema_version == 1 && fixture.invented,
        "Unsupported invented spending fixture"
    );
    let (start, end, _, _) = observation_window(settings, fixture.as_of.date_naive());
    anyhow::ensure!(
        fixture.window_start == start && fixture.window_end == end,
        "Invented observations do not cover the configured window"
    );
    let mut observed = aggregate(
        fixture.accounts,
        fixture.as_of,
        settings,
        mapping,
        cad_usd,
        authored_essential_usd,
        income_lines,
    )?;
    observed
        .notes
        .push("DEMO: invented observations; no live account connection".into());
    Ok(observed)
}

/// The core aggregation. `cad_usd` brings CAD into the plan's USD units;
/// `authored_essential_usd` is the plan's annual essential floor (from the
/// read-model, computed by the caller — the LM ingest itself stays plan-agnostic).
pub async fn fetch_spending(
    accounts: &[(String, String)],
    settings: &SpendingSettings,
    mapping: &Mapping,
    cad_usd: f64,
    authored_essential_usd: f64,
    income_lines: Vec<IncomeLineRef>,
) -> Result<SpendingObserved> {
    crate::runtime::require_private_connector()?;
    let now = Utc::now();
    let (start, end, _, _) = observation_window(settings, now.date_naive());
    let client = reqwest::Client::new();
    let mut observations = Vec::new();
    for (label, token) in accounts {
        assert_usd_base(&client, token, label).await?;
        let cats: LmCategories = lm_get(&client, token, "/v1/categories").await?;
        let path = format!("/v1/transactions?start_date={start}&end_date={end}");
        let txns: LmTxns = lm_get(&client, token, &path).await?;
        observations.push(ObservedAccount {
            label: label.clone(),
            primary_currency: "USD".into(),
            categories: cats.categories,
            transactions: txns.transactions,
        });
    }
    aggregate(
        observations,
        now,
        settings,
        mapping,
        cad_usd,
        authored_essential_usd,
        income_lines,
    )
}

fn aggregate(
    accounts: Vec<ObservedAccount>,
    now: chrono::DateTime<Utc>,
    settings: &SpendingSettings,
    mapping: &Mapping,
    cad_usd: f64,
    authored_essential_usd: f64,
    income_lines: Vec<IncomeLineRef>,
) -> Result<SpendingObserved> {
    settings.validate()?;
    let (start_s, end_s, annualize, span_note) = observation_window(settings, now.date_naive());
    let mut per_cat: BTreeMap<String, f64> = BTreeMap::new(); // name → window USD spend
    let mut per_cat_amounts: BTreeMap<String, Vec<f64>> = BTreeMap::new(); // name → per-txn USD
    // INCOME side (ADR 0110), kept separate from the expense accumulators so no
    // spend total moves: name → window USD inflow, and per-txn inflow magnitudes.
    let mut per_inc: BTreeMap<String, f64> = BTreeMap::new();
    let mut per_inc_amounts: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut income_names: std::collections::BTreeSet<String> = Default::default();
    let mut all_names: std::collections::BTreeSet<String> = Default::default();
    let mut group_of: BTreeMap<String, String> = BTreeMap::new(); // name → parent group name
    let mut accounts_of: BTreeMap<String, std::collections::BTreeSet<String>> = Default::default();
    let mut notes: Vec<String> = Vec::new();

    let mut labels = std::collections::BTreeSet::new();
    for ObservedAccount {
        label,
        primary_currency,
        categories,
        transactions,
    } in accounts
    {
        anyhow::ensure!(
            primary_currency.eq_ignore_ascii_case("USD"),
            "Observed account must use USD base currency"
        );
        anyhow::ensure!(
            !label.is_empty() && labels.insert(label.clone()),
            "Observed accounts need unique labels"
        );
        // First pass: full id→name (incl. groups) so leaf group_id resolves.
        let id_name: BTreeMap<i64, String> =
            categories.iter().map(|c| (c.id, c.name.clone())).collect();
        // Second pass: classify leaves (skip GROUP containers from the palette).
        for c in &categories {
            if c.is_income {
                income_names.insert(c.name.clone());
            }
            if c.is_group {
                continue; // a parent container, not a mappable leaf
            }
            all_names.insert(c.name.clone());
            accounts_of
                .entry(c.name.clone())
                .or_default()
                .insert(label.to_string());
            if let Some(g) = c.group_id.and_then(|gid| id_name.get(&gid)) {
                group_of.entry(c.name.clone()).or_insert_with(|| g.clone());
            }
        }
        let n = transactions.len();
        for t in transactions {
            // USD via LM's own contemporaneous conversion (see `txn_usd`).
            let usd = txn_usd(t.to_base, &t.amount);
            let name = t
                .category_id
                .and_then(|id| id_name.get(&id).cloned())
                .unwrap_or_else(|| "Uncategorized".to_string());
            if income_names.contains(&name) {
                // Income category (ADR 0110): report NET — inflows minus any
                // outflows filed under the same category. LM signs an inflow
                // NEGATIVE and an outflow POSITIVE, so `-usd` adds a deposit and
                // subtracts an in-category cost. This respects a line whose
                // deposits already carry their own expenses (a contractor line net
                // of its business costs — the plan's `self_employment_net` basis;
                // primary member, 2026-07-01), instead of dropping those costs on the floor.
                *per_inc.entry(name.clone()).or_insert(0.0) += -usd;
                // Bootstrap band material: only the INFLOW magnitudes (the recurring
                // deposit signal). The point estimate is net and the band is
                // recentered on it downstream, so the small offsetting costs shift
                // the level without inflating the band width.
                if usd < 0.0 {
                    per_inc_amounts.entry(name.clone()).or_default().push(-usd);
                }
                all_names.insert(name);
            } else {
                // Expense category: positive = outflow (LM default sign); skip
                // credits/refunds (usd <= 0).
                if usd > 0.0 {
                    *per_cat.entry(name.clone()).or_insert(0.0) += usd;
                    per_cat_amounts.entry(name.clone()).or_default().push(usd);
                    all_names.insert(name);
                }
            }
        }
        notes.push(format!("{label}: {n} transactions"));
    }

    // Roll categories up by assignment via the mapping.
    let (mut essential, mut unmodeled, mut excluded) = (0.0, 0.0, 0.0);
    let mut per_goal: BTreeMap<String, f64> = BTreeMap::new();
    let mut categories: Vec<CategoryRow> = Vec::new();
    for name in &all_names {
        if income_names.contains(name) {
            continue; // income categories aren't spend; keep them out of the palette
        }
        // Window total → ANNUAL run-rate (the window is <12 months).
        let ttm = per_cat.get(name).copied().unwrap_or(0.0) * annualize;
        let assignment = mapping.get(name).cloned();
        match &assignment {
            Some(Assignment::Essential) => essential += ttm,
            Some(Assignment::Unmodeled) => unmodeled += ttm,
            Some(Assignment::Goal(id)) => *per_goal.entry(id.clone()).or_insert(0.0) += ttm,
            // An EXPENSE category mapped to an income line is a stale/mis-drag
            // (income targets belong to income categories) — don't fold it into
            // any spend total; leave it in the excluded pool.
            Some(Assignment::Income(_)) => excluded += ttm,
            None => excluded += ttm,
        }
        categories.push(CategoryRow {
            name: name.clone(),
            assignment,
            ttm_usd: ttm,
            amounts: per_cat_amounts.get(name).cloned().unwrap_or_default(),
            group: group_of.get(name).cloned(),
            accounts: accounts_of
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default(),
        });
    }

    for row in &settings.manual {
        match &row.assignment {
            Assignment::Essential => essential += row.ttm_usd,
            Assignment::Goal(goal) => *per_goal.entry(goal.clone()).or_insert(0.0) += row.ttm_usd,
            Assignment::Unmodeled => unmodeled += row.ttm_usd,
            Assignment::Income(_) => anyhow::bail!("Manual spending cannot target income"),
        }
    }
    notes.push(format!(
        "{} configured manual annual USD spending entries included",
        settings.manual.len()
    ));
    notes.push(format!("observed spend uses Lunch Money contemporaneous FX; authored CAD floor converted at {cad_usd} USD/CAD"));
    notes.push(format!(
        "window {start_s} → {end_s} ({span_note}) annualized ×{annualize:.2}"
    ));

    // Biggest categories first — most useful for the drag palette.
    categories.sort_by(|a, b| {
        b.ttm_usd
            .partial_cmp(&a.ttm_usd)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let goals: Vec<GoalObserved> = per_goal
        .into_iter()
        .map(|(id, ttm_usd)| GoalObserved { id, ttm_usd })
        .collect();

    // INCOME palette (ADR 0110): one row per income LEAF category (income_names ∩
    // the non-group leaves in all_names), annualized, carrying its per-txn inflow
    // amounts for the frontend bootstrap. Kept separate from `categories`.
    let mut income_categories: Vec<CategoryRow> = Vec::new();
    for name in &all_names {
        if !income_names.contains(name) {
            continue;
        }
        let ttm = per_inc.get(name).copied().unwrap_or(0.0) * annualize;
        income_categories.push(CategoryRow {
            name: name.clone(),
            assignment: mapping.get(name).cloned(),
            ttm_usd: ttm,
            amounts: per_inc_amounts.get(name).cloned().unwrap_or_default(),
            group: group_of.get(name).cloned(),
            accounts: accounts_of
                .get(name)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default(),
        });
    }
    income_categories.sort_by(|a, b| {
        b.ttm_usd
            .partial_cmp(&a.ttm_usd)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    notes.push(format!(
        "{} income categories tracked; investment income (dividends) belongs to \
         returns/tax, not income calibration (ADR 0110)",
        income_categories.len()
    ));

    let manual = settings.manual.clone();

    Ok(SpendingObserved {
        window_start: start_s,
        window_end: end_s,
        fetched_at: now.to_rfc3339(),
        cad_usd,
        authored_essential_usd,
        essential_usd: essential,
        goals,
        unmodeled_usd: unmodeled,
        excluded_usd: excluded,
        manual,
        categories,
        income_categories,
        income_lines,
        notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invented_transactions_use_the_same_window_mapping_and_income_accounting() {
        let settings: SpendingSettings = serde_json::from_value(serde_json::json!({
            "window_start":"2040-01-01", "accounts":[],
            "manual":[{"assignment":"essential","ttm_usd":60}]
        }))
        .unwrap();
        let account: ObservedAccount = serde_json::from_value(serde_json::json!({
            "label":"Invented checking", "primary_currency":"USD",
            "categories":[{"id":1,"name":"Food"},{"id":2,"name":"Pay","is_income":true},
                          {"id":3,"name":"Hobby"}],
            "transactions":[{"category_id":1,"amount":"200","to_base":200},
                            {"category_id":1,"amount":"-10","to_base":-10},
                            {"category_id":2,"amount":"-1000","to_base":-1000},
                            {"category_id":2,"amount":"20","to_base":20},
                            {"category_id":3,"amount":"50","to_base":50}]
        }))
        .unwrap();
        let mapping = BTreeMap::from([
            ("Food".into(), Assignment::Essential),
            ("Pay".into(), Assignment::Income("work".into())),
            ("Hobby".into(), Assignment::Goal("leisure".into())),
        ]);
        let now = "2040-03-01T00:00:00Z".parse().unwrap();
        let value = aggregate(vec![account], now, &settings, &mapping, 0.7, 1200., vec![]).unwrap();
        assert_eq!(value.window_end, "2040-02-29");
        // Two completed months: annualize x6. Preserve live ingest's existing
        // expense-credit exclusion and NET income conventions.
        assert_eq!(value.essential_usd, 1260.);
        assert_eq!(value.income_categories[0].ttm_usd, 5880.);
        assert_eq!(value.goals[0].ttm_usd, 300.);
        assert_eq!(value.income_categories[0].amounts, vec![1000.]);
    }

    #[test]
    fn offline_and_live_aggregation_reject_non_usd_observations() {
        let settings: SpendingSettings = serde_json::from_value(serde_json::json!({
            "window_start":null,"manual":[],"accounts":[]
        }))
        .unwrap();
        let account: ObservedAccount = serde_json::from_value(serde_json::json!({
            "label":"Example","primary_currency":"CAD","categories":[],"transactions":[]
        }))
        .unwrap();
        assert!(
            aggregate(
                vec![account],
                "2040-03-01T00:00:00Z".parse().unwrap(),
                &settings,
                &Mapping::new(),
                0.7,
                0.,
                vec![]
            )
            .is_err()
        );
    }

    #[test]
    fn observation_settings_reject_ambiguous_accounts_and_income_as_spending() {
        let settings = |accounts: serde_json::Value, manual: serde_json::Value| {
            serde_json::from_value::<SpendingSettings>(serde_json::json!({
                "window_start": "2025-01-01", "accounts": accounts, "manual": manual
            }))
            .unwrap()
        };
        let account = serde_json::json!({"label":"Example", "token_env":"DEMO_TOKEN"});
        assert!(
            settings(serde_json::json!([account]), serde_json::json!([]))
                .validate()
                .is_ok()
        );
        assert!(
            settings(serde_json::json!([account, account]), serde_json::json!([]))
                .validate()
                .is_err()
        );
        let invalid = serde_json::json!({"label":"Example", "token_env":"not a key"});
        assert!(
            settings(serde_json::json!([invalid]), serde_json::json!([]))
                .validate()
                .is_err()
        );
        let row =
            |assignment, amount| serde_json::json!([{"assignment":assignment,"ttm_usd":amount}]);
        assert!(
            settings(
                serde_json::json!([]),
                row(serde_json::json!("essential"), -1.)
            )
            .validate()
            .is_err()
        );
        assert!(
            settings(
                serde_json::json!([]),
                row(serde_json::json!({"income":"salary"}), 10.)
            )
            .validate()
            .is_err()
        );
    }

    #[test]
    fn txn_usd_prefers_to_base_falls_back_to_amount() {
        // LM already converted foreign spend to the USD base — trust `to_base`.
        assert_eq!(txn_usd(Some(53.19), "72.90"), 53.19); // e.g. CAD 72.90 → USD 53.19
        assert_eq!(txn_usd(Some(100.0), "100.00"), 100.0); // native USD txn
        // `to_base` absent ⇒ fall back to the raw amount string.
        assert_eq!(txn_usd(None, "42.50"), 42.50);
        assert_eq!(txn_usd(None, "  "), 0.0); // unparseable ⇒ 0, not a panic
    }

    #[test]
    fn mapping_round_trips_through_file() {
        let dir = std::env::temp_dir().join(format!("lm_map_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("m.json");
        let mut m = Mapping::new();
        m.insert("Groceries".into(), Assignment::Essential);
        m.insert("Dining".into(), Assignment::Goal("luxe".into()));
        m.insert("Estate restructuring".into(), Assignment::Unmodeled);
        save_mapping(&path, &m).unwrap();
        let back = load_mapping(&path);
        assert_eq!(back.get("Groceries"), Some(&Assignment::Essential));
        assert_eq!(back.get("Dining"), Some(&Assignment::Goal("luxe".into())));
        assert_eq!(
            back.get("Estate restructuring"),
            Some(&Assignment::Unmodeled)
        );
        // Absent file ⇒ empty mapping, not an error.
        assert!(load_mapping(&dir.join("nope.json")).is_empty());
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn income_assignment_serializes_as_tagged_object() {
        // The frontend + mapping file speak `{"income":"<id>"}` (ADR 0110), the
        // income analogue of the goal target's `{"goal":"<id>"}`.
        let a = Assignment::Income("member_a_salaryary".into());
        assert_eq!(
            serde_json::to_string(&a).unwrap(),
            r#"{"income":"member_a_salaryary"}"#
        );
        // …and the lenient reader round-trips it (it isn't a legacy string form).
        let v: serde_json::Value =
            serde_json::from_str(r#"{"income":"member_a_salaryary"}"#).unwrap();
        assert_eq!(
            assignment_from_legacy(&v),
            Some(Assignment::Income("member_a_salaryary".into()))
        );
    }

    #[test]
    fn income_mapping_round_trips_through_file() {
        let dir = std::env::temp_dir().join(format!("lm_income_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("m.json");
        let mut m = Mapping::new();
        m.insert(
            "Paycheck".into(),
            Assignment::Income("member_a_salaryary".into()),
        );
        m.insert("Dividends".into(), Assignment::Unmodeled); // investment income sink
        save_mapping(&path, &m).unwrap();
        let back = load_mapping(&path);
        assert_eq!(
            back.get("Paycheck"),
            Some(&Assignment::Income("member_a_salaryary".into()))
        );
        assert_eq!(back.get("Dividends"), Some(&Assignment::Unmodeled));
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn legacy_flex_value_folds_to_unmodeled() {
        let dir = std::env::temp_dir().join(format!("lm_legacy_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("legacy.json");
        // An ADR-0104-era mapping file: bare "essential"/"flex" string values.
        std::fs::write(&path, r#"{"Groceries":"essential","Dining":"flex"}"#).unwrap();
        let m = load_mapping(&path);
        assert_eq!(m.get("Groceries"), Some(&Assignment::Essential));
        assert_eq!(m.get("Dining"), Some(&Assignment::Unmodeled)); // flex → unmodeled
        std::fs::remove_dir_all(&dir).ok();
    }
}
