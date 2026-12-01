//! `merrillfront-web` — the thin read-model webserver (ADR 0077 §2).
//!
//! A projection + cheap-derivation layer: it reads finplan plan artifacts and
//! serves the [`read_model`] views. **No compute half** — it never triggers a
//! simulation; heavy scoring stays offline on the box (ADR 0077 explicitly
//! rejects a job/worker organ). Economic read paths do not run stochastic
//! compute. Exposure freshness alone reads the calendar date; the separate
//! public-source refresh POST updates local constituent receipts.
//!
//! Routes (Plan Viewer, want #1):
//! - `GET /health`        → liveness probe.
//! - `GET /api/plan-view` → the materialized [`read_model::PlanView`] for the
//!   configured plan (`?strategy=` overrides the default strategy label).
//!
//! Routes (spending-adherence, `cxygzk` / ADR 0104, per-goal ADR 0105, income
//! ADR 0110):
//! - `GET /api/spending`    → observed TTM run-rate split into `essential`,
//!   per-`goal`, `unmodeled`, and `excluded` from configured Lunch Money accounts
//!   and manual contributions, plus the per-category palette for the drag-drop.
//!   Also carries the INCOME side (ADR 0110): the income-category palette +
//!   the plan's income-line references (from the read-model), for calibrating
//!   observed inflow against the plan's authored income assumptions.
//! - `GET /api/lm-mapping`  → the current LM-category → assignment mapping.
//! - `PUT /api/lm-mapping`  → persist a new mapping (the drag-drop write seam —
//!   webapp-owned config, not a domain mutation; ADR 0104 §2 / 0105 §1).
//!
//! Routes (plan identity + the `/plan` priority editor, ADR 0108):
//! - `GET /api/plan-fingerprint`  → the LIVE plan's ADR 0108 §4 identity hash;
//!   the UI compares it to the served run's `run.json.plan_hash` and gates the
//!   MC-backed views on mismatch.
//! - `POST /api/plan-priorities`  → rewrite the ranked goal stack's `priority:`
//!   integers in the plan YAML (surgical, comment-preserving; validated by a
//!   full reload before the file is atomically replaced). This is the ONE
//!   domain-config write the server performs — priority integers only, still
//!   no simulation on the request path (ADR 0108 §8 narrows ADR 0077's
//!   no-mutation rule to exactly this seam).
//!
//! Configuration uses explicit installed resources and external runtime data (ADR 0147).
//! The supported launcher validates the installation before starting this server.
//! Configuration:
//! - `MERRILLFRONT_PLAN`     — explicit absolute private or synthetic plan YAML path.
//! - `MERRILLFRONT_STRATEGY` — strategy label (default `tpawg-with-housing`).
//! - `MERRILLFRONT_BIND`     — listen addr (default `127.0.0.1:8787`).
//! - `LUNCH_MONEY_KEY_SHARED` / `LUNCH_MONEY_KEY_PERSONAL` — LM bearer tokens
//!   (loaded only from an explicit environment file; server-side only).
//! - `LM_MAPPING_PATH`       — mapping JSON file (default under the explicit runtime state directory).
//! - `LM_CAD_USD`            — CAD→USD spot for the plan's authored CAD floor; default 0.73. Observed LM spend is
//!   read from each transaction's `to_base` (LM's own contemporaneous conversion),
//!   so it does NOT use this rate.

mod exposures;
mod lunch_money;
mod planning;
mod runtime;
mod trades;

use axum::{
    Json, Router,
    extract::{Query, State},
    http::StatusCode,
    response::{IntoResponse, Response},
    routing::get,
};
use chrono::Datelike;
use lunch_money::{Mapping, SpendingObserved};
use read_model::PlanView;
use serde::Deserialize;
use std::path::PathBuf;
use std::sync::Arc;
use tower_http::cors::CorsLayer;

/// Server config — the single plan this instance projects + the LM-ingest
/// config. Cloned cheaply into each handler via `Arc`.
struct AppState {
    plan_path: PathBuf,
    strategy: String,
    /// LM-category → bucket mapping file (drag-drop persists here).
    mapping_path: PathBuf,
    /// CAD→USD spot for the plan's authored CAD floor. Observed LM spend uses each txn's `to_base`, not this rate.
    cad_usd: f64,
    mapping_lock: std::sync::Mutex<()>,
}

fn main() -> anyhow::Result<()> {
    runtime::load_environment()?;
    tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()?
        .block_on(run())
}

async fn run() -> anyhow::Result<()> {
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env().unwrap_or_else(|_| "info".into()),
        )
        .init();

    let plan_path = runtime::required_path("MERRILLFRONT_PLAN")?;
    let state_dir = runtime::required_path("MERRILLFRONT_STATE_DIR")?;
    runtime::validate_storage(&plan_path, &state_dir)?;
    let strategy =
        std::env::var("MERRILLFRONT_STRATEGY").unwrap_or_else(|_| "tpawg-with-housing".to_string());
    let bind = std::env::var("MERRILLFRONT_BIND").unwrap_or_else(|_| "127.0.0.1:8787".to_string());
    let bind = runtime::listener(&bind)?;
    let mapping_path = runtime::mapping_path(&state_dir)?;
    let cad_usd = std::env::var("LM_CAD_USD")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0.73);

    let state = Arc::new(AppState {
        plan_path,
        strategy,
        mapping_path,
        cad_usd,
        mapping_lock: std::sync::Mutex::new(()),
    });
    let assets = runtime::required_path("MERRILLFRONT_APP_ROOT")?.join("web/dist");
    anyhow::ensure!(
        assets.join("index.html").is_file(),
        "Installed frontend assets are missing"
    );
    let app = installed_frontend(app(state), &assets);

    let listener = tokio::net::TcpListener::bind(bind).await?;
    tracing::info!("merrillfront-web listening on http://{bind}");
    axum::serve(listener, app).await?;
    Ok(())
}

/// Known browser routes serve the app successfully. Missing assets and API
/// routes must remain 404s, rather than returning an HTML error-page fallback.
fn installed_frontend(mut router: Router, assets: &std::path::Path) -> Router {
    let page = axum::routing::get_service(tower_http::services::ServeFile::new(
        assets.join("index.html"),
    ));
    for path in [
        "/",
        "/plan",
        "/plan/",
        "/check",
        "/check/",
        "/optimize",
        "/optimize/",
    ] {
        router = router.route(path, page.clone());
    }
    router.fallback_service(tower_http::services::ServeDir::new(assets))
}

/// Build the router. Split out so tests can exercise it without binding a port.
fn app(state: Arc<AppState>) -> Router {
    Router::new()
        .route("/health", get(health))
        .route("/api/runtime-info", get(runtime_info))
        .route(
            "/api/planning/preview",
            axum::routing::post(planning::preview),
        )
        .route("/api/planning/forks", get(planning::forks))
        .route("/api/planning/spending", get(spending))
        .route("/api/planning/goals", get(planning::goals))
        .route(
            "/api/planning/mapping",
            get(get_mapping).put(planning::save_mapping),
        )
        .route(
            "/api/planning/allocation-target",
            get(planning::active_allocation_target).post(planning::allocation_target),
        )
        .route("/api/planning/context", get(planning::context_identity))
        .route(
            "/api/planning/native-search",
            get(planning::native_search_status).post(planning::native_search_start),
        )
        .route(
            "/api/planning/allocation-settings",
            get(allocation_settings),
        )
        .route("/api/plan-view", get(plan_view))
        .route("/api/planning/exposures", get(exposures::view))
        .route("/api/planning/trades", get(trades::current))
        .route(
            "/api/planning/trades/recommend",
            axum::routing::post(trades::recommend),
        )
        .route("/api/planning/trades/review", get(trades::review))
        .route("/api/planning/trades/sells", get(trades::sells))
        .route("/api/planning/trades/buys", get(trades::buys))
        .route(
            "/api/planning/exposures/refresh",
            axum::routing::post(exposures::refresh),
        )
        .route("/api/spending", get(spending))
        .route("/api/lm-mapping", get(get_mapping).put(put_mapping))
        .route("/api/plan-fingerprint", get(plan_fingerprint))
        .route("/api/plan-priorities", axum::routing::post(post_priorities))
        // Private household facts and exact tax lots are available only to the
        // two local frontends, never to arbitrary browser origins.
        .layer(
            CorsLayer::new()
                .allow_origin([
                    "http://127.0.0.1:5173"
                        .parse::<axum::http::HeaderValue>()
                        .unwrap(),
                    "http://localhost:5173".parse().unwrap(),
                    "http://127.0.0.1:5174".parse().unwrap(),
                    "http://localhost:5174".parse().unwrap(),
                ])
                .allow_methods([
                    axum::http::Method::GET,
                    axum::http::Method::POST,
                    axum::http::Method::PUT,
                ])
                .allow_headers([axum::http::header::CONTENT_TYPE]),
        )
        .with_state(state)
}

async fn runtime_info() -> Result<Json<serde_json::Value>, AppError> {
    let mode = domain::RuntimeMode::current().map_err(anyhow::Error::from)?;
    Ok(Json(serde_json::json!({
        "schema_version":1,
        "market_data_profile":market::DATA_PROFILE,
        "synthetic_data":market::SYNTHETIC_DATA || home_cost::SYNTHETIC_DATA,
        "synthetic_housing_data":home_cost::SYNTHETIC_DATA,
        "mode":mode.as_str()
    })))
}

async fn allocation_settings() -> Result<Json<serde_json::Value>, AppError> {
    let path = runtime::required_path("IBKR_TRANSITION_CONFIG")?;
    let config: serde_yaml::Value =
        serde_yaml::from_str(&std::fs::read_to_string(path).map_err(anyhow::Error::from)?)
            .map_err(anyhow::Error::from)?;
    let reserve = config["min_cash_reserve"]
        .as_f64()
        .filter(|v| v.is_finite() && *v >= 0.0)
        .ok_or_else(|| anyhow::anyhow!("IBKR min_cash_reserve must be a nonnegative number"))?;
    Ok(Json(serde_json::json!({"min_cash_reserve_usd":reserve})))
}

async fn health() -> &'static str {
    "ok"
}

#[derive(Deserialize)]
struct PlanViewParams {
    /// Optional strategy-label override (else the server's configured default).
    strategy: Option<String>,
    /// Optional target equity fraction E* (the robust hold, `[0, 1]`). When set,
    /// each account carries a rebalance recommendation (OPTIMIZE tab). The
    /// frontend passes the E* it reads off the tensor masthead.
    e_star: Option<f64>,
    /// Owner objective for the recommendation (ADR 0114): `wealth` (tax tiers
    /// primary, owner the within-tier tiebreak) or `redistribution` (owner
    /// primary — the less-wealthy partner maxes equity; the default). Inert
    /// without E*.
    objective: Option<read_model::RebalanceObjective>,
}

async fn plan_view(
    State(state): State<Arc<AppState>>,
    Query(params): Query<PlanViewParams>,
) -> Result<Json<PlanView>, AppError> {
    let strategy = params.strategy.or_else(|| Some(state.strategy.clone()));
    let objective = params.objective.unwrap_or_default();
    let pv = read_model::build_plan_view(&state.plan_path, strategy, params.e_star, objective)?;
    Ok(Json(pv))
}

/// Observed TTM spending per bucket (Lunch Money both accounts + partner),
/// plus the per-category palette for the drag-drop mapping. Holds the secret
/// tokens server-side and returns only aggregates — raw transactions never
/// cross the wire.
async fn spending(State(state): State<Arc<AppState>>) -> Result<Json<SpendingObserved>, AppError> {
    let settings = lunch_money::SpendingSettings::load(&runtime::required_path(
        "MERRILLFRONT_SPENDING_CONFIG",
    )?)?;
    let mapping = lunch_money::load_mapping(&state.mapping_path);
    // One read of the plan supplies BOTH plan-side references: the authored
    // essentials floor (ADR 0106) and the income-line references (ADR 0110).
    // Degrade gracefully if the plan won't load (the LM ingest still works).
    let pv = read_model::build_plan_view(
        &state.plan_path,
        Some(state.strategy.clone()),
        None,
        Default::default(),
    )
    .ok();
    // The plan's authored annual essential floor (read-model monthly_now ×12,
    // CAD→USD) — the reference the observed essentials band is tested against.
    let authored_essential_usd = pv
        .as_ref()
        .map(|pv| {
            (pv.essentials.monthly_now.usd + pv.essentials.monthly_now.cad * state.cad_usd) * 12.0
        })
        .unwrap_or(0.0);
    // The plan's income-line references for the current year (ADR 0110) — the
    // point each mapped income run-rate is calibrated against.
    let demo =
        domain::RuntimeMode::current().map_err(anyhow::Error::from)? == domain::RuntimeMode::Demo;
    let year = if demo {
        lunch_money::demo_year(&runtime::required_path("MERRILLFRONT_DEMO_SPENDING")?)?
    } else {
        chrono::Utc::now().year()
    };
    let income_lines = pv
        .as_ref()
        .map(|pv| income_lines_for(pv, year, state.cad_usd))
        .unwrap_or_default();
    if demo {
        return Ok(Json(lunch_money::demo_spending(
            &runtime::required_path("MERRILLFRONT_DEMO_SPENDING")?,
            &settings,
            &mapping,
            state.cad_usd,
            authored_essential_usd,
            income_lines,
        )?));
    }
    runtime::require_private_connector()?;
    let accounts = lunch_money::accounts_from_env(&settings);
    let observed = lunch_money::fetch_spending(
        &accounts,
        &settings,
        &mapping,
        state.cad_usd,
        authored_essential_usd,
        income_lines,
    )
    .await?;
    Ok(Json(observed))
}

/// Build the plan's income-line references (ADR 0110) for `year`, in USD. Income
/// is authored + deterministic, so the reference is a live read-model derivation
/// (no Monte Carlo, no artifact) — the income analogue of `authored_essential_usd`.
/// Only lines active in `year` (`start_year..=end_year`) are included; CAD lines
/// convert at the authored `cad_usd` spot. The window is the plan's year 1, so no
/// real-growth term is applied (ADR 0110 trade-off).
fn income_lines_for(pv: &PlanView, year: i32, cad_usd: f64) -> Vec<lunch_money::IncomeLineRef> {
    pv.income
        .iter()
        .filter(|i| i.start_year.map(|s| s <= year).unwrap_or(true) && year <= i.end_year)
        .map(|i| {
            let rate = if i.currency.eq_ignore_ascii_case("cad") {
                cad_usd
            } else {
                1.0
            };
            lunch_money::IncomeLineRef {
                id: i.name.clone(),
                label: i.label.clone(),
                earner: i.earner.clone(),
                planned_usd: i.amount_per_yr * rate,
            }
        })
        .collect()
}

/// The current LM-category → assignment mapping (drag-drop reads this to render
/// existing assignments).
async fn get_mapping(State(state): State<Arc<AppState>>) -> Json<Mapping> {
    Json(lunch_money::load_mapping(&state.mapping_path))
}

/// Persist a new mapping (the drag-drop write seam — webapp-owned config,
/// ADR 0104 §2; not a domain/event-log mutation).
async fn put_mapping(
    State(state): State<Arc<AppState>>,
    Json(mapping): Json<Mapping>,
) -> Result<StatusCode, AppError> {
    let _lock = state
        .mapping_lock
        .lock()
        .map_err(|_| AppError(anyhow::anyhow!("mapping lock poisoned")))?;
    lunch_money::save_mapping(&state.mapping_path, &mapping)?;
    Ok(StatusCode::NO_CONTENT)
}

/// The live plan's identity (ADR 0108 §4) — canonicalized YAML + referenced
/// input files. Cheap (no sim): safe to poll per page-load.
async fn plan_fingerprint(
    State(state): State<Arc<AppState>>,
) -> Result<Json<serde_json::Value>, AppError> {
    let hash = plan_loader::plan_fingerprint(&state.plan_path)
        .map_err(|e| AppError(anyhow::anyhow!(e)))?;
    Ok(Json(serde_json::json!({ "plan_hash": hash })))
}

/// The `/plan` editor's Save (ADR 0108 §8): a COMPLETE `goal id → priority`
/// reassignment of the ranked stack. The edit is surgical (only `priority:`
/// integers move; comments/formatting survive), then verified by a FULL plan
/// reload (compile-level validation) on a temp file before atomically
/// replacing the plan. Responds with the new fingerprint so the client can
/// refresh its drift state without a second round-trip.
async fn post_priorities(
    State(state): State<Arc<AppState>>,
    Json(req): Json<PrioritiesRequest>,
) -> Result<(StatusCode, Json<serde_json::Value>), Response> {
    let text = std::fs::read_to_string(&state.plan_path)
        .map_err(|e| bad_request(format!("reading plan: {e}")))?;
    let edited = plan_loader::set_goal_priorities(&text, &req.priorities)
        .map_err(|e| bad_request(format!("priority edit rejected: {e}")))?;
    // Validate the FULL load (schema + compile) against a sibling temp file so
    // relative refs (lots, templates) resolve — then swap atomically.
    let dir = state
        .plan_path
        .parent()
        .unwrap_or(std::path::Path::new("."));
    let tmp = dir.join(".plan-priorities.tmp.yaml");
    std::fs::write(&tmp, &edited).map_err(|e| bad_request(format!("writing temp: {e}")))?;
    if let Err(e) = plan_loader::load_plan(&tmp) {
        let _ = std::fs::remove_file(&tmp);
        return Err(bad_request(format!(
            "edited plan fails to load — rejected, file untouched: {e}"
        )));
    }
    std::fs::rename(&tmp, &state.plan_path)
        .map_err(|e| bad_request(format!("replacing plan: {e}")))?;
    let hash = plan_loader::plan_fingerprint(&state.plan_path)
        .map_err(|e| bad_request(format!("fingerprinting saved plan: {e}")))?;
    Ok((
        StatusCode::OK,
        Json(serde_json::json!({ "plan_hash": hash })),
    ))
}

#[derive(Deserialize)]
struct PrioritiesRequest {
    /// COMPLETE goal-id → priority assignment (every ranked goal, distinct ints).
    priorities: std::collections::BTreeMap<String, u32>,
}

/// Editor-input failures are the CLIENT's to fix (unknown goal, incomplete
/// assignment, unloadable result) — 400 with the reason, never a 500.
fn bad_request(msg: String) -> Response {
    tracing::warn!("plan-priorities rejected: {msg}");
    (StatusCode::BAD_REQUEST, msg).into_response()
}

/// Read-path error → 500. The server does no mutation, so the only failure mode
/// is a plan that won't load/compile; surface its message for debugging.
struct AppError(anyhow::Error);

impl From<anyhow::Error> for AppError {
    fn from(e: anyhow::Error) -> Self {
        AppError(e)
    }
}

impl IntoResponse for AppError {
    fn into_response(self) -> Response {
        tracing::error!("request failed: {:#}", self.0);
        (
            StatusCode::INTERNAL_SERVER_ERROR,
            format!("read-model error: {:#}", self.0),
        )
            .into_response()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use axum::body::Body;
    use axum::http::Request;
    use tower::ServiceExt; // oneshot

    fn test_app(plan: &str) -> Router {
        app(Arc::new(AppState {
            plan_path: plan.into(),
            strategy: "tpawg-with-housing".to_string(),
            mapping_path: "/nonexistent/lm_mapping.json".into(),
            cad_usd: 0.73,
            mapping_lock: std::sync::Mutex::new(()),
        }))
    }

    #[tokio::test]
    async fn health_ok() {
        let resp = test_app("/nonexistent")
            .oneshot(
                Request::builder()
                    .uri("/health")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
    }

    #[tokio::test]
    async fn private_household_api_does_not_grant_arbitrary_origins_access() {
        for (origin, allowed) in [
            ("http://127.0.0.1:5173", true),
            ("https://unrelated.example", false),
        ] {
            let response = test_app("/nonexistent")
                .oneshot(
                    Request::builder()
                        .uri("/health")
                        .header("origin", origin)
                        .body(Body::empty())
                        .unwrap(),
                )
                .await
                .unwrap();
            assert_eq!(
                response
                    .headers()
                    .get("access-control-allow-origin")
                    .is_some(),
                allowed
            );
        }
    }

    /// A minimal SYNTHETIC plan that passes the full load (ADR 0078: no real
    /// config in tests): two flex goals so a priorities reorder has work to do.
    const SYNTH_PLAN: &str = "\
evaluation_date: 2026-01-01
members:
  - { name: a, birth_year: 1990, sex: male }
expenses:
  essential: []
  flexible:
    - name: fun
      amount_per_yr: 1200
      end_year: 2050
    - name: travel_line
      amount_per_yr: 2400
      end_year: 2050
goals:
  - id: fun_goal
    priority: 1                # keep the cheap thrills
    jnd: 0.03
    unit: { kind: fraction_of_cost_funded }
    binds:
      - lines: [fun]
  - id: travel_goal
    priority: 2
    jnd: 0.03
    unit: { kind: fraction_of_cost_funded }
    binds:
      - lines: [travel_line]
";

    fn synth_dir() -> (tempfile::TempDir, std::path::PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let plan = dir.path().join("plan.yaml");
        std::fs::write(&plan, SYNTH_PLAN).unwrap();
        (dir, plan)
    }

    async fn body_json(resp: Response) -> serde_json::Value {
        let bytes = axum::body::to_bytes(resp.into_body(), usize::MAX)
            .await
            .unwrap();
        serde_json::from_slice(&bytes).unwrap()
    }

    #[tokio::test]
    async fn plan_fingerprint_returns_a_hash() {
        let (_dir, plan) = synth_dir();
        let resp = test_app(plan.to_str().unwrap())
            .oneshot(
                Request::builder()
                    .uri("/api/plan-fingerprint")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        let v = body_json(resp).await;
        assert!(v["plan_hash"].as_str().unwrap().starts_with("sha256:"));
    }

    async fn post_prios(plan: &std::path::Path, body: serde_json::Value) -> Response {
        test_app(plan.to_str().unwrap())
            .oneshot(
                Request::builder()
                    .method("POST")
                    .uri("/api/plan-priorities")
                    .header("content-type", "application/json")
                    .body(Body::from(body.to_string()))
                    .unwrap(),
            )
            .await
            .unwrap()
    }

    #[tokio::test]
    async fn post_priorities_reorders_and_preserves_comments() {
        let (_dir, plan) = synth_dir();
        let before = plan_loader::plan_fingerprint(&plan).unwrap();
        let resp = post_prios(
            &plan,
            serde_json::json!({ "priorities": { "fun_goal": 2, "travel_goal": 1 } }),
        )
        .await;
        assert_eq!(resp.status(), StatusCode::OK);
        let v = body_json(resp).await;
        let after = v["plan_hash"].as_str().unwrap();
        assert_ne!(after, before, "a reorder is a semantic change");
        let text = std::fs::read_to_string(&plan).unwrap();
        assert!(
            text.contains("priority: 2                # keep the cheap thrills"),
            "comment must survive the rewrite:\n{text}"
        );
    }

    #[tokio::test]
    async fn post_priorities_incomplete_assignment_is_400_and_file_untouched() {
        let (_dir, plan) = synth_dir();
        let resp = post_prios(
            &plan,
            serde_json::json!({ "priorities": { "fun_goal": 1 } }),
        )
        .await;
        assert_eq!(resp.status(), StatusCode::BAD_REQUEST);
        assert_eq!(std::fs::read_to_string(&plan).unwrap(), SYNTH_PLAN);
    }

    #[tokio::test]
    async fn installed_browser_routes_succeed_without_masking_missing_endpoints() {
        let assets = tempfile::tempdir().unwrap();
        std::fs::write(
            assets.path().join("index.html"),
            "<main>Invented app</main>",
        )
        .unwrap();
        let router = installed_frontend(Router::new(), assets.path());
        for path in ["/", "/plan", "/check/", "/optimize"] {
            let response = router
                .clone()
                .oneshot(Request::builder().uri(path).body(Body::empty()).unwrap())
                .await
                .unwrap();
            assert_eq!(response.status(), StatusCode::OK, "{path}");
            assert!(
                response.headers()["content-type"]
                    .to_str()
                    .unwrap()
                    .starts_with("text/html")
            );
        }
        for path in ["/api/not-a-route", "/assets/missing.js", "/unknown"] {
            let response = router
                .clone()
                .oneshot(Request::builder().uri(path).body(Body::empty()).unwrap())
                .await
                .unwrap();
            assert_eq!(response.status(), StatusCode::NOT_FOUND, "{path}");
        }
    }

    #[tokio::test]
    async fn plan_view_bad_path_is_500() {
        // A non-loadable plan exercises the read-path error wiring without
        // loading the real household config (ADR 0078: tests stay synthetic).
        let resp = test_app("/nonexistent/plan.yaml")
            .oneshot(
                Request::builder()
                    .uri("/api/plan-view")
                    .body(Body::empty())
                    .unwrap(),
            )
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::INTERNAL_SERVER_ERROR);
    }
}
