//! Plan, Check and Optimize share the native household coordinator.
//! Historical preview studies are not an alternative production engine.
use crate::{AppState, lunch_money};
use anyhow::Context;
use axum::{
    Json,
    extract::{Query, State},
    http::StatusCode,
    response::IntoResponse,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{process::Stdio, sync::Arc, time::Duration};
use tokio::{io::AsyncWriteExt, process::Command};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct PreviewRequest {
    selected: Vec<String>,
    #[serde(default)]
    context_id: Option<String>,
    #[serde(default)]
    recommendation_id: Option<String>,
    /// Explicit user calculation; ordinary tab reads only consult the cache.
    #[serde(default)]
    compute: bool,
    /// The Plan tab's shared stretches for this life (ADR 0134): until each
    /// fork, whose plan decides spending and what stock share is held.
    #[serde(default)]
    chain: Option<Vec<ChainSegment>>,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ChainSegment {
    life: String,
    until_year: i32,
    held_stock: f64,
}

// HTTP only checks bounded syntax. The shared coordinator validates membership
// and years against the selected, hashed policy-space declaration.
fn valid_life(id: &str) -> bool {
    !id.is_empty() && id.len() <= 128 && id.bytes().all(|c| c.is_ascii_alphanumeric())
}

fn valid_selection(selected: &[String]) -> bool {
    selected.len() == 1 && valid_life(&selected[0])
}

fn valid_chain(chain: &[ChainSegment]) -> bool {
    chain.len() <= 128
        && chain.iter().all(|s| {
            valid_life(&s.life)
                && (1900..=2300).contains(&s.until_year)
                && s.held_stock.is_finite()
                && (0.0..=1.0).contains(&s.held_stock)
        })
        && chain.windows(2).all(|w| w[0].until_year < w[1].until_year)
}

fn error(status: StatusCode, message: &str) -> axum::response::Response {
    (status, Json(json!({"error": message}))).into_response()
}

pub(crate) async fn preview(
    State(state): State<Arc<AppState>>,
    Json(request): Json<PreviewRequest>,
) -> axum::response::Response {
    if !valid_selection(&request.selected) {
        return error(
            StatusCode::BAD_REQUEST,
            "Choose exactly one supported life plan.",
        );
    }
    if request.chain.as_deref().is_some_and(|c| !valid_chain(c)) {
        return error(StatusCode::BAD_REQUEST, "Unsupported stock-share schedule.");
    }
    local_answer(&state, json!({"action":"preview", "selected":request.selected,"chain":request.chain.unwrap_or_default(),"context_id":request.context_id,"recommendation_id":request.recommendation_id,"compute":request.compute})).await
}

/// Input catalogue only; calculation and publication belong to Optimize.
pub(crate) async fn forks(State(state): State<Arc<AppState>>) -> axum::response::Response {
    local_answer(&state, json!({"action":"forks"})).await
}

async fn local_answer(state: &AppState, request: Value) -> axum::response::Response {
    let operation = async {
        let (root, python) = crate::runtime::locations()?;
        let mut child = Command::new(python)
            .arg(root.join("tools/trades/allocation.py"))
            .arg(&state.plan_path)
            .env(
                "RAYON_NUM_THREADS",
                std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| {
                    std::thread::available_parallelism()
                        .map_or(1, |n| n.get().min(6))
                        .to_string()
                }),
            )
            // Parallelize futures within one process by default, so independent
            // fork cases do not multiply the CPU budget or resident household state.
            .env(
                "MERRILLFRONT_WORKERS",
                std::env::var("MERRILLFRONT_WORKERS").unwrap_or_else(|_| "1".into()),
            )
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .spawn()?;
        let mut stdin = child.stdin.take().context("missing planning stdin")?;
        stdin.write_all(&serde_json::to_vec(&request)?).await?;
        drop(stdin);
        let output = child.wait_with_output().await?;
        anyhow::ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        Ok::<Value, anyhow::Error>(serde_json::from_slice(&output.stdout)?)
    };
    match tokio::time::timeout(Duration::from_secs(1800), operation).await {
        Ok(Ok(value)) => Json(value).into_response(),
        Ok(Err(e)) => error(StatusCode::CONFLICT, &e.to_string()),
        Err(_) => error(
            StatusCode::SERVICE_UNAVAILABLE,
            "The local planning calculation timed out. Retry.",
        ),
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AllocationRequest {
    context_id: String,
    selection_version: u64,
    selected: Vec<String>,
}

pub(crate) async fn allocation_target(
    State(state): State<Arc<AppState>>,
    Json(request): Json<AllocationRequest>,
) -> axum::response::Response {
    local_answer(&state, json!({"action":"target","context_id":request.context_id,"selected":request.selected,"selection_version":request.selection_version})).await
}

pub(crate) async fn active_allocation_target(
    State(state): State<Arc<AppState>>,
) -> axum::response::Response {
    local_answer(&state, json!({"action":"active-target"})).await
}

pub(crate) async fn context_identity(
    State(state): State<Arc<AppState>>,
) -> axum::response::Response {
    local_answer(&state, json!({"action":"identity"})).await
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct NativeSearchRequest {
    context_id: String,
    selection_id: String,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct NativeSearchStatusRequest {
    job_id: Option<String>,
}

async fn worker_answer(state: &AppState, request: Value) -> axum::response::Response {
    // The local helper only launches a detached worker or reads its status.
    // No long native calculation is owned by this HTTP request's timeout.
    let mut response = local_answer(state, request).await;
    response
        .headers_mut()
        .insert("cache-control", "no-store".parse().unwrap());
    response
}

pub(crate) async fn native_search_start(
    State(state): State<Arc<AppState>>,
    Json(request): Json<NativeSearchRequest>,
) -> axum::response::Response {
    worker_answer(
        &state,
        json!({"action":"native-search-start",
        "context_id":request.context_id,"selection_id":request.selection_id}),
    )
    .await
}

pub(crate) async fn native_search_status(
    State(state): State<Arc<AppState>>,
    Query(request): Query<NativeSearchStatusRequest>,
) -> axum::response::Response {
    worker_answer(
        &state,
        json!({"action":"native-search-status","job_id":request.job_id}),
    )
    .await
}

pub(crate) async fn goals(State(state): State<Arc<AppState>>) -> axum::response::Response {
    match read_model::build_plan_view(
        &state.plan_path,
        Some(state.strategy.clone()),
        None,
        Default::default(),
    ) {
        Ok(plan) => {
            Json(json!({"ladder": plan.ladder, "essentials": plan.essentials})).into_response()
        }
        Err(_) => error(
            StatusCode::SERVICE_UNAVAILABLE,
            "The saved spending goals are unavailable. Try refreshing.",
        ),
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct MappingRequest {
    base: lunch_money::Mapping,
    mapping: lunch_money::Mapping,
}

pub(crate) async fn save_mapping(
    State(state): State<Arc<AppState>>,
    Json(request): Json<MappingRequest>,
) -> axum::response::Response {
    // Shares the lock with the original mapping endpoint, so concurrent edits
    // from either view cannot pass this compare-and-save check together.
    let Ok(_lock) = state.mapping_lock.lock() else {
        return error(
            StatusCode::INTERNAL_SERVER_ERROR,
            "Could not save the category mapping.",
        );
    };
    if lunch_money::load_mapping(&state.mapping_path) != request.base {
        return error(
            StatusCode::CONFLICT,
            "Mappings changed. Refresh before editing.",
        );
    }
    if lunch_money::save_mapping(&state.mapping_path, &request.mapping).is_err() {
        return error(
            StatusCode::INTERNAL_SERVER_ERROR,
            "Could not save the category mapping.",
        );
    }
    Json(request.mapping).into_response()
}

#[cfg(test)]
mod tests {
    use super::*;
    use axum::{body::Body, http::Request};
    use tower::ServiceExt;

    #[test]
    fn check_computation_is_explicit_and_typed() {
        let mut value = json!({"selected":["work2027rentkids1"]});
        let read: PreviewRequest = serde_json::from_value(value.clone()).unwrap();
        assert!(!read.compute);
        value["compute"] = json!(true);
        let calculation: PreviewRequest = serde_json::from_value(value.clone()).unwrap();
        assert!(calculation.compute);
        value["compute"] = json!("true");
        assert!(serde_json::from_value::<PreviewRequest>(value).is_err());
    }

    #[test]
    fn exclusive_bounded_selection_syntax() {
        for year in [2027, 2037, 2047] {
            for home in ["house", "rent"] {
                for kids in 1..=3 {
                    assert!(valid_selection(&[format!("work{year}{home}kids{kids}")]));
                }
            }
        }
        for selected in [
            vec![],
            vec!["work2027rentkids2".into(); 2],
            vec!["$(cat secret)".into()],
            vec!["".into()],
        ] {
            assert!(!valid_selection(&selected));
        }
    }

    fn segment(life: &str, until_year: i32, held_stock: f64) -> ChainSegment {
        ChainSegment {
            life: life.into(),
            until_year,
            held_stock,
        }
    }

    #[test]
    fn a_chain_is_a_bounded_dated_list_with_valid_shares() {
        let good = vec![
            segment("work2027rentkids3", 2027, 0.908),
            segment("work2027rentkids3", 2028, 0.7),
            segment("work2037housekids3", 2029, 0.7),
        ];
        assert!(valid_chain(&good) && valid_chain(&[]));
        for bad in [
            vec![segment("$(cat secret)", 2027, 0.9)],
            vec![segment("example", 3000, 0.9)],
            vec![segment("work2027rentkids3", 2027, 1.5)],
            vec![segment("work2027rentkids3", 2027, f64::NAN)],
            vec![good[1].clone(), good[0].clone()],
            vec![good[0].clone(); 6],
        ] {
            assert!(!valid_chain(&bad));
        }
    }

    #[tokio::test]
    async fn mapping_edit_preserves_concurrent_changes_from_original_endpoint() {
        let dir = tempfile::tempdir().unwrap();
        let state = Arc::new(AppState {
            plan_path: "/nonexistent".into(),
            strategy: "tpawg-with-housing".into(),
            mapping_path: dir.path().join("mapping.json"),
            cad_usd: 0.73,
            mapping_lock: std::sync::Mutex::new(()),
        });
        let app = crate::app(state.clone());
        async fn put(app: axum::Router, path: &str, body: Value) -> StatusCode {
            app.oneshot(
                Request::builder()
                    .method("PUT")
                    .uri(path)
                    .header("content-type", "application/json")
                    .body(Body::from(body.to_string()))
                    .unwrap(),
            )
            .await
            .unwrap()
            .status()
        }
        assert_eq!(
            put(
                app.clone(),
                "/api/planning/mapping",
                json!({"base":{},"mapping":{"Food":"essential"}})
            )
            .await,
            StatusCode::OK
        );
        assert_eq!(
            put(
                app.clone(),
                "/api/lm-mapping",
                json!({"Food":{"goal":"luxe"}})
            )
            .await,
            StatusCode::NO_CONTENT
        );
        assert_eq!(
            put(
                app,
                "/api/planning/mapping",
                json!({"base":{"Food":"essential"},"mapping":{}})
            )
            .await,
            StatusCode::CONFLICT
        );
        assert_eq!(
            lunch_money::load_mapping(&state.mapping_path)["Food"],
            lunch_money::Assignment::Goal("luxe".into())
        );
    }
}
