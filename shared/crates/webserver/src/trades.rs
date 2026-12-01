//! Local broker transport. The Merrillfront coordinator/native CLI owns the
//! decision; this adapter neither ranks nor substitutes another recommendation.
use axum::{
    Json,
    extract::Query,
    http::StatusCode,
    response::{IntoResponse, Response},
};
use serde::Deserialize;
use serde_json::json;
use std::process::Stdio;
use std::time::Duration;
use tokio::{io::AsyncWriteExt, process::Command};

#[derive(Default, Deserialize)]
pub(crate) struct Options {
    target: Option<String>,
    plan_id: Option<String>,
    allocation_id: Option<String>,
}

async fn broker(path: &str, options: Options) -> Response {
    match domain::RuntimeMode::current() {
        Ok(domain::RuntimeMode::Demo) => return offline_broker(path, options).await,
        Ok(domain::RuntimeMode::Private) => {}
        Err(error) => return failure(error.to_string()),
    }
    if let Err(error) = crate::runtime::require_private_connector() {
        return failure(error.to_string());
    }
    // Configured loopback destination: request parameters cannot redirect facts.
    let client = match reqwest::Client::builder()
        .no_proxy()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_secs(1800))
        .build()
    {
        Ok(c) => c,
        Err(e) => return failure(e.to_string()),
    };
    let url = match crate::runtime::broker_url(&format!("/api/{path}")) {
        Ok(url) => url,
        Err(error) => return failure(error.to_string()),
    };
    // These routes serve the explicitly opened household publication view.
    let mut request = client.get(url).query(&[("source", "household")]);
    if let Some(target) = options.target {
        request = request.query(&[("target", target)]);
    }
    if let Some(id) = options.allocation_id {
        request = request.query(&[("allocation_id", id)]);
    }
    if let Some(id) = options.plan_id {
        request = request.query(&[("plan_id", id)]);
    }
    match request.send().await {
        Ok(response) => {
            let status = response.status();
            let headers = response.headers().clone();
            match response.bytes().await {
                Ok(body) => {
                    let mut out = (status, body).into_response();
                    for key in ["content-type", "content-disposition"] {
                        if let Some(value) = headers.get(key) { out.headers_mut().insert(key, value.clone()); }
                    }
                    out.headers_mut().insert("cache-control", "no-store".parse().unwrap());
                    out
                }
                Err(e) => failure(e.to_string()),
            }
        }
        Err(_) => failure("The local IBKR proposal/export worker is unavailable. Check the configured IBKR worker endpoint.".into()),
    }
}

fn offline_request(path: &str, options: Options) -> anyhow::Result<serde_json::Value> {
    anyhow::ensure!(
        matches!(path, "optimizer/household-recommendation" | "plan/review"),
        "Demo supports recommendation review only; order exports are disabled"
    );
    let mut query = serde_json::Map::new();
    if path == "plan/review" {
        query.insert("source".into(), "household".into());
    }
    for (key, value) in [
        ("target", options.target),
        ("allocation_id", options.allocation_id),
        ("plan_id", options.plan_id),
    ] {
        if let Some(value) = value {
            query.insert(key.into(), value.into());
        }
    }
    Ok(json!({"path":format!("/api/{path}"),"command":null,"query":query}))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OfflineResponse {
    status: u16,
    body: serde_json::Value,
    headers: std::collections::BTreeMap<String, String>,
}

async fn offline_broker(path: &str, options: Options) -> Response {
    let operation = async {
        let request = offline_request(path, options)?;
        let root = crate::runtime::required_path("IBKR_TRANSITION_APP_ROOT")?;
        let python = crate::runtime::required_path("IBKR_TRANSITION_PYTHON")?;
        let mut child = Command::new(python)
            .arg(root.join("tools/offline_broker.py"))
            .arg("--http-response")
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .spawn()?;
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| anyhow::anyhow!("Missing offline broker stdin"))?;
        stdin.write_all(&serde_json::to_vec(&request)?).await?;
        drop(stdin);
        let output = child.wait_with_output().await?;
        anyhow::ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let response: OfflineResponse = serde_json::from_slice(&output.stdout)?;
        let mut result =
            (StatusCode::from_u16(response.status)?, Json(response.body)).into_response();
        for (key, value) in response.headers {
            if key.eq_ignore_ascii_case("content-disposition") {
                result
                    .headers_mut()
                    .insert("content-disposition", value.parse()?);
            }
        }
        result
            .headers_mut()
            .insert("cache-control", "no-store".parse()?);
        Ok::<Response, anyhow::Error>(result)
    };
    match tokio::time::timeout(Duration::from_secs(120), operation).await {
        Ok(Ok(response)) => response,
        Ok(Err(error)) => failure(error.to_string()),
        Err(_) => failure("The offline recommendation reader timed out.".into()),
    }
}

fn failure(message: String) -> Response {
    (StatusCode::BAD_GATEWAY, Json(json!({"error":message}))).into_response()
}

pub(crate) async fn current(Query(options): Query<Options>) -> Response {
    broker("optimizer/household-recommendation", options).await
}
pub(crate) async fn recommend(Query(_options): Query<Options>) -> Response {
    (
        StatusCode::GONE,
        Json(json!({"error":"Use the shared native household search in Optimize."})),
    )
        .into_response()
}
pub(crate) async fn review(Query(options): Query<Options>) -> Response {
    broker("plan/review", options).await
}
pub(crate) async fn sells(Query(options): Query<Options>) -> Response {
    broker("basket/sells", options).await
}
pub(crate) async fn buys(Query(options): Query<Options>) -> Response {
    broker("basket/buys", options).await
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn offline_display_has_no_order_or_refresh_authority() {
        let request = offline_request(
            "optimizer/household-recommendation",
            Options {
                allocation_id: Some("invented-allocation".into()),
                ..Options::default()
            },
        )
        .unwrap();
        assert_eq!(request["query"]["allocation_id"], "invented-allocation");
        assert!(offline_request("plan/review", Options::default()).is_ok());
        for path in [
            "basket/sells",
            "basket/buys",
            "orders",
            "refresh",
            "../api/orders",
        ] {
            assert!(offline_request(path, Options::default()).is_err());
        }
    }

    #[tokio::test]
    async fn retired_search_never_forwards_to_the_broker_in_any_configuration() {
        let response = recommend(Query(Options::default())).await;
        assert_eq!(response.status(), StatusCode::GONE);
        let body = axum::body::to_bytes(response.into_body(), 1024)
            .await
            .unwrap();
        let value: serde_json::Value = serde_json::from_slice(&body).unwrap();
        assert_eq!(
            value["error"],
            "Use the shared native household search in Optimize."
        );
    }
}
