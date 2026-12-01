//! Offline facts projection plus a separate fixed-public-catalog refresh seam.
use crate::{AppError, AppState};
use axum::{Json, extract::State};
use std::{process::Stdio, sync::Arc, time::Duration};
use tokio::{io::AsyncWriteExt, process::Command};

pub(crate) async fn view(
    State(state): State<Arc<AppState>>,
) -> Result<Json<serde_json::Value>, AppError> {
    let native = read_model::build_plan_view(
        &state.plan_path,
        Some(state.strategy.clone()),
        None,
        Default::default(),
    )?;
    let (root, python) = crate::runtime::locations()?;
    let mut command = Command::new(python);
    command
        .arg(root.join("tools/facts/exposures.py"))
        .arg("view")
        .arg("--plan")
        .arg(&state.plan_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true);
    let task = async {
        let mut child = command.spawn()?;
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin.write_all(&serde_json::to_vec(&native)?).await?;
        drop(stdin);
        let output = child.wait_with_output().await?;
        anyhow::ensure!(
            output.status.success(),
            "Exposure facts unavailable: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        Ok::<_, anyhow::Error>(serde_json::from_slice(&output.stdout)?)
    };
    Ok(Json(
        tokio::time::timeout(Duration::from_secs(30), task)
            .await
            .map_err(anyhow::Error::from)??,
    ))
}

/// Explicit update seam: fixed public fund catalog only, no household data sent.
/// A process-wide lock coalesces simultaneous tabs and avoids receipt races.
pub(crate) async fn refresh() -> Result<Json<serde_json::Value>, AppError> {
    crate::runtime::require_private_connector()?;
    static LOCK: tokio::sync::Mutex<()> = tokio::sync::Mutex::const_new(());
    let Ok(_guard) = LOCK.try_lock() else {
        return Ok(Json(serde_json::json!({"running": true})));
    };
    let (root, python) = crate::runtime::locations()?;
    let output = tokio::time::timeout(
        Duration::from_secs(240),
        Command::new(python)
            .arg(root.join("tools/facts/exposures.py"))
            .arg("refresh")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .kill_on_drop(true)
            .output(),
    )
    .await
    .map_err(anyhow::Error::from)?
    .map_err(anyhow::Error::from)?;
    // Each fund is independently atomic; failures retain its old dated receipt.
    // The subsequent view carries per-fund errors and coverage, including failures.
    Ok(Json(
        serde_json::json!({"success": output.status.success()}),
    ))
}
