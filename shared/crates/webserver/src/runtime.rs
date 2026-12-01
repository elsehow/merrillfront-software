//! Installed resources and external runtime paths. No cwd/sibling discovery.
use anyhow::{Context, Result, ensure};
use std::path::PathBuf;

pub(crate) fn listener(value: &str) -> Result<std::net::SocketAddr> {
    let address: std::net::SocketAddr = value.parse().context("Use a numeric loopback listener")?;
    ensure!(
        address.ip().is_loopback(),
        "Preview listeners must stay on loopback; use SSH forwarding for remote access"
    );
    Ok(address)
}

pub(crate) fn mapping_path(state: &std::path::Path) -> Result<PathBuf> {
    let path = match std::env::var_os("LM_MAPPING_PATH") {
        Some(_) => required_path("LM_MAPPING_PATH")?,
        None => state.join("lm_mapping.json"),
    };
    writable_mapping(&path, state)
}

fn writable_mapping(path: &std::path::Path, state: &std::path::Path) -> Result<PathBuf> {
    let parent = path
        .parent()
        .context("Mapping needs a parent directory")?
        .canonicalize()?;
    let resolved = if path.exists() {
        path.canonicalize()?
    } else {
        parent.join(path.file_name().context("Mapping needs a file name")?)
    };
    ensure!(
        resolved.starts_with(state.canonicalize()?) && !resolved.is_dir(),
        "Writable spending mapping must stay inside the configured state directory"
    );
    Ok(resolved)
}

pub(crate) fn required_path(key: &str) -> Result<PathBuf> {
    path(std::env::var_os(key).map(PathBuf::from), key)
}

fn path(value: Option<PathBuf>, key: &str) -> Result<PathBuf> {
    let path = value.with_context(|| format!("Configure {key} with an absolute path"))?;
    ensure!(path.is_absolute(), "{key} must be an absolute path");
    Ok(path)
}

pub(crate) fn locations() -> Result<(PathBuf, PathBuf)> {
    let root = required_path("MERRILLFRONT_APP_ROOT")?;
    let python = required_path("MERRILLFRONT_PYTHON")?;
    ensure!(
        root.join("tools/trades/allocation.py").is_file(),
        "Installed coordinator resources are missing"
    );
    ensure!(python.is_file(), "Configured Python executable is missing");
    Ok((root, python))
}

pub(crate) fn validate_storage(plan: &std::path::Path, state: &std::path::Path) -> Result<()> {
    ensure!(
        !(market::SYNTHETIC_DATA || home_cost::SYNTHETIC_DATA)
            || domain::RuntimeMode::current()? == domain::RuntimeMode::Demo,
        "Synthetic-data server requires demo mode; private recommendations are disabled"
    );
    let (root, _) = locations()?;
    let root = root.canonicalize()?;
    let plan = plan.canonicalize().context("configured plan is missing")?;
    let state = state
        .canonicalize()
        .context("configured state directory is missing")?;
    ensure!(state.is_dir(), "Configured state must be a directory");
    ensure!(
        !plan.starts_with(&root) && !state.starts_with(&root),
        "Plan and writable state must be outside installed software"
    );
    ensure!(
        !root.starts_with(&state) && !plan.starts_with(&state),
        "State must be separate from software and source inputs"
    );
    Ok(())
}

pub(crate) fn require_private_connector() -> Result<()> {
    ensure!(
        domain::RuntimeMode::current()? == domain::RuntimeMode::Private,
        "Live connectors are disabled outside private mode"
    );
    Ok(())
}

pub(crate) fn broker_url(route: &str) -> Result<reqwest::Url> {
    require_private_connector()?;
    let endpoint = std::env::var("MERRILLFRONT_BROKER_URL")
        .context("Configure MERRILLFRONT_BROKER_URL explicitly")?;
    loopback_broker_url(&endpoint, route)
}

fn loopback_broker_url(endpoint: &str, route: &str) -> Result<reqwest::Url> {
    let mut url = reqwest::Url::parse(endpoint)?;
    ensure!(
        url.scheme() == "http"
            && matches!(url.host_str(), Some("127.0.0.1" | "[::1]"))
            && url.port().is_some()
            && url.username().is_empty()
            && url.password().is_none()
            && matches!(url.path(), "" | "/")
            && url.query().is_none()
            && url.fragment().is_none()
            && route.starts_with("/api/")
            && !route.contains(['?', '#', '\\'])
            && !route.contains(".."),
        "Broker transport requires an explicit loopback HTTP endpoint"
    );
    url.set_path(route);
    Ok(url)
}

/// Explicit credential file only. Called before the async runtime creates threads.
pub(crate) fn load_environment() -> Result<()> {
    let Some(value) = std::env::var_os("MERRILLFRONT_ENV_FILE") else {
        return Ok(());
    };
    require_private_connector()?;
    let file = path(Some(value.into()), "MERRILLFRONT_ENV_FILE")?;
    let contents =
        std::fs::read_to_string(file).context("reading explicit runtime environment file")?;
    for line in contents.lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (key, value) = line
            .split_once('=')
            .context("expected KEY=value in runtime environment file")?;
        let (key, value) = (key.trim(), value.trim().trim_matches(['"', '\'']));
        ensure!(
            !key.is_empty() && key.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'),
            "Invalid runtime environment key"
        );
        if std::env::var_os(key).is_none() {
            // SAFETY: main calls this before creating any async runtime/threads.
            unsafe {
                std::env::set_var(key, value);
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preview_listener_never_exposes_an_external_interface() {
        for address in [
            "0.0.0.0:8787",
            "[::]:8787",
            "192.0.2.1:8787",
            "localhost:8787",
        ] {
            assert!(listener(address).is_err());
        }
        assert!(listener("127.0.0.1:8787").is_ok());
        assert!(listener("[::1]:8787").is_ok());
    }

    #[test]
    fn mapping_cannot_escape_state_through_a_symlink() {
        let temp = tempfile::tempdir().unwrap();
        let state = temp.path().join("state");
        std::fs::create_dir(&state).unwrap();
        assert_eq!(
            writable_mapping(&state.join("mapping.json"), &state).unwrap(),
            state.canonicalize().unwrap().join("mapping.json")
        );
        let input = temp.path().join("input.json");
        std::fs::write(&input, "{}").unwrap();
        assert!(writable_mapping(&input, &state).is_err());
        #[cfg(unix)]
        {
            let alias = state.join("alias.json");
            std::os::unix::fs::symlink(&input, &alias).unwrap();
            assert!(writable_mapping(&alias, &state).is_err());
        }
    }

    #[test]
    fn broker_requires_explicit_loopback_without_redirectable_parts() {
        for endpoint in [
            "https://example.test",
            "http://localhost:5050",
            "http://127.0.0.1",
            "http://u:p@127.0.0.1:5050",
            "http://127.0.0.1:5050/other",
        ] {
            assert!(loopback_broker_url(endpoint, "/api/plan/review").is_err());
        }
        assert_eq!(
            loopback_broker_url("http://127.0.0.1:5051", "/api/plan/review")
                .unwrap()
                .as_str(),
            "http://127.0.0.1:5051/api/plan/review"
        );
        assert!(loopback_broker_url("http://[::1]:5051", "/api/plan/review").is_ok());
    }

    #[test]
    fn absent_and_relative_paths_fail_without_checkout_fallback() {
        assert!(path(None, "SETTING").is_err());
        assert!(path(Some("relative/input.yaml".into()), "SETTING").is_err());
        assert_eq!(
            path(Some("/tmp/path with spaces".into()), "SETTING").unwrap(),
            PathBuf::from("/tmp/path with spaces")
        );
    }
}
