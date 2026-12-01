//! Shared TOML-fixture loading for the stochastic data modules
//! (`mortality` / `disability` / `unemployment`): one
//! `read_to_string → toml::from_str` body and one env-var-overridable
//! installed-resource path resolver, replacing the per-module copies that each
//! re-implemented both (disability's resolver said it "mirrors"
//! mortality's). Each module keeps its own public error type and wraps
//! [`DataLoadError`] via `From`, so caller-visible error enums (and their
//! `Display` payloads) are unchanged.

use serde::de::DeserializeOwned;
use std::path::{Path, PathBuf};

/// Error from the shared TOML loader / path resolver. Internal — each
/// consumer module converts it into its public error type (`MortalityError`
/// / `DisabilityError` / `UnemploymentError`) via `From`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum DataLoadError {
    /// Filesystem read failure (or an unresolvable default path).
    Io(String),
    /// TOML deserialization failure.
    ParseToml(String),
}

/// Read `path` and deserialize it as TOML into `T`. The error payloads are
/// the raw `io::Error` / `toml::de::Error` strings, exactly as the
/// per-module copies produced.
pub(crate) fn load_toml<T: DeserializeOwned>(path: &Path) -> Result<T, DataLoadError> {
    let raw = std::fs::read_to_string(path).map_err(|e| DataLoadError::Io(e.to_string()))?;
    toml::from_str(&raw).map_err(|e| DataLoadError::ParseToml(e.to_string()))
}

/// Resolve an explicit override or a resource inside the selected installation.
/// Never discover the build checkout, current directory, or a sibling repository.
pub(crate) fn resolve_default_data_path(
    env_var: &str,
    workspace_rel: &str,
    what: &str,
) -> Result<PathBuf, DataLoadError> {
    resolve_data_path(
        std::env::var_os(env_var).map(PathBuf::from),
        std::env::var_os("MERRILLFRONT_APP_ROOT").map(PathBuf::from),
        env_var,
        workspace_rel,
        what,
    )
}

fn resolve_data_path(
    override_path: Option<PathBuf>,
    app_root: Option<PathBuf>,
    env_var: &str,
    resource: &str,
    what: &str,
) -> Result<PathBuf, DataLoadError> {
    let (path, setting) = if let Some(path) = override_path {
        (path, env_var)
    } else if let Some(root) = app_root {
        if !root.is_absolute() {
            return Err(DataLoadError::Io(
                "MERRILLFRONT_APP_ROOT must be absolute".into(),
            ));
        }
        (root.join(resource), "MERRILLFRONT_APP_ROOT")
    } else {
        return Err(DataLoadError::Io(format!(
            "Configure {env_var} or MERRILLFRONT_APP_ROOT for {what}"
        )));
    };
    if !path.is_absolute() {
        return Err(DataLoadError::Io(format!("{setting} must be absolute")));
    }
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn installed_resources_and_overrides_never_discover_build_tree() {
        let root = std::env::temp_dir().join("invented install with spaces");
        let external = std::env::temp_dir().join("explicit model/table.toml");
        assert_eq!(
            resolve_data_path(
                None,
                Some(root.clone()),
                "TABLE",
                "data/table.toml",
                "table"
            )
            .unwrap(),
            root.join("data/table.toml")
        );
        assert_eq!(
            resolve_data_path(
                Some(external.clone()),
                Some(root),
                "TABLE",
                "data/table.toml",
                "table"
            )
            .unwrap(),
            external
        );
        assert!(resolve_data_path(None, None, "TABLE", "data/table.toml", "table").is_err());
        assert!(
            resolve_data_path(
                Some("relative.toml".into()),
                None,
                "TABLE",
                "data/table.toml",
                "table"
            )
            .is_err()
        );
        assert!(
            resolve_data_path(
                None,
                Some("relative".into()),
                "TABLE",
                "data/table.toml",
                "table"
            )
            .is_err()
        );
    }
}
