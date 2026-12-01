//! The only reader of `MERRILLFRONT_MODE`. An installation that declares no
//! mode is private; any value other than `private` or `demo` is an error.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeMode {
    Private,
    Demo,
}

#[derive(Debug, thiserror::Error, PartialEq, Eq)]
#[error("MERRILLFRONT_MODE must be private or demo")]
pub struct InvalidRuntimeMode;

impl RuntimeMode {
    pub fn parse(stated: Option<&str>) -> Result<Self, InvalidRuntimeMode> {
        match stated {
            None | Some("private") => Ok(Self::Private),
            Some("demo") => Ok(Self::Demo),
            Some(_) => Err(InvalidRuntimeMode),
        }
    }

    pub fn current() -> Result<Self, InvalidRuntimeMode> {
        match std::env::var("MERRILLFRONT_MODE") {
            Ok(stated) => Self::parse(Some(&stated)),
            Err(std::env::VarError::NotPresent) => Self::parse(None),
            Err(std::env::VarError::NotUnicode(_)) => Err(InvalidRuntimeMode),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Private => "private",
            Self::Demo => "demo",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_undeclared_mode_is_private_and_a_misspelled_one_is_refused() {
        assert_eq!(RuntimeMode::parse(None), Ok(RuntimeMode::Private));
        assert_eq!(
            RuntimeMode::parse(Some("private")),
            Ok(RuntimeMode::Private)
        );
        assert_eq!(RuntimeMode::parse(Some("demo")), Ok(RuntimeMode::Demo));
        for misspelled in ["Demo", "demo ", "", "production"] {
            assert_eq!(
                RuntimeMode::parse(Some(misspelled)),
                Err(InvalidRuntimeMode)
            );
        }
    }
}
