//! The market-data profile this build was compiled with.

/// Compiled observation profile, bound independently of runtime household input.
pub const DATA_PROFILE: &str = if cfg!(feature = "synthetic-data") {
    "invented-development-observations-v2"
} else {
    "historical-with-licensed-gfd"
};

pub const SYNTHETIC_DATA: bool = cfg!(feature = "synthetic-data");
