//! Shared types: the type discipline layer.
//!
//! See `crates/domain/README.md` for usage and the canonical doc for rationale.

pub mod account_type;
pub mod asset_class;
pub mod contribution_share;
pub mod country;
pub mod currency;
pub mod decimal_serde;
pub mod household;
pub mod id;
pub mod jurisdiction;
pub mod quantity;
pub mod rate;
pub mod runtime_mode;
pub mod sex;
pub mod symbol;
pub mod tax_attribution;
pub mod time;
pub mod year_month;

pub use account_type::AccountType;
pub use asset_class::AssetClass;
pub use contribution_share::{ContributionShare, ContributionShares};
pub use country::Country;
pub use runtime_mode::RuntimeMode;
pub use sex::Sex;
pub use tax_attribution::TaxAttribution;
pub use year_month::YearMonth;
