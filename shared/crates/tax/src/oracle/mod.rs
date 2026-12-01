//! Naive-from-the-pub tax oracle. Reference reimplementation used to
//! cross-check the production engine via property tests.
//!
//! Deliberately:
//!   - hardcodes statutory schedules (no YAML loading);
//!   - sequential bracket walk (no vectorization);
//!   - obvious to read against IRS Pub 17 / CRA T1 General.
//!
//! Exposed unconditionally so integration tests under `crates/tax/tests/`
//! can reach it; treat it as a test utility, not a production API.

pub mod ca_basic;
pub mod us_basic;
