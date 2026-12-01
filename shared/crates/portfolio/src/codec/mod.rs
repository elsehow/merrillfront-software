//! Codec modules — encode + decode for each event family.
//!
//! Single-version greenfield discipline (per `crates/plan/src/codec/household.rs`
//! and memory `feedback_no_backcompat_in_greenfield`): bump `SCHEMA_VERSION`,
//! audit construction sites in lockstep, no frozen-V1 shadow struct, no
//! upcaster. If real on-disk envelopes accumulate later, revive the
//! deferred-V1 pattern per `docs/conventions/codec-and-schema-evolution.md`.

pub mod account;
pub mod portfolio;
pub mod trade;
