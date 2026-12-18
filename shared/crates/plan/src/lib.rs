//! Household plan: event variants, codecs, state types, and projections.
//!
//! `plan/` is the first crate to *consume* `events/`. It establishes the
//! household event model (Household + Person variants), the on-disk codec
//! pattern (encode + decode, with the per-version upcaster machinery deferred
//! until the first real schema change — see `codec/mod.rs` and
//! `docs/conventions/codec-and-schema-evolution.md`), and the projection
//! pattern (events → state). See `crates/plan/README.md` for the public API
//! and `docs/architecture/2026-05-10-rust-monorepo-design.md` § Household
//! model for rationale.
//!
//! The worked-example integration test in `tests/worked_example.rs` is the
//! Phase 0 acceptance gate — end-to-end composition from typed events through
//! codecs, projections, and durable replay.

pub(crate) mod builder;
pub mod codec;
pub(crate) mod error;
pub(crate) mod events;
pub(crate) mod projection;
pub(crate) mod state;

pub use error::{CodecError, PlanProjectionError};
pub use events::{HouseholdEvent, PersonEvent};
pub use projection::{HouseholdProjection, PersonProjection};
pub use state::{Household, MemberInHousehold, Person, Relationship};

pub use builder::{build_event, build_person_event};
