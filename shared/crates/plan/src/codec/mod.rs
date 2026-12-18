//! Codec modules — encode + decode for each event family.
//!
//! Each consuming crate owns the round-trip between its typed event enums and
//! `EventEnvelope` bytes. We split by event family (`household.rs`,
//! `person.rs`) so each file owns its variant strings and (when the time
//! comes) its per-version upcasters.
//!
//! The codecs use the **deferred-V1 pattern**: while the live event enum is
//! still in flux and no production data exists, the on-disk shape is the
//! live enum itself, stamped `schema_version: 1`. The frozen-V1 struct,
//! upcaster, and version-dispatched decode get introduced at the *first*
//! structural change to either event family — not before.

pub mod household;
pub mod person;
