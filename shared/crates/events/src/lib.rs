//! Event-sourcing primitives: `EventEnvelope`, `Event<P>`, `Actor`, `Projection`, `EventLog`.

pub mod actor;
pub mod codec;
pub mod envelope;
pub mod error;
pub mod log;
pub mod projection;

pub use actor::{Actor, ImporterId, SamplerId, StrategyId, SystemActor};
pub use codec::{decode_payload, encode_payload};
pub use envelope::{Event, EventEnvelope};
pub use error::{CodecError, EventLogError};
pub use log::EventLog;
pub use projection::{Projection, project};
