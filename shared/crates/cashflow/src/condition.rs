//! Cashflow-group aliveness precondition.
//!
//! A `Condition` expresses *whose continued aliveness* a cashflow stream
//! depends on. Consumers (e.g. GHP / floor-hedging target construction per
//! ADR 0029, the present-value integrator in `cashflow::pv`) translate a
//! `Condition` into a `SurvivalProbability` impl that supplies the per-month
//! survival weight `p_survive(t' | t)` in Deguest 2015 Eq. 6.
//!
//! The enum is intentionally small and closed: each variant maps to one of
//! the canonical `SurvivalProbability` impls in `crates/sim/src/mortality.rs`
//! (`AlwaysSurvives`, `MemberSurvives`, `AnyMemberAlive`, `AllMembersAlive`).
//! Construction of the impl from a `Condition` lives next to the impls (see
//! `sim::mortality::survival_for_condition`); the enum itself is pure data.
//!
//! Independence between members is the modeling assumption for the joint
//! variants — correlated mortality (shared shocks, broken-heart effects)
//! is deferred per ADR 0031.

use domain::id::MemberId;
use serde::{Deserialize, Serialize};

/// Aliveness precondition attached to a cashflow group.
///
/// - `Always`: no mortality discount; the stream is paid regardless.
/// - `MemberAlive(id)`: paid only while the named member is alive.
/// - `AnyMemberAlive(ids)`: paid while *at least one* of the listed members
///   is alive (joint-and-survivor semantics; e.g. shared household essentials).
/// - `AllMembersAlive(ids)`: paid only while *all* of the listed members
///   are alive (e.g. couple-only experiences that lapse on first death).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Condition {
    /// Always paid; survival weight is 1.0 at every horizon.
    Always,
    /// Paid only while `member` is alive.
    MemberAlive(MemberId),
    /// Paid while at least one of `members` is alive.
    /// Independence assumed between members; see ADR 0031.
    AnyMemberAlive(Vec<MemberId>),
    /// Paid only while all of `members` are alive.
    /// Independence assumed between members; see ADR 0031.
    AllMembersAlive(Vec<MemberId>),
}
