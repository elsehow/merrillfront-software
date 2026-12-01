//! The essentials admissibility gate (ADR 0072) — a hard feasibility constraint
//! applied *before* ranking, orthogonal to the objective.
//!
//! Introduced in ADR 0081 alongside a `ScoringBasis` / `Ranker` / `SearchFramework`
//! taxonomy; ADR 0082 retired that taxonomy (BO, the ES/CVaR ranker, and the
//! bad-world tail all gone — scoring is leximin over all worlds, by construction),
//! leaving this gate as the one orthogonal piece that earned its place.

/// The essentials feasibility constraint (ADR 0072): reject any candidate whose
/// essentials-shortfall ES exceeds `ess_tol`. Essentials are a floor, never a
/// traded goal — the gate is applied before any leximin comparison. Holds only
/// the policy (the tolerance + the admit test); reading each candidate's `ess_es`
/// off disk stays at the I/O boundary (the CLI).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct AdmissibilityGate {
    /// Reject any candidate whose essentials-shortfall ES exceeds this
    /// explicitly supplied tolerance.
    pub ess_tol: f64,
}

impl AdmissibilityGate {
    pub fn new(ess_tol: f64) -> Self {
        Self { ess_tol }
    }

    /// True iff the candidate is admissible — its essentials-shortfall ES is
    /// within tolerance. Inadmissible candidates are dropped before ranking.
    pub fn admits(&self, ess_es: f64) -> bool {
        ess_es <= self.ess_tol
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gate_admits_within_tolerance_and_rejects_beyond() {
        let gate = AdmissibilityGate::new(4603.55);
        assert!(gate.admits(0.0));
        assert!(gate.admits(4603.55)); // boundary is admissible (≤)
        assert!(!gate.admits(4603.56));
    }
}
